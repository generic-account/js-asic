(* ISO 7816-3 T=0 reader against a behavioural card (in the bench, timed
   from the reader's CLK as a card is: 372 clocks an etu). The card
   answers 1000 clocks after RST rises, corrupts the parity of one ATR
   character (the reader must signal the error and the card repeats),
   signals a parity error on the reader's INS byte (the reader must
   repeat), and runs T=0 commands: a case-2 READ BINARY (NULL, then INS,
   4 bytes, 90 00) and a case-3 UPDATE BINARY (INS xor FF: one byte, then
   INS: the rest, 90 00). Checks: CLK period and duty, activation timing,
   ATR bytes, error signal position and length, character repetition,
   bit timing of every reader character, guard times (12 + N etu between
   the reader's own characters, N = TC1; 16 etu after a card character).
   A second run: the inverse convention (TS 3F). *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and uio = Proto.uio
let etu = Iso7816.etu

let popc b = let rec go x = if x = 0 then 0 else (x land 1) + go (x lsr 1) in go b

(* wire levels of a character's 10 bits (start, 8 data, parity) *)
let levels ~inv ?(corrupt = false) b =
  let par = popc b land 1 = 1 in
  let par = if corrupt then not par else par in
  let data = if inv then List.init 8 (fun i -> not ((b lsr (7 - i)) land 1 = 1)) else List.init 8 (fun i -> (b lsr i) land 1 = 1) in
  (false :: data) @ [ (if inv then not par else par) ]

let byte_of ~inv lv =
  (* lv: 8 data levels, then the parity level *)
  let d = List.filteri (fun i _ -> i < 8) lv in
  let b = if inv then List.fold_left (fun a l -> (a lsl 1) lor if l then 0 else 1) 0 d else List.fold_left (fun a (i, l) -> if l then a lor (1 lsl i) else a) 0 (List.mapi (fun i l -> (i, l)) d) in
  let par = List.nth lv 8 in
  let par = if inv then not par else par in
  (b, (popc b land 1 = 1) = par)

type card = {
  inv : bool;
  mutable tr : int option; (* RST rise *)
  q : (int * bool) Queue.t; (* bytes to send, corrupt *)
  mutable next_at : int;
  mutable sending : (int * bool list * int) option; (* start, levels, byte *)
  mutable rx : (int * bool list) option; (* start, levels read *)
  mutable err_until : int;
  mutable prev : bool;
  mutable log : (int * [ `Card | `Reader ] * int) list; (* leading edges of characters, by whom, byte *)
  mutable errs_sent : (int * int) list; (* card's error signals: char start, signal start *)
  mutable got : int list; (* reader bytes the card took *)
  mutable rx_count : int;
  mutable phase : [ `Atr | `Hdr of int | `Data of int * int | `Done ];
  mutable hdr : int list;
  mutable signal_ins_err : bool;
}

let card_drive bn (cd : card) ~atr ~corrupt_atr ~on_hdr ~on_data =
  let io = net bn "io" and rst = net bn "rst" in
  fun t ->
    let lv = match bn.last.(io) with Some l -> l | None -> true in (* the level at t - 1 *)
    let fall = cd.prev && not lv in
    cd.prev <- lv;
    (match (cd.tr, bn.last.(rst)) with
     | None, Some true ->
         cd.tr <- Some (t - 1);
         cd.next_at <- t - 1 + (1000 * 16);
         List.iteri (fun i b -> Queue.add (b, i = corrupt_atr) cd.q) atr
     | _ -> ());
    (* sending *)
    (match cd.sending with
     | Some (s, _, b) when t = s + (11 * etu) ->
         cd.sending <- None;
         if not lv then (
           (* the reader's error signal: repeat 2 etu after it (12 etu) *)
           let rest = List.of_seq (Queue.to_seq cd.q) in
           Queue.clear cd.q;
           Queue.add (b, false) cd.q;
           List.iter (fun x -> Queue.add x cd.q) rest;
           cd.next_at <- s + (14 * etu))
         else cd.next_at <- s + (12 * etu)
     | _ -> ());
    if cd.sending = None && cd.rx = None && (not (Queue.is_empty cd.q)) && t >= cd.next_at then (
      let b, corrupt = Queue.pop cd.q in
      cd.sending <- Some (t, levels ~inv:cd.inv ~corrupt b, b);
      cd.log <- (t, `Card, b) :: cd.log);
    (* receiving the reader's characters *)
    if cd.sending = None && cd.rx = None && fall && t > cd.err_until then cd.rx <- Some (t - 1, []);
    (match cd.rx with
     | Some (s, l) when (t - s) mod etu = etu / 2 && t - s > etu && t - s < 10 * etu -> cd.rx <- Some (s, l @ [ lv ])
     | Some (s, l) when t - s = (10 * etu) + (etu / 2) ->
         cd.rx <- None;
         let b, ok = byte_of ~inv:cd.inv l in
         cd.log <- (s, `Reader, b) :: cd.log;
         let signal = (not ok) || (cd.signal_ins_err && cd.phase = `Hdr 1) in
         if signal then (
           if ok then cd.signal_ins_err <- false;
           cd.err_until <- s + (12 * etu);
           cd.errs_sent <- (s, t) :: cd.errs_sent)
         else (
           cd.got <- cd.got @ [ b ];
           match cd.phase with
           | `Hdr i ->
               cd.hdr <- cd.hdr @ [ b ];
               if i = 4 then (
                 cd.next_at <- s + (16 * etu);
                 cd.phase <- on_hdr cd (List.nth cd.hdr 1) b;
                 cd.hdr <- [])
               else cd.phase <- `Hdr (i + 1)
           | `Data (ins, left) ->
               cd.next_at <- s + (16 * etu);
               cd.phase <- on_data cd ins (left - 1)
           | _ -> ())
     | _ -> ());
    let drive_low =
      (match cd.sending with Some (s, l, _) when t - s < 10 * etu -> not (List.nth l ((t - s) / etu)) | _ -> false)
      || t < cd.err_until && (match cd.errs_sent with (_, st) :: _ -> t >= st | [] -> false)
    in
    if drive_low then Some { I.value = false; enable = true } else None

let new_card inv = { inv; tr = None; q = Queue.create (); next_at = max_int; sending = None; rx = None; err_until = 0; prev = true; log = []; errs_sent = []; got = []; rx_count = 0; phase = `Hdr 0; hdr = []; signal_ins_err = true }

(* the card's T=0 application: READ BINARY (B0) answers NULL, INS, data,
   90 00; UPDATE BINARY (D6) takes one byte (INS xor FF), then the rest
   (INS), then 90 00 *)
let rd_data = [ 0xDE; 0xAD; 0xBE; 0xEF ]
let on_hdr cd ins p3 =
  match ins with
  | 0xB0 ->
      List.iter (fun b -> Queue.add (b, false) cd.q) ([ 0x60; 0xB0 ] @ List.filteri (fun i _ -> i < p3) rd_data @ [ 0x90; 0x00 ]);
      `Hdr 0
  | 0xD6 -> Queue.add (0xD6 lxor 0xFF, false) cd.q; `Data (ins, p3)
  | _ -> Queue.add (0x6D, false) cd.q; Queue.add (0x00, false) cd.q; `Hdr 0

let on_data cd ins left =
  if left = 0 then (Queue.add (0x90, false) cd.q; Queue.add (0x00, false) cd.q; `Hdr 0)
  else if cd.rx_count = 0 then (cd.rx_count <- 1; Queue.add (ins, false) cd.q; `Data (ins, left))
  else `Data (ins, left)

let tck l = List.fold_left ( lxor ) 0 l

let session ?(prog = Iso7816.board) ~inv ~atr ~corrupt_atr ~cmds () =
  let bn = bench [ Proto.ir prog ] [ ("clk", [ (0, uo 0) ]); ("rst", [ (0, uo 1) ]); ("vcc", [ (0, uo 2) ]); ("io", [ (0, uio 0) ]) ] in
  let c = chip bn 0 in
  let cd = new_card inv in
  drive bn "io" (card_drive bn cd ~atr ~corrupt_atr ~on_hdr ~on_data);
  List.iter
    (fun (dir, hdr, data) ->
      ignore (I.push c "reader" "ctl" (bits 1 dir));
      List.iter (fun b -> ignore (I.push c "reader" "hdr" (bits 8 b))) hdr;
      List.iter (fun b -> ignore (I.push c "reader" "tx_data" (bits 8 b))) data)
    cmds;
  I.start c "reader" "session";
  run bn 100;
  I.start c "card_clock" "run_clock";
  let want_sw = 2 * List.length cmds in
  (try run_until ~limit:6_000_000 bn (fun () -> I.level c "reader" "sw" >= want_sw || I.status c "reader" <> I.Busy)
   with I.Timing_violation m ->
     Printf.printf "  TIMING VIOLATION at %d: %s; last chars: %s\n" bn.now m
       (String.concat " " (List.map (fun (s, w, b) -> Printf.sprintf "%s%x@%.2f" (if w = `Card then "C" else "R") b (float (bn.now - s) /. float etu)) (List.filteri (fun i _ -> i < 4) cd.log)));
     check "no timing violation" false
   | Failure m ->
     Printf.printf "  STUCK %s: ph %d hc %d rem %d tp %d; chars: %s\n" m (int (I.read c "reader" "ph")) (int (I.read c "reader" "hc")) (int (I.read c "reader" "rem")) (int (I.read c "reader" "tp"))
       (String.concat " " (List.rev_map (fun (s, w, b) -> Printf.sprintf "%s%x@%d" (if w = `Card then "C" else "R") b s) cd.log));
     check "session completes" false;
     List.iter (fun (s, t) -> Printf.printf "  card error signal: char %d, at %.3f etu; io edges after: %s\n" s (float (t - s) /. float etu)
       (show_edges (List.filter (fun (x, _) -> x < s + (13 * etu)) (edges_from bn "io" (s + (10 * etu)))))) cd.errs_sent);
  run bn (20 * etu);
  (bn, c, cd)

let check_timing bn c (cd : card) ~n_extra =
  let clk = edges bn "clk" in
  let rec periods = function (a, true) :: (b, false) :: ((d, true) :: _ as r) -> (b - a, d - a) :: periods r | _ -> [] in
  let ps = List.filteri (fun i _ -> i < 2000) (periods clk) in
  check "CLK: 16-cycle period (3.75 MHz), 8 high" (ps <> [] && List.for_all (fun (h, p) -> h = 8 && p = 16) ps);
  let clk0 = fst (List.hd clk) in
  let tr = Option.get cd.tr in
  let vcc_up = fst (List.hd (edges bn "vcc")) in
  check (Printf.sprintf "activation: VCC (%d) before CLK (%d); RST rises %d clocks after CLK (>= 400)" vcc_up clk0 ((tr - clk0) / 16)) (vcc_up < clk0 && tr - clk0 >= 400 * 16);
  let log = List.rev cd.log in
  let first_card = List.find (fun (_, w, _) -> w = `Card) log in
  let (s0, _, _) = first_card in
  check (Printf.sprintf "ATR starts %d clocks after RST (400..40000)" ((s0 - tr) / 16)) (s0 - tr >= 400 * 16 && s0 - tr <= 40_000 * 16);
  (* the reader's error signals: on the card's corrupted character *)
  let io = edges bn "io" in
  let card_starts = List.filter_map (fun (s, w, _) -> if w = `Card then Some s else None) log in
  let sigs =
    List.filter_map
      (fun s ->
        match List.find_opt (fun (t, l) -> (not l) && t > s + (10 * etu) && t < s + (11 * etu)) io with
        | Some (f, _) -> let r = fst (List.find (fun (t, l) -> l && t > f) io) in Some (f - s, r - f)
        | None -> None)
      card_starts
  in
  List.iter (fun (a, w) -> Printf.printf "  reader error signal at %.3f etu, %.3f etu long\n" (float a /. float etu) (float w /. float etu)) sigs;
  check "reader's error signal: one, from 10.5 +- 0.2 etu, 1 to 2 etu long"
    (List.length sigs = 1 && List.for_all (fun (a, w) -> abs (a - (21 * etu / 2)) <= etu / 5 && w >= etu && w <= 2 * etu) sigs);
  (* the card's error signal on the INS byte: the reader repeats it *)
  let reader_chars = List.filter (fun (_, w, _) -> w = `Reader) log in
  (match cd.errs_sent with
   | [ (s, _) ] ->
       let b = List.assoc s (List.map (fun (s, _, b) -> (s, b)) reader_chars) in
       let nxt = List.find (fun (t, _, _) -> t > s) reader_chars in
       let (s2, _, b2) = nxt in
       check (Printf.sprintf "reader repeats the character the card rejected (%x at %.2f etu after, >= 14)" b2 (float (s2 - s) /. float etu)) (b = b2 && s2 - s >= 14 * etu)
   | _ -> check "the card signalled one error" false);
  (* reader bits on the etu grid *)
  let on_grid =
    List.for_all
      (fun (s, _, _) -> List.for_all (fun (t, _) -> t < s || t >= s + (10 * etu) || (t - s) mod etu = 0) io)
      reader_chars
  in
  check "reader's characters: every edge on its etu grid (5952 cycles = 372 clocks)" on_grid;
  (* guard times *)
  let rec gt prev = function
    | (s, w, _) :: r ->
        let ok = match prev with
          | Some (p, `Reader) when w = `Reader -> s - p >= (12 + n_extra) * etu
          | Some (p, `Card) when w = `Reader -> s - p >= 16 * etu
          | _ -> true in
        if not ok then Printf.printf "  guard: %.2f etu before a reader character\n" (float (s - fst (Option.get prev)) /. float etu);
        ok && gt (Some (s, w)) r
    | [] -> true
  in
  check (Printf.sprintf "guard times: 12 + %d etu between the reader's characters, 16 after the card's" n_extra) (gt None log);
  ignore c

let run () =
  print_endline "iso7816: direct convention, ATR with TA1 TB1 TC1(N=2) TD1(T=0) TD2(T=1) TA3 TB3, 3 historical, TCK";
  let body = [ 0xF3; 0x11; 0x00; 0x02; 0x80; 0x31; 0xFE; 0x45; 0x41; 0x42; 0x43 ] in
  let atr = (0x3B :: body) @ [ tck body ] in
  let cmds = [ (1, [ 0x00; 0xB0; 0x00; 0x00; 0x04 ], []); (0, [ 0x00; 0xD6; 0x00; 0x10; 0x03 ], [ 0x11; 0x22; 0x33 ]) ] in
  let bn, c, cd = session ~inv:false ~atr ~corrupt_atr:3 ~cmds () in
  check_eq "reader status" show_status I.Busy (I.status c "reader");
  check_eq "ATR" show_hexes atr (drain c "reader" "atr");
  check_eq "card got (headers and data; the INS repeated once)" show_hexes [ 0x00; 0xB0; 0x00; 0x00; 0x04; 0x00; 0xD6; 0x00; 0x10; 0x03; 0x11; 0x22; 0x33 ] cd.got;
  check_eq "READ BINARY data" show_hexes rd_data (drain c "reader" "resp");
  check_eq "SW1 SW2 x2" show_hexes [ 0x90; 0x00; 0x90; 0x00 ] (drain c "reader" "sw");
  check_timing bn c cd ~n_extra:2;
  print_endline "iso7816: inverse convention (TS 3F), TB1 TC1(N=5), one READ BINARY";
  let atr_inv = [ 0x3F; 0x60; 0x00; 0x05 ] in
  let bn, c, cd = session ~inv:true ~atr:atr_inv ~corrupt_atr:2 ~cmds:[ (1, [ 0x00; 0xB0; 0x00; 0x00; 0x02 ], []) ] () in
  check_eq "reader status" show_status I.Busy (I.status c "reader");
  check_eq "ATR (inverse)" show_hexes atr_inv (drain c "reader" "atr");
  check_eq "card got" show_hexes [ 0x00; 0xB0; 0x00; 0x00; 0x02 ] cd.got;
  check_eq "data" show_hexes [ 0xDE; 0xAD ] (drain c "reader" "resp");
  check_eq "SW" show_hexes [ 0x90; 0x00 ] (drain c "reader" "sw");
  check_timing bn c cd ~n_extra:5;
  if Iso7816.neutral then begin
    print_endline "iso7816: the anchored form (windows and guards from anchors), direct convention";
    let bn, c, cd = session ~prog:(Lazy.force Iso7816.board_anchored) ~inv:false ~atr ~corrupt_atr:3 ~cmds () in
    check_eq "anchored: ATR" show_hexes atr (drain c "reader" "atr");
    check_eq "anchored: card got" show_hexes [ 0x00; 0xB0; 0x00; 0x00; 0x04; 0x00; 0xD6; 0x00; 0x10; 0x03; 0x11; 0x22; 0x33 ] cd.got;
    check_eq "anchored: SW" show_hexes [ 0x90; 0x00; 0x90; 0x00 ] (drain c "reader" "sw");
    check_timing bn c cd ~n_extra:2
  end
