(* SWIM host against a behavioural STM8 target written from UM0470 (see
   swim.ml): it measures each low pulse on the wire; with NRST low it
   counts the entry pulses (4 of ~500 us, 4 of ~250 us) and answers with
   the 16 us sync pulse; then it decodes bits by their low time (shorter
   than half a bit: 1), frames them (header, 3 or 8 data bits, parity),
   ACKs each frame after its last bit (or NACKs it, on request or a bad
   parity), and runs SRST / ROTF / WOTF on a 24-bit memory. Its own bits
   are 2 + 20 (or 20 + 2) SWIM clocks of 7.5 cycles, 22 at low speed and
   10 at high speed (SWIM_CSR.HS). *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uio = Proto.uio

type rx = Entry of int | Idle | Frame of bool list (* bits, reversed *) | Wait_ack | Silent

type tgt = {
  mem : (int, int) Hashtbl.t;
  mutable hs : bool;
  mutable st : rx;
  mutable fell : int;
  mutable q : (int * bool) list; (* (cycle, drive low) *)
  mutable drv : bool; (* pulling low *)
  mutable busy_until : int; (* sending *)
  mutable proto : int list; (* bytes of the current command, reversed *)
  mutable cmd : int;
  mutable nack_next : int; (* NACK this many host frames *)
  mutable bad_parity_next : int; (* send this many target frames with a wrong parity *)
  mutable srst : int;
  mutable nacks_from_host : int;
  mutable frames_in : int;
  mutable sync_at : int;
  mutable entry_pulses : int list;
  mutable rd : int list; (* ROTF bytes to send *)
  mutable got_bits : int; (* debug *)
}

let mk () =
  { mem = Hashtbl.create 16; hs = false; st = Silent; fell = -1; q = []; drv = false; busy_until = 0; proto = []; cmd = -1; nack_next = 0;
    bad_parity_next = 0; srst = 0; nacks_from_host = 0; frames_in = 0; sync_at = -1; entry_pulses = []; rd = []; got_bits = 0 }

let clk = 7.5
let bit_len t = if t.hs then 75 else 165
let short t = if t.hs then 15 else 15 (* 2 clocks *)
let long t = if t.hs then 60 else 150 (* 8 or 20 clocks *)
let gap = 20

(* queue the bits from [at]: each a low then released *)
let send_bits t at bits =
  let n = List.length bits in
  t.q <- t.q @ List.concat (List.mapi (fun i b -> let s = at + (i * bit_len t) in [ (s, true); (s + if b then short t else long t), false ]) bits);
  t.busy_until <- at + (n * bit_len t)

let par v n = let p = ref 0 in for i = 0 to n - 1 do p := !p lxor ((v lsr i) land 1) done; !p = 1
let msb n v = List.init n (fun i -> (v lsr (n - 1 - i)) land 1 = 1)

let send_rotf t at =
  match t.rd with
  | [] -> t.st <- Idle
  | v :: _ ->
      let p = par v 8 in
      let p = if t.bad_parity_next > 0 then (t.bad_parity_next <- t.bad_parity_next - 1; not p) else p in
      send_bits t at ((true :: msb 8 v) @ [ p ]);
      t.st <- Wait_ack

(* a host frame is complete: [data], [bits] long *)
let host_frame t now data ok =
  let ack = ok && t.nack_next = 0 in
  if t.nack_next > 0 then t.nack_next <- t.nack_next - 1;
  send_bits t (now + gap) [ ack ];
  t.frames_in <- t.frames_in + 1;
  if ack then begin
    if t.cmd < 0 then (
      t.cmd <- data; t.proto <- [];
      if data = 0 then (t.srst <- t.srst + 1; t.cmd <- -1))
    else begin
      t.proto <- data :: t.proto;
      let p = List.rev t.proto in
      match p with
      | n :: e :: h :: l :: rest ->
          let a = (e lsl 16) lor (h lsl 8) lor l in
          if t.cmd = 0b010 then (
            (match rest with
            | [] -> ()
            | _ ->
                let i = List.length rest - 1 in
                let v = List.nth rest i in
                Hashtbl.replace t.mem (a + i) v;
                if a + i = 0x7F80 then t.hs <- v land 0x10 <> 0);
            if List.length rest = n then t.cmd <- -1)
          else if t.cmd = 0b001 && rest = [] then (
            t.rd <- List.init n (fun i -> Option.value ~default:((a + i) land 0xFF) (Hashtbl.find_opt t.mem (a + i)));
            t.cmd <- -1;
            (* the first data frame after our ACK *)
            let at = t.busy_until + gap in
            t.st <- Idle;
            send_rotf t at)
      | _ -> ()
    end
  end

(* a low pulse of [len] cycles ended at [now] *)
let pulse t now len =
  match t.st with
  | Silent -> ()
  | Entry k ->
      let want = if k < 4 then 30000 else 15000 in
      if abs (len - want) < want / 10 then (
        t.entry_pulses <- len :: t.entry_pulses;
        if k = 7 then (
          (* the sync pulse, 20 us after the last pulse *)
          t.sync_at <- now + 1200;
          t.q <- [ (now + 1200, true); (now + 1200 + 960, false) ];
          t.busy_until <- now + 1200 + 960;
          t.st <- Idle)
        else t.st <- Entry (k + 1))
      else t.st <- Entry 0
  | Wait_ack ->
      let b = len < (bit_len t / 2) in
      if not b then t.nacks_from_host <- t.nacks_from_host + 1
      else t.rd <- List.tl t.rd;
      t.st <- Idle;
      if t.rd <> [] then send_rotf t (now + (if b then long t else short t) + gap)
  | Idle | Frame _ -> (
      let b = len < (bit_len t / 2) in
      t.got_bits <- t.got_bits + 1;
      let bits = match t.st with Frame l -> b :: l | _ -> [ b ] in
      let bits_in = List.rev bits in
      let need = if t.cmd < 0 then 5 else 10 in
      if List.hd bits_in then t.st <- Idle (* a target header: not for us *)
      else if List.length bits_in < need then t.st <- Frame bits
      else begin
        t.st <- Idle;
        let data = List.filteri (fun i _ -> i >= 1 && i < need - 1) bits_in in
        let v = List.fold_left (fun a x -> (a lsl 1) lor if x then 1 else 0) 0 data in
        let p = List.nth bits_in (need - 1) in
        let ok = par v (need - 2) = p in
        (* the ACK after the parity bit's end *)
        host_frame t (now + if b then long t else short t) v ok
      end)

let run () =
  let p = Proto.ir Swim.swim_board in
  let bn = bench [ p ] [ ("swim", [ (0, uio 0) ]); ("nrst", [ (0, uio 1) ]) ] in
  let c = chip bn 0 in
  let h = "swim_host" in
  let t = mk () in
  let lv n = match bn.last.(net bn n) with Some v -> v | None -> true in
  let prev = ref true and was_reset = ref false and nrst_low_edges = ref 0 in
  let min_bit = ref max_int and last_fall = ref (-1) in
  drive bn "swim" (fun now ->
      let nrst = lv "nrst" in
      if (not nrst) && not !was_reset then (incr nrst_low_edges; t.st <- Entry 0);
      was_reset := not nrst;
      (match t.q with (at, d) :: r when at <= now -> t.drv <- d; t.q <- r | _ -> ());
      let w = lv "swim" in
      if (not w) && !prev then (
        t.fell <- now;
        if !last_fall >= 0 && now - !last_fall < !min_bit && t.st <> Silent && now > t.sync_at + 960 then min_bit := now - !last_fall;
        last_fall := now);
      if w && (not !prev) && t.fell >= 0 then (
        (* ignore our own pulses *)
        if now > t.busy_until + 1 then pulse t now (now - t.fell));
      prev := w;
      if t.drv then Some { I.value = false; enable = true } else None);
  let w n wd v = I.write c h n (bits wd v) in
  w "retries" 4 3;
  let go tr =
    let t0 = bn.now in
    I.start c h tr;
    step bn;
    run_until bn (fun () -> I.status c h <> I.Busy) ~limit:2_000_000;
    t0
  in
  print_endline "swim: host -> STM8 target model";
  ignore (I.push c h "wdata" (bits 8 0xA0));
  let t0 = go "connect" in
  check_eq "connect status" show_status I.Done (I.status c h);
  check_eq "entry pulses seen (cycles; the release's drive is 1 more)" show_ints [ 30001; 30001; 30001; 30001; 15001; 15001; 15001; 15001 ] (List.rev t.entry_pulses);
  check_eq "sync pulse measured (16 us = 960; seen 2 late, edge to edge)" show_int 960 (int (I.read c h "sync_len"));
  check_eq "SWIM_CSR = 0xA0" show_hex 0xA0 (Option.value ~default:(-1) (Hashtbl.find_opt t.mem 0x7F80));
  check_eq "NRST pulled low once, released at the end" show_ints [ 1; 1 ] [ !nrst_low_edges; if lv "nrst" then 1 else 0 ];
  Printf.printf "  connect took %d cycles\n" (bn.now - t0);
  (* bit timing of the host's frames: low pulses of 15 or 150 cycles *)
  let lows =
    let e = edges_from bn "swim" (t.sync_at + 960) in
    let rec go acc = function (f, false) :: ((r, true) :: _ as rest) -> go ((r - f) :: acc) rest | _ :: rest -> go acc rest | [] -> acc in
    List.sort_uniq compare (go [] e)
  in
  check_eq "low times on the wire (both sides, low speed): 2 or 20 clocks" show_ints [ 15; 150 ] lows;
  check_eq "bit period (fall to fall) at least 22 clocks" show_int 165 !min_bit;
  (* WOTF 3 bytes at 0x00 0x12 0x34 *)
  w "hs" 1 0; w "n" 8 3; w "address" 24 0x001234;
  List.iter (fun v -> ignore (I.push c h "wdata" (bits 8 v))) [ 0xDE; 0xAD; 0x5A ];
  ignore (go "wotf_tr");
  check_eq "WOTF status" show_status I.Done (I.status c h);
  check_eq "WOTF wrote" show_hexes [ 0xDE; 0xAD; 0x5A ] (List.map (fun a -> Option.value ~default:(-1) (Hashtbl.find_opt t.mem a)) [ 0x1234; 0x1235; 0x1236 ]);
  (* ROTF them back *)
  let tr = go "rotf_tr" in
  let fl = List.filter_map (fun (c, v) -> if v then None else Some c) (edges_from bn "swim" tr) in
  let rec mind acc = function a :: (b :: _ as r) -> mind (min acc (b - a)) r | _ -> acc in
  check_eq "ROTF: shortest fall to fall (a bit, 165)" show_int 165 (mind max_int fl);
  check_eq "ROTF status" show_status I.Done (I.status c h);
  check_eq "ROTF read" show_hexes [ 0xDE; 0xAD; 0x5A ] (drain c h "rdata");
  (* a NACK: the host sends the frame again *)
  t.nack_next <- 1;
  let f0 = t.frames_in in
  List.iter (fun v -> ignore (I.push c h "wdata" (bits 8 v))) [ 1; 2; 3 ];
  ignore (go "wotf_tr");
  check_eq "WOTF after a NACK" show_status I.Done (I.status c h);
  check_eq "frames: command, N, 3 address, 3 data, 1 resent" show_int (1 + 4 + 3 + 1) (t.frames_in - f0);
  check_eq "WOTF data" show_hexes [ 1; 2; 3 ] (List.map (fun a -> Hashtbl.find t.mem a) [ 0x1234; 0x1235; 0x1236 ]);
  (* a bad parity from the target: the host NACKs, the target resends *)
  t.bad_parity_next <- 1;
  ignore (go "rotf_tr");
  check_eq "ROTF with one bad parity" show_status I.Done (I.status c h);
  check_eq "host NACKed once" show_int 1 t.nacks_from_host;
  check_eq "ROTF data" show_hexes [ 1; 2; 3 ] (drain c h "rdata");
  (* SRST *)
  ignore (go "srst_tr");
  check_eq "SRST" show_ints [ 1 ] [ t.srst ];
  (* high speed: SWIM_CSR.HS, then 10-clock bits *)
  w "n" 8 1; w "address" 24 0x7F80;
  ignore (I.push c h "wdata" (bits 8 0xB0));
  ignore (go "wotf_tr");
  check "target in high speed" t.hs;
  w "hs" 1 1; w "n" 8 2; w "address" 24 0x001234;
  let f1 = t.frames_in and b1 = t.got_bits in
  let t1 = go "rotf_tr" in
  Printf.printf "  (high speed ROTF: target took %d frames, %d bits; state %s)\n" (t.frames_in - f1) (t.got_bits - b1)
    (match t.st with Idle -> "idle" | Frame l -> Printf.sprintf "frame of %d" (List.length l) | Wait_ack -> "wait ack" | Entry _ -> "entry" | Silent -> "silent");
  check_eq "ROTF at high speed" show_status I.Done (I.status c h);
  check_eq "ROTF data (high speed)" show_hexes [ 1; 2 ] (drain c h "rdata");
  let lows =
    let e = edges_from bn "swim" t1 in
    let rec go acc = function (f, false) :: ((r, true) :: _ as rest) -> go ((r - f) :: acc) rest | _ :: rest -> go acc rest | [] -> acc in
    List.sort_uniq compare (go [] e)
  in
  check_eq "low times at high speed: 2 or 8 clocks" show_ints [ 15; 60 ] lows;
  (* a target that always NACKs, then none *)
  t.hs <- false; t.st <- Idle; w "hs" 1 0;
  t.nack_next <- 100;
  ignore (go "srst_tr");
  check_eq "always NACK: Nacked after 3 retries" show_status (I.Failed 3) (I.status c h);
  t.nack_next <- 0;
  t.st <- Silent;
  let t2 = go "srst_tr" in
  check_eq "no target: No_ack" show_status (I.Failed 2) (I.status c h);
  Printf.printf "  ACK timeout after %d cycles\n" (bn.now - t2);
  ignore clk
