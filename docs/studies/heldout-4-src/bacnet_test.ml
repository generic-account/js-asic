(* BACnet MS/TP: two master nodes (chips, TS 1 and 3, Max_Master 3) on an
   RS-485 bus model (each chip's tx where its DE is high, else a
   behavioural device's drive, else idle 1 by the fail-safe bias); the
   wire is decoded as frames and checked against 135 (see bacnet.ml):
   Annex G's CRC octet algorithms (written here from memory of G.1/G.2),
   NO_TOKEN's silence, the T_usage_timeout windows, T_turnaround and
   T_reply_delay / T_usage_delay, the poll for master finding the other
   node, token passing with data frames each way, and the PASS_TOKEN
   retry and successor search once node 3 stops (to sole master).
   E2E_OUT or H4_SHORT: one node and a behavioural master (a PFM to it,
   then the token). *)
open Protodsl
open Dut
open Harness
module I = Interp

let ui = Proto.ui and uo = Proto.uo
let short = Sys.getenv_opt "E2E_OUT" <> None || Sys.getenv_opt "H4_SHORT" <> None
let bit = Bacnet.bit
let ms n = n * 60_000
let m = "mstp_master"

(* Annex G.1 / G.2 [135 (mem)] *)
let hcrc_step crc d =
  let c = (crc lxor d) land 0xFF in
  let c = c lxor (c lsl 1) lxor (c lsl 2) lxor (c lsl 3) lxor (c lsl 4) lxor (c lsl 5) lxor (c lsl 6) lxor (c lsl 7) in
  ((c land 0xFE) lxor ((c lsr 8) land 1)) land 0xFF
let header_crc l = 0xFF lxor List.fold_left hcrc_step 0xFF l
let dcrc_step crc d =
  let lo = (crc land 0xFF) lxor d in
  ((crc lsr 8) lxor (lo lsl 8) lxor (lo lsl 3) lxor (lo lsl 12) lxor (lo lsr 4) lxor (lo land 0x0F) lxor ((lo land 0x0F) lsl 7)) land 0xFFFF
let data_crc l = 0xFFFF lxor List.fold_left dcrc_step 0xFFFF l

let frame_bytes ft da sa data =
  let n = List.length data in
  let h = [ ft; da; sa; n lsr 8; n land 0xFF ] in
  [ 0x55; 0xFF ] @ h @ [ header_crc h ] @ if n = 0 then [] else let c = data_crc data in data @ [ c land 0xFF; c lsr 8 ]

(* characters on the bus from [from]: (start, byte) *)
let chars_on bn from =
  let e = edges bn "bus" in
  let level_at t = List.fold_left (fun v (c, l) -> if c <= t then l else v) true e in
  let e = List.filter (fun (c, _) -> c >= from) e in
  let rec go t acc =
    match List.find_opt (fun (c, l) -> c > t && not l) e with
    | None -> List.rev acc
    | Some (s, _) ->
        let v = List.fold_left (fun a k -> a lor ((if level_at (s + (bit * (k + 1)) + (bit / 2)) then 1 else 0) lsl k)) 0 (List.init 8 Fun.id) in
        go (s + (bit * 9) + (bit / 2)) ((s, v) :: acc)
  in
  go (from - 1) []

(* frames: characters less than 3 character times apart; (start, end of
   the last stop bit, bytes) *)
let frames_on bn from =
  let rec group = function
    | [] -> []
    | (s, v) :: r ->
        let rec take last acc = function (s', v') :: r' when s' - last < 30 * bit -> take s' (v' :: acc) r' | rest -> (last, List.rev acc, rest) in
        let last, bs, rest = take s [ v ] r in
        (s, last + (10 * bit), bs) :: group rest
  in
  group (chars_on bn from)

let show_frame (s, e, b) = Printf.sprintf "%d-%d [%s]" s e (String.concat " " (List.map (Printf.sprintf "%02X") b))
let ftype (_, _, b) = match b with 0x55 :: 0xFF :: t :: d :: s :: _ -> (t, d, s) | _ -> (-1, -1, -1)

type dev = { mutable plan : (int * bool) list; mutable drv : bool option }

let uart_plan t0 bytes =
  List.concat (List.mapi (fun k c -> List.mapi (fun i v -> (t0 + (((k * 10) + i) * bit), v)) ((false :: List.init 8 (fun i -> (c lsr i) land 1 = 1)) @ [ true ])) bytes)
  @ [ (t0 + (List.length bytes * 10 * bit), true) ]

let mk_bench n =
  let p = Proto.ir Bacnet.bacnet_board in
  let nets = List.concat (List.init n (fun i -> [ (Printf.sprintf "tx%d" i, [ (i, uo 0) ]); (Printf.sprintf "de%d" i, [ (i, uo 1) ]) ])) in
  let bn = bench (List.init n (fun _ -> p)) (nets @ [ ("bus", List.init n (fun i -> (i, ui 0))) ]) in
  let d = { plan = []; drv = None } and conflicts = ref 0 in
  let lv nm = match bn.last.(net bn nm) with Some v -> v | None -> false in
  drive bn "bus" (fun now ->
      (match d.plan with (t, v) :: r when t <= now -> d.drv <- (if r = [] then None else Some v); d.plan <- r | _ -> ());
      let drivers = List.filter (fun i -> lv (Printf.sprintf "de%d" i)) (List.init n Fun.id) in
      if List.length drivers + (if d.drv = None then 0 else 1) > 1 then incr conflicts;
      let v = match drivers with i :: _ -> lv (Printf.sprintf "tx%d" i) | [] -> Option.value d.drv ~default:true in
      Some { I.value = v; enable = true });
  (bn, d, conflicts)

let setup c ~ts ~maxm =
  I.write c m "ts" (bits 7 ts);
  I.write c m "max_master" (bits 7 maxm);
  I.write c m "slot_wait" (bits 27 (ts * ms 10));
  I.start c m "node"

let push_frame c da data = List.iter (fun v -> ignore (I.push c m "tx_q" (bits 8 v))) ([ da; List.length data lsr 8; List.length data land 0xFF ] @ data)
let crc_ok (_, _, b) = match b with
  | 0x55 :: 0xFF :: t :: d :: s :: lh :: ll :: hc :: rest ->
      hc = header_crc [ t; d; s; lh; ll ] && (let n = (lh lsl 8) lor ll in n = 0 && rest = [] || (List.length rest = n + 2 && let data = List.filteri (fun i _ -> i < n) rest in let c = data_crc data in List.nth rest n = c land 0xFF && List.nth rest (n + 1) = c lsr 8))
  | _ -> false

let run () =
  print_endline "bacnet: Annex G against the crc items' parameters";
  (* the bench's octet algorithms and the wire-order crc of the items must agree; the
     test frame is a token from 5 to 0x10 *)
  Printf.printf "  token 05 -> 10: header CRC %02X; data CRC of 01 22 30: %04X\n" (header_crc [ 0; 0x10; 5; 0; 0 ]) (data_crc [ 0x01; 0x22; 0x30 ]);
  let gap a b = let (_, e, _) = a and (s, _, _) = b in s - e in
  if short then begin
    print_endline "bacnet: one node (TS 1), a behavioural master (TS 0)";
    let bn, d, conflicts = mk_bench 1 in
    let c = chip bn 0 in
    setup c ~ts:1 ~maxm:3;
    push_frame c 0 [ 0xA5; 0x5A ];
    let pfm = frame_bytes 1 1 0 [] in
    d.plan <- uart_plan 2000 pfm;
    run bn (2000 + (14 * 10 * bit) + ms 2);
    (* the token: node 1 sends its data frame, then polls PS + 1 = 2 *)
    let t1 = bn.now in
    d.plan <- uart_plan t1 (frame_bytes 0 1 0 []);
    run bn ((10 * 10 * bit) + ms 2 + (30 * 10 * bit));
    let fs = frames_on bn 0 in
    List.iter (fun f -> Printf.printf "  %s\n" (show_frame f)) fs;
    (match fs with
    | f0 :: f1 :: f2 :: f3 :: f4 :: _ ->
        check_eq "RPFM 1 -> 0" show_hexes (frame_bytes 2 0 1 []) (let _, _, b = f1 in b);
        Printf.printf "  RPFM after %d cycles (turnaround %d, reply delay %d)\n" (gap f0 f1) (40 * bit) (ms 250);
        check "RPFM after T_turnaround, within T_reply_delay" (gap f0 f1 >= 40 * bit && gap f0 f1 <= ms 250);
        check_eq "data frame 1 -> 0 (DNER, CRCs)" show_hexes (frame_bytes 6 0 1 [ 0xA5; 0x5A ]) (let _, _, b = f3 in b);
        Printf.printf "  data frame after the token: %d cycles\n" (gap f2 f3);
        check "data frame after T_turnaround, within T_usage_delay" (gap f2 f3 >= 40 * bit && gap f2 f3 <= ms 15);
        check_eq "then PFM 1 -> 2" show_hexes (frame_bytes 1 2 1 []) (let _, _, b = f4 in b);
        check "PFM after T_turnaround" (gap f3 f4 >= 40 * bit)
    | _ -> check "5 frames" false);
    check_eq "events: RPFM, token, data, PFM" show_ints [ 4; 1; 5; 3 ] (drain c m "events");
    check_eq "no bus conflict" show_int 0 !conflicts
  end
  else begin
    print_endline "bacnet: two masters TS 1 and 3 (Max_Master 3), cold start";
    let bn, _d, conflicts = mk_bench 2 in
    let n1 = chip bn 0 and n3 = chip bn 1 in
    setup n1 ~ts:1 ~maxm:3;
    setup n3 ~ts:3 ~maxm:3;
    push_frame n3 1 [ 0x01; 0x22; 0x30; 0x44; 0x55 ];
    push_frame n1 0xFF [ 0x10; 0x08; 0x00 ];
    let ev1 = ref [] in
    let tokens1 () = ev1 := !ev1 @ drain n1 m "events"; List.length (List.filter (( = ) 1) !ev1) in
    run_until bn (fun () -> bn.now mod 1000 = 0 && tokens1 () >= 3) ~limit:60_000_000;
    run bn (ms 2);
    let fs = frames_on bn 0 in
    List.iter (fun f -> Printf.printf "  %s\n" (show_frame f)) (List.filteri (fun i _ -> i < 16) fs);
    check "every frame's CRCs as Annex G" (List.for_all crc_ok fs);
    check_eq "no bus conflict" show_int 0 !conflicts;
    let arr = Array.of_list fs in
    let t i = ftype arr.(i) in
    (match fs with
    | f0 :: _ ->
        let s0, _, _ = f0 in
        Printf.printf "  first frame at %d cycles (T_no_token + T_slot = %d)\n" s0 (ms 510);
        check "node 1 breaks the silence after T_no_token + T_slot x 1" (s0 >= ms 510 && s0 <= ms 510 + 40_000)
    | [] -> ());
    check_eq "frames: PFM 1->2, PFM 1->3, RPFM 3->1, token 1->3, data 3->1, PFM 3->0, PFM 3->1, RPFM 1->3, token 3->1, data 1->FF"
      (fun l -> String.concat " " (List.map (fun (a, b, c) -> Printf.sprintf "%d:%d>%d" a c b) l))
      [ (1, 2, 1); (1, 3, 1); (2, 1, 3); (0, 3, 1); (6, 1, 3); (1, 0, 3); (1, 1, 3); (2, 3, 1); (0, 1, 3); (6, 0xFF, 1) ]
      (List.init (min 10 (Array.length arr)) t);
    if Array.length arr >= 10 then begin
      Printf.printf "  PFM->PFM (no answer) %d, PFM->RPFM %d, RPFM->token %d, token->data %d\n" (gap arr.(0) arr.(1)) (gap arr.(1) arr.(2)) (gap arr.(2) arr.(3)) (gap arr.(3) arr.(4));
      check "no answer: the next PFM T_usage_timeout (20 ms) + T_turnaround on" (gap arr.(0) arr.(1) >= ms 20 && gap arr.(0) arr.(1) <= ms 20 + 40_000);
      check "RPFM after T_turnaround, within T_reply_delay" (gap arr.(1) arr.(2) >= 40 * bit && gap arr.(1) arr.(2) <= ms 250);
      check "token after T_turnaround, within T_usage_delay" (gap arr.(2) arr.(3) >= 40 * bit && gap arr.(2) arr.(3) <= ms 15);
      check "data after the token within T_usage_delay" (gap arr.(3) arr.(4) >= 40 * bit && gap arr.(3) arr.(4) <= ms 15)
    end;
    check_eq "node 1 host: the data frame from 3" show_hexes [ 0x01; 0x22; 0x30; 0x44; 0x55 ] (drain n1 m "rx_data");
    check_eq "node 1 rx_hdr: ok, DNER, from 3, 5 octets" show_hexes [ (1 lsl 19) lor (6 lsl 16) lor (3 lsl 8) lor 5 ] (drain n1 m "rx_hdr");
    check_eq "node 3 host: the broadcast from 1" show_hexes [ 0x10; 0x08; 0x00 ] (drain n3 m "rx_data");
    (* node 3 goes away: node 1 retries the token once, then looks for a successor, and is sole master *)
    print_endline "bacnet: node 3 stops: retry, poll, sole master";
    run_until bn (fun () -> bn.now mod 100 = 0 && tokens1 () >= 4) ~limit:10_000_000;
    I.stop n3 m;
    let t0 = bn.now in
    ignore (drain n1 m "events");
    run_until bn (fun () -> bn.now mod 1000 = 0 && List.mem 6 (drain n1 m "events")) ~limit:20_000_000;
    let fs = frames_on bn t0 in
    List.iter (fun f -> Printf.printf "  %s\n" (show_frame f)) fs;
    let tl = List.map ftype fs in
    (* node 1 may poll PS on its N_poll-th token: skip PFMs before the first token *)
    let rec from_token = function ((0, 3, 1) :: _) as l -> l | _ :: r -> from_token r | [] -> [] in
    let fs' = List.filter (fun f -> List.mem (ftype f) [ (0, 3, 1); (1, 0, 1); (1, 2, 1); (1, 3, 1) ]) fs in
    ignore fs';
    (* 9.5.6.6 FindNewSuccessor: PS = NS + 1 = 0; on no answer PS + 1 = 1 = TS: sole master *)
    check_eq "token 1->3, again, then PFM 1->0 (NS + 1), then sole master (event 6, no more frames)"
      (fun l -> String.concat " " (List.map (fun (a, b, c) -> Printf.sprintf "%d:%d>%d" a c b) l))
      [ (0, 3, 1); (0, 3, 1); (1, 0, 1) ]
      (from_token tl);
    let rec two = function ((s, e, b) as a) :: (b' :: _ as r) -> if ftype a = (0, 3, 1) && ftype b' = (0, 3, 1) then Some (gap a b') else (ignore (s, e, b); two r) | _ -> None in
    match two fs with
    | Some g -> Printf.printf "  token retry after %d cycles\n" g; check "retry T_usage_timeout after the first" (g >= ms 20 && g <= ms 20 + 40_000)
    | None -> check "a token retry" false
  end
