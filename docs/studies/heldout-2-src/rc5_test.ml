(* RC-5: transmitter -> ideal 36 kHz demodulator model -> receiver, on one chip.
   Demodulator (TSOP-like): output low at t iff ir_out was high in some
   cycle of [t - 1112, t] (1112 = the carrier's off time), so a burst of 32
   carrier periods is low for exactly 32 * 1668 = 53376 cycles. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and ui = Proto.ui

let fast_stepper b =
  let wires = Array.map (fun _ -> Array.make I.pins true) b.chips in
  fun () ->
    let outs = Array.map I.outputs b.chips in
    Array.iteri (fun c o -> let w = wires.(c) in for p = 0 to I.pins - 1 do let x = o.(p) in w.(p) <- (not x.I.enable) || x.I.value done) outs;
    Array.iteri
      (fun i (_, ends) ->
        let low = ref false in
        List.iter (fun (c, p) -> let x = outs.(c).(p) in if x.I.enable && not x.I.value then low := true) ends;
        (match b.ext.(i) b.now with Some x when x.I.enable && not x.I.value -> low := true | _ -> ());
        let v = not !low in
        List.iter (fun (c, p) -> wires.(c).(p) <- v) ends;
        (match b.last.(i) with Some l when l <> v -> b.edges.(i) <- (b.now, v) :: b.edges.(i) | _ -> ());
        b.last.(i) <- Some v)
      b.nets;
    Array.iteri (fun i c -> ignore (I.step c wires.(i))) b.chips;
    b.now <- b.now + 1

let level b name = match b.last.(net b name) with Some v -> v | None -> true
let diffs = function [] -> [] | x :: rest -> List.rev (fst (List.fold_left (fun (acc, p) y -> ((y - p) :: acc, y)) ([], x) rest))

(* the RC-5 half-bit levels at the demodulator (true = high = space) *)
let halves word14 =
  List.concat (List.init 14 (fun i -> let b = (word14 lsr (13 - i)) land 1 = 1 in if b then [ true; false ] else [ false; true ]))

(* the demod edge times a frame should make, from its first fall at f *)
let expected_edges f word14 =
  let h = halves word14 in
  (* drop the first half (high = idle for S1 = 1) *)
  let h = List.tl h in
  let rec go t prev = function
    | [] -> if prev then [] else [ (t, true) ]
    | l :: r -> if l <> prev then (t, l) :: go (t + 53376) l r else go (t + 53376) l r
  in
  (f, false) :: go (f + 53376) false (List.tl h)

let run_once ~stretch =
  Printf.printf "rc5: transmitter -> demodulator model (bursts %+d cycles) -> receiver\n" stretch;
  let bn = bench [ Proto.ir Rc5.rc5_board ] [ ("ir", [ (0, uo 0) ]); ("dem", [ (0, ui 0) ]) ] in
  let last_high = ref (-100_000) in
  drive bn "dem" (fun now ->
      if level bn "ir" then last_high := now;
      if now - !last_high <= 1112 + stretch then Some { I.value = false; enable = true } else None);
  let c = chip bn 0 in
  (* key 1: addr 0x05, cmd 0x35 (bit 6 = 0, so S2 = 1), one repeat; key 2: addr 0x1A, cmd 0x45 (S2 = 0), none *)
  ignore (I.push c "rc5_tx" "tx_cmd" (bits 20 ((1 lsl 12) lor (0x05 lsl 7) lor 0x35)));
  ignore (I.push c "rc5_tx" "tx_cmd" (bits 20 ((0x1A lsl 7) lor 0x45)));
  I.start c "rc5_rx" "receive_rc5";
  let st = fast_stepper bn in
  (* the receiver first needs 2.5 ms of idle line *)
  for _ = 1 to 200_000 do st () done;
  I.start c "rc5_tx" "send_rc5";
  let log = ref [] in
  for i = 1 to 15_500_000 do st (); if i mod 100_000 = 0 then (match I.pop c "rc5_rx" "rx_codes" with Some v -> log := (i, int v) :: !log; Printf.printf "  (pop at %d: 0x%x)\n" i (int v) | None -> ()) done;
  let w st t a cmd = (st lsl 13) lor (t lsl 12) lor (a lsl 7) lor cmd in
  check_eq "rx_codes: Code t1 05:35, Repeat t1 05:35, Code t0 1A:45" show_hexes
    [ w 0 1 0x05 0x35; w 1 1 0x05 0x35; w 0 0 0x1A 0x45 ]
    (List.rev_map snd !log @ drain c "rc5_rx" "rx_codes");
  let dem = edges bn "dem" in
  (* frame starts: falls after >= 20 ms high *)
  let rec starts prev = function
    | (t, false) :: r -> if t - prev > 1_200_000 then t :: starts t r else starts t r
    | (t, true) :: r -> starts t r
    | [] -> []
  in
  let ss = starts (-2_000_000) dem in
  Printf.printf "  (frame starts %s; diffs %s)\n" (show_ints ss) (show_ints (diffs ss));
  let word s2 t a cmd6 = (1 lsl 13) lor (s2 lsl 12) lor (t lsl 11) lor (a lsl 6) lor cmd6 in
  let frames = [ word 1 1 0x05 0x35; word 1 1 0x05 0x35; word 0 0 0x1A 0x05 ] in
  if stretch = 0 then (match ss with
  | [ f1; f2; f3 ] ->
      List.iteri
        (fun i (f, wd) ->
          let got = List.filter (fun (t, _) -> t >= f && t < f + 14 * 106752 + 1000) dem in
          check_eq (Printf.sprintf "frame %d: Manchester halves of 53376 cycles (889.6 us)" i) (fun l -> string_of_int (List.length l) ^ " edges")
            (expected_edges f wd) got)
        [ (f1, List.nth frames 0); (f2, List.nth frames 1); (f3, List.nth frames 2) ];
      Printf.printf "  (repeat period %d cycles; 4096 carrier periods = 6832128 = 113.87 ms; spec 113.778)\n" (f2 - f1);
      check "repeat period within 6832128 .. +25 (run cycles before the send)" (f2 - f1 >= 6_832_128 && f2 - f1 <= 6_832_153)
  | _ -> check "three frames" false);
  let ir = edges bn "ir" in
  let rises = List.filter_map (fun (t, v) -> if v && t < 60_000 + List.hd ss then Some t else None) ir in
  check "first burst: 32 carrier periods of 1668 cycles (35.97 kHz)" (List.length rises = 32 && List.for_all (fun d -> d = 1668) (diffs rises));
  ()

let () =
  run_once ~stretch:0;
  (* a TSOP's output distortion: bursts 150 us longer (spaces shorter) *)
  run_once ~stretch:9000;
  exit (if !failures = 0 then 0 else 1)
