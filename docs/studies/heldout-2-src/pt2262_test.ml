(* PT2262 / EV1527: encoders -> OOK channel model (with idle noise) -> decoder.
   The receiver net follows the selected encoder pin; before each burst of
   words, the channel adds random noise pulses (50..400 us high, 0.3..3 ms
   apart), as an OOK receiver's AGC does in silence. *)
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

(* tri-state symbols to pulse pairs: '0' -> 00, '1' -> 11, 'F' -> 01, A0 first *)
let pt_raw s = String.fold_left (fun acc ch -> (acc lsl 2) lor match ch with '0' -> 0 | '1' -> 3 | _ -> 1) 0 s

let () =
  print_endline "pt2262: encoders -> noisy OOK channel -> decoder";
  let bn = bench [ Proto.ir Pt2262.pt2262_board ] [ ("a", [ (0, uo 0) ]); ("b", [ (0, uo 1) ]); ("rx", [ (0, ui 0) ]) ] in
  let src = ref "a" and noise_until = ref 0 in
  Random.init 7;
  let nz_on = ref false and nz_next = ref 0 in
  drive bn "rx" (fun now ->
      let sig_hi = level bn !src in
      if now < !noise_until && now >= !nz_next then (
        nz_on := not !nz_on;
        nz_next := now + if !nz_on then 3000 + Random.int 21000 else 18000 + Random.int 162000);
      let noise = now < !noise_until && !nz_on in
      if sig_hi || noise then None else Some { I.value = false; enable = true });
  let c = chip bn 0 in
  let st = fast_stepper bn in
  let run n = for _ = 1 to n do st () done in
  (* PT2262 at u = 350 us: "01F0F110FF01", 4 repeats (5 words) *)
  let code1 = "01F0F110FF01" in
  let r1 = pt_raw code1 in
  I.write c "encoder_rf_a" "rf_a_ev1527" (bits 1 0);
  I.start c "decoder" "decode";
  noise_until := 1_200_000;
  run 1_300_000;
  ignore (I.push c "encoder_rf_a" "rf_a_words" (bits 32 ((4 lsl 24) lor r1)));
  I.start c "encoder_rf_a" "send_code";
  let t_a = bn.now in
  run 14_500_000;
  let got1 = drain c "decoder" "codes" in
  check_eq ("PT2262 " ^ code1 ^ ": one confirmed code, pt_valid") show_hexes [ (1 lsl 25) lor (r1 lsl 1) lor 1 ] got1;
  Printf.printf "  (unit measured %d cycles; nominal 21000)\n" (int (I.read c "decoder" "unit_cycles"));
  (* the encoder's wire: highs of 21000 and 63000 cycles only, sync low 651000 *)
  let ea = List.filter (fun (t, _) -> t >= t_a) (edges bn "a") in
  let rec hl = function (t1, true) :: ((t2, false) :: _ as r) -> (t2 - t1) :: hl r | _ :: r -> hl r | [] -> [] in
  let rec ll = function (t1, false) :: ((t2, true) :: _ as r) -> (t2 - t1) :: ll r | _ :: r -> ll r | [] -> [] in
  Printf.printf "  (highs %s; lows %s)\n" (show_ints (List.sort_uniq compare (hl ea))) (show_ints (List.sort_uniq compare (ll ea)));
  (* EV1527 at u ~ 520 us, skewed ratio: 20-bit id 0xA5C3E, data 0x7, 3 repeats *)
  let r2 = 0xA5C3E7 in
  src := "b";
  I.write c "encoder_rf_b" "rf_b_ev1527" (bits 1 1);
  noise_until := bn.now + 1_200_000;
  nz_next := bn.now;
  run 1_300_000;
  ignore (I.push c "encoder_rf_b" "rf_b_words" (bits 32 ((3 lsl 24) lor r2)));
  I.start c "encoder_rf_b" "send_code";
  run 17_000_000;
  let got2 = drain c "decoder" "codes" in
  let pv = if List.length got2 = 1 then (List.hd got2 lsr 25) land 1 else -1 in
  check_eq "EV1527 A5C3E:7 (skewed 600/1400 us): one confirmed code" show_hexes [ (pv lsl 25) lor (r2 lsl 1) lor 1 ] got2;
  Printf.printf "  (unit measured %d cycles; sync 16600 us / 32 = 31125)\n" (int (I.read c "decoder" "unit_cycles"));
  exit (if !failures = 0 then 0 else 1)
