(* PT2262 / EV1527: encoders (chip 0) -> OOK channel model (with idle
   noise) -> the symbol decoder (chip 1) and v1's software decoder (chip 2).
   The v1 scenarios (heldout-2-src/pt2262_test.ml), and EV1527 at the
   nominal unit; the skewed remote is beyond the symbol decoder's ~tol.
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

let pe () =
  program ~engines:Proto.Chip.[ times 3 full ] "pt2262_enc" Proto.(Pt2262.[ place E1.proc [ E1.rf_out => uo 0 ]; place E2.proc [ E2.rf_out => uo 1 ]; place E3.proc [ E3.rf_out => uo 2 ] ])
let ps () = program "pt2262_sym" Proto.(Pt2262.[ place sym_decoder [ rf_sym => ui 0 ] ])
let pa () = program ~engines:Proto.Chip.[ full ] "pt2262_soft" Proto.(Pt2262.[ place decoder [ rf_in => ui 0 ] ])

let pt2262 () =
  print_endline "pt2262: encoders -> noisy OOK channel -> decoders";
  let bn = bench [ pe (); ps (); pa () ] [ ("a", [ (0, uo 0) ]); ("b", [ (0, uo 1) ]); ("rx", [ (1, ui 0); (2, ui 0) ]) ] in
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
  let c = chip bn 0 and cs = chip bn 1 and ca = chip bn 2 in
  let st = fast_stepper bn in
  let run n = for _ = 1 to n do st () done in
  (* a stop takes effect at the engine's next step: wait for it (jitter delays it) *)
  let settle c p = let k = ref 0 in while I.status c p = I.Busy && !k < 100_000 do st (); incr k done in
  let sym_mode m = I.stop cs "sym_decoder"; run 2; settle cs "sym_decoder"; I.write cs "sym_decoder" "pt_mode" (bits 1 m); I.start cs "sym_decoder" "sym_decode" in
  (* PT2262 at u = 350 us: "01F0F110FF01", 4 repeats (5 words) *)
  let code1 = "01F0F110FF01" in
  let r1 = pt_raw code1 in
  I.write c "encoder_rf_a" "rf_a_ev1527" (bits 1 0);
  I.write cs "sym_decoder" "pt_mode" (bits 1 1);
  I.start cs "sym_decoder" "sym_decode";
  I.start ca "decoder" "decode";
  noise_until := 1_200_000;
  run 1_300_000;
  ignore (I.push c "encoder_rf_a" "rf_a_words" (bits 32 ((4 lsl 24) lor r1)));
  I.start c "encoder_rf_a" "send_code";
  let t_a = bn.now in
  run 14_500_000;
  let want = [ (1 lsl 25) lor (r1 lsl 1) lor 1 ] in
  check_eq ("PT2262 " ^ code1 ^ ": symbol decoder, one confirmed code") show_hexes want (drain cs "sym_decoder" "sym_codes");
  check_eq ("PT2262 " ^ code1 ^ ": software decoder, one confirmed code, pt_valid") show_hexes want (drain ca "decoder" "codes");
  Printf.printf "  (unit measured %d cycles; nominal 21000)\n" (int (I.read ca "decoder" "unit_cycles"));
  (* the encoder's wire: highs of 21000 and 63000 cycles only, sync low 651000 *)
  let ea = List.filter (fun (t, _) -> t >= t_a) (edges bn "a") in
  let rec hl = function (t1, true) :: ((t2, false) :: _ as r) -> (t2 - t1) :: hl r | _ :: r -> hl r | [] -> [] in
  let rec ll = function (t1, false) :: ((t2, true) :: _ as r) -> (t2 - t1) :: ll r | _ :: r -> ll r | [] -> [] in
  let highs = List.sort_uniq compare (hl ea) and lows = List.sort_uniq compare (ll ea) in
  Printf.printf "  (highs %s; lows %s)\n" (show_ints highs) (show_ints lows);
  check_eq "encoder highs exact" show_ints [ 21000; 63000 ] highs;
  check_eq "encoder lows exact (the sync low too)" show_ints [ 21000; 63000; 651000 ] lows;
  (* EV1527 at u = 350 us: id 0x5A3C1, data 0x9, 3 repeats *)
  let r3 = 0x5A3C19 in
  let pv3 = (fun r -> let f = ref true in for k = 0 to 11 do if (r lsr (23 - (2 * k))) land 1 = 1 && (r lsr (22 - (2 * k))) land 1 = 0 then f := false done; if !f then 1 else 0) r3 in
  sym_mode 0;
  I.stop c "encoder_rf_a";
  run 2;
  settle c "encoder_rf_a";
  I.write c "encoder_rf_a" "rf_a_ev1527" (bits 1 1);
  noise_until := bn.now + 1_200_000;
  nz_next := bn.now;
  run 1_300_000;
  ignore (I.push c "encoder_rf_a" "rf_a_words" (bits 32 ((3 lsl 24) lor r3)));
  I.start c "encoder_rf_a" "send_code";
  run 9_000_000;
  let want = [ (pv3 lsl 25) lor (r3 lsl 1) lor 1 ] in
  check_eq "EV1527 5A3C1:9 (u = 350 us): symbol decoder, one confirmed code" show_hexes want (drain cs "sym_decoder" "sym_codes");
  check_eq "EV1527 5A3C1:9 (u = 350 us): software decoder, one confirmed code" show_hexes want (drain ca "decoder" "codes");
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
  let got2 = drain ca "decoder" "codes" in
  let pv = if List.length got2 = 1 then (List.hd got2 lsr 25) land 1 else -1 in
  check_eq "EV1527 A5C3E:7 (skewed 600/1400 us): software decoder, one confirmed code" show_hexes [ (pv lsl 25) lor (r2 lsl 1) lor 1 ] got2;
  Printf.printf "  (unit measured %d cycles; sync 16600 us / 32 = 31125)\n" (int (I.read ca "decoder" "unit_cycles"));
  check_eq "EV1527 skewed: beyond the symbol decoder's ~tol (G-TOL-ABS): nothing" show_hexes [] (drain cs "sym_decoder" "sym_codes")

(* A short one for the software decoder (e2e: its chip compiles): the
   fast encoder (u = 100 us), PT2262, 3 words, no noise. *)
let fast () =
  print_endline "pt2262_fast: u = 100 us, PT2262 \"F01F0F110F10\" x3 -> software decoder";
  let bn = bench [ pe (); pa () ] [ ("c", [ (0, uo 2); (1, ui 0) ]) ] in
  let c = chip bn 0 and ca = chip bn 1 in
  let r = pt_raw "F01F0F110F10" in
  I.write c "encoder_rf_c" "rf_c_ev1527" (bits 1 0);
  I.start ca "decoder" "decode";
  run bn 1000;
  ignore (I.push c "encoder_rf_c" "rf_c_words" (bits 32 ((2 lsl 24) lor r)));
  I.start c "encoder_rf_c" "send_code";
  run bn 2_400_000;
  check_eq "one confirmed code, pt_valid" show_hexes [ (1 lsl 25) lor (r lsl 1) lor 1 ] (drain ca "decoder" "codes");
  check_eq "unit measured (6000 nominal)" show_int 6000 (int (I.read ca "decoder" "unit_cycles"))

let tests = [ ("pt2262", pt2262); ("pt2262_fast", fast) ]
