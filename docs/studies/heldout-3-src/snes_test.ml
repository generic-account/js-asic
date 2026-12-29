(* SNES: (1) console reader -> an ideal 4021 pad model (behavioural, here);
   (2) console reader -> the chip's own pad (both on one chip). Numbers
   from snes.ml's header: latch 720 cycles high, clock 360 low / 360 high,
   first fall 360 after the latch fall, 16 falls, a poll every ~1 000 000. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let ui = Proto.ui and uo = Proto.uo

let level b name = match b.last.(net b name) with Some v -> v | None -> true
let rises l = List.filter_map (fun (c, v) -> if v then Some c else None) l
let falls l = List.filter_map (fun (c, v) -> if v then None else Some c) l
let diffs = function [] -> [] | x :: r -> List.rev (snd (List.fold_left (fun (p, acc) y -> (y, (y - p) :: acc)) (x, []) r))
let uniq l = List.sort_uniq compare l
let level_at edges t = List.fold_left (fun v (c, l) -> if c <= t then l else v) true edges

(* the timing checks on the console's pins, for every poll *)
let check_timing bn =
  let le = edges bn "latch" and ce = edges bn "clk" in
  let lr = rises le and lf = falls le in
  check_eq "latch high 12 us (720 cycles) each poll" (fun l -> show_ints l) [ 720 ] (uniq (List.map2 (fun r f -> f - r) lr (List.filteri (fun i _ -> i < List.length lr) lf)));
  let per = uniq (diffs lr) in
  Printf.printf "  (poll periods %s cycles; 60 Hz = 1000000)\n" (show_ints per);
  check "poll period 1 000 000 .. +10 cycles (16.667 ms)" (per <> [] && List.for_all (fun d -> d >= 1_000_000 && d <= 1_000_010) per);
  List.iteri
    (fun i f ->
      let cf = List.filter (fun t -> t > f && t < f + 12_000) (falls ce) in
      let cr = List.filter (fun t -> t > f && t < f + 12_000) (rises ce) in
      if i = 0 then begin
        check_eq "16 clock falls per poll" show_int 16 (List.length cf);
        check_eq "first clock fall 6 us (360) after the latch fall" show_int 360 (List.hd cf - f);
        check_eq "clock period 12 us (720)" show_ints [ 720 ] (uniq (diffs cf));
        check_eq "clock low 6 us (360)" show_ints [ 360 ] (uniq (List.map2 (fun a b -> b - a) cf cr))
      end
      else check (Printf.sprintf "poll %d: same clock (16 falls, 360 after latch, 720 apart)" i)
        (List.length cf = 16 && List.hd cf - f = 360 && uniq (diffs cf) = [ 720 ]))
    lf

(* (1) the reader against a behavioural pad: while LATCH is high it loads
   [state] and shows bit 0; each CLOCK rise shifts the next bit out (after
   16, DATA is low, as a 4021 chain whose serial input is grounded). *)
let with_model () =
  print_endline "snes (1): console reader -> behavioural 4021 pad";
  let bn = bench [ Proto.ir Snes.snes_board ] [ ("latch", [ (0, uo 0) ]); ("clk", [ (0, uo 1) ]); ("data", [ (0, ui 0) ]) ] in
  let states = [| 0x0019; 0x0A81; 0x0FFF; 0x0000 |] in
  let poll = ref (-1) and k = ref 0 and prev_clk = ref true and prev_latch = ref false in
  drive bn "data" (fun _ ->
      let l = level bn "latch" and c = level bn "clk" in
      if l && not !prev_latch then incr poll;
      if l then k := 0 else if c && not !prev_clk then incr k;
      prev_latch := l;
      prev_clk := c;
      let s = if !poll < 0 then 0 else states.(min !poll 3) in
      let pressed = !k < 16 && (s lsr !k) land 1 = 1 in
      Some { I.value = !k < 16 && not pressed; enable = true });
  let c = chip bn 0 in
  I.start c "snes_host" "poll";
  run bn 3_600_000;
  check_eq "pads read (1 = pressed)" show_hexes [ 0x0019; 0x0A81; 0x0FFF; 0x0000 ] (drain c "snes_host" "pads");
  check_timing bn

(* (2) the reader against the chip's pad *)
let chip_to_chip () =
  print_endline "snes (2): console reader -> the chip's pad";
  let bn =
    bench [ Proto.ir Snes.snes_board ] [ ("latch", [ (0, uo 0); (0, ui 1) ]); ("clk", [ (0, uo 1); (0, ui 2) ]); ("data", [ (0, uo 2); (0, ui 0) ]) ]
  in
  let c = chip bn 0 in
  List.iter (fun v -> ignore (I.push c "snes_pad" "pad_state" (bits 16 v))) [ 0x0019; 0x0A81 ];
  I.start c "snes_pad" "serve";
  run bn 100;
  I.start c "snes_host" "poll";
  run bn 2_100_000;
  ignore (I.push c "snes_pad" "pad_state" (bits 16 0x0F00));
  run bn 1_000_000;
  (* the pad keeps its last state when the host pushed nothing *)
  check_eq "pads read: 0019 0A81 0A81 0F00" show_hexes [ 0x0019; 0x0A81; 0x0A81; 0x0F00 ] (drain c "snes_host" "pads");
  check_timing bn;
  (* DATA settles within 6 us of each rise (the console reads 6 us later) *)
  let de = edges bn "data" and ce = edges bn "clk" in
  let late = List.filter (fun (t, _) -> not (List.exists (fun r -> t >= r && t <= r + 10) (rises ce @ falls (edges bn "latch")))) de in
  Printf.printf "  (data edges %d; first few %s)\n" (List.length de) (show_edges (List.filteri (fun i _ -> i < 6) de));
  check "every DATA change within 10 cycles of a clock rise or the latch fall" (late = []);
  ignore level_at

let run () =
  with_model ();
  chip_to_chip ()
