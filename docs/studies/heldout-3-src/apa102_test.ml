(* APA102 / SK9822: the driver into a behavioural strip: DI read at each
   CI rise; the bits are parsed as the LEDs do (start frame, LED frames
   taken in turn), and the clock edges after the last LED frame counted
   against the n/2 rule. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo

let sampled bn =
  let ci = edges bn "ci" and di = edges bn "di" in
  let level_at t = List.fold_left (fun v (c, l) -> if c <= t then l else v) false di in
  List.filter_map (fun (c, l) -> if l then Some (if level_at (c - 1) then 1 else 0) else None) ci

let rec take n l = if n = 0 then [] else match l with x :: t -> x :: take (n - 1) t | [] -> []
let rec drop n l = if n = 0 then l else match l with _ :: t -> drop (n - 1) t | [] -> []
let word l = List.fold_left (fun a b -> (a lsl 1) lor b) 0 l

let case ~n ~sk ~ones =
  Printf.printf "apa102: %d LEDs, %s, end frame of %ds\n" n (if sk then "SK9822" else "APA102") (if ones then 1 else 0);
  let bn = bench [ Proto.ir Apa102.apa102_board ] [ ("ci", [ (0, uo 0) ]); ("di", [ (0, uo 1) ]) ] in
  let c = chip bn 0 in
  I.write c "apa102_driver" "n_leds" (bits 16 n);
  I.write c "apa102_driver" "sk9822" (bits 1 (if sk then 1 else 0));
  I.write c "apa102_driver" "end_ones" (bits 1 (if ones then 1 else 0));
  let leds = List.init n (fun i -> ((i * 7) land 31, (i * 40) land 255, (i * 3 + 1) land 255, 255 - i)) in
  let pushed = ref leds in
  I.start c "apa102_driver" "refresh";
  run_until ~limit:2_000_000 bn (fun () ->
      while !pushed <> [] && I.level c "apa102_driver" "leds" < 32 do
        let br, b, g, r = List.hd !pushed in
        ignore (I.push c "apa102_driver" "leds" (bits 29 ((br lsl 24) lor (b lsl 16) lor (g lsl 8) lor r)));
        pushed := List.tl !pushed
      done;
      I.status c "apa102_driver" <> I.Busy);
  check_eq "status" show_status I.Done (I.status c "apa102_driver");
  let s = sampled bn in
  check_eq "start frame (32 zeros)" show_int 0 (word (take 32 s));
  let frames = List.init n (fun i -> word (take 32 (drop (32 + (32 * i)) s))) in
  let want = List.map (fun (br, b, g, r) -> (0b111 lsl 29) lor (br lsl 24) lor (b lsl 16) lor (g lsl 8) lor r) leds in
  check_eq "LED frames 111 | brightness | B | G | R" show_hexes want frames;
  let tail = drop (32 + (32 * n)) s in
  let tail_after_reset = if sk then (check_eq "SK9822 reset frame (32 zeros)" show_int 0 (word (take 32 tail)); drop 32 tail) else tail in
  let e = List.length tail_after_reset in
  Printf.printf "  %d clock rises after the LED frames%s (need >= max 32 (n/2) = %d)\n" e (if sk then " and the reset frame" else "") (max 32 ((n + 1) / 2));
  check "end frame long enough" (e >= max 32 ((n + 1) / 2));
  check "end frame level" (List.for_all (fun b -> b = if ones then 1 else 0) tail_after_reset);
  (* clock rate and pauses *)
  let rises = List.filter_map (fun (c, l) -> if l then Some c else None) (edges bn "ci") in
  let gaps = List.map2 (fun a b -> b - a) (List.rev (List.tl (List.rev rises))) (List.tl rises) in
  let mn = List.fold_left min max_int gaps and mx = List.fold_left max 0 gaps in
  Printf.printf "  CI period %d..%d cycles (%.1f MHz at the shortest), %d rises in %d cycles\n" mn mx (60.0 /. float mn) (List.length rises)
    (List.nth rises (List.length rises - 1) - List.hd rises);
  check "CI period at the set rate" (mn = 2 * Apa102.half)

let run () =
  case ~n:4 ~sk:false ~ones:true;
  case ~n:4 ~sk:true ~ones:false;
  case ~n:100 ~sk:true ~ones:false
