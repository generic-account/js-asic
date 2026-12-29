(* x10_wa: x10_test.ml with X10_wa for X10 (a copy; keep in step).
   X10 transmitter: the bench drives the zero-crossing input as a square
   wave (an edge per crossing, as the TW523's output), finds the 120 kHz
   bursts on tx and maps each to its crossing:
   - each burst: 120 periods of 500 cycles (250 high, 250 low), 1 ms;
   - its start within 200 us of the crossing (the chip's latency);
   - the half cycles with a burst spell 1110 + each bit and its complement,
     twice, then 6 half cycles without;
   - 3 phase: also at +166 667 and +333 333 cycles (2.778 / 5.556 ms) after
     the first, exactly.
   At 60 Hz a half cycle is 500 000 cycles; on the RTL (E2E_OUT) the bench
   runs the zero crossings 8x faster (62 500 cycles: a 1 ms burst still
   fits) for 10 half cycles of one code. *)
open Protodsl
open Dut
open Harness
module I = Interp

let short = Sys.getenv_opt "E2E_OUT" <> None

(* the bursts on tx: (start = first rise - 250, rises, high times, periods, end) *)
let bursts bn =
  let e = edges bn "tx" in
  let rec go acc cur = function
    | [] -> List.rev (match cur with [] -> acc | c -> List.rev c :: acc)
    | (t, v) :: r -> (
        match cur with
        | (t', _) :: _ when t - t' > 1000 -> go (List.rev cur :: acc) [ (t, v) ] r
        | _ -> go acc ((t, v) :: cur) r)
  in
  go [] [] e

let code_bits house key =
  let h = [| 0b0110; 0b1110; 0b0010; 0b1010; 0b0001; 0b1001; 0b0101; 0b1101; 0b0111; 0b1111; 0b0011; 0b1011; 0b0000; 0b1000; 0b0100; 0b1100 |] in
  let v = (h.(house) lsl 5) lor key in
  List.init 9 (fun i -> (v lsr (8 - i)) land 1 = 1)

let frame house key = "1110" ^ String.concat "" (List.map (fun b -> if b then "10" else "01") (code_bits house key))

let case name ~half ~three cmds =
  Printf.printf "x10: %s (half cycle %d cycles%s)\n" name half (if three then ", 3 phase" else "");
  let bn = bench [ Proto.ir X10_wa.x10_board ] [ ("zc", [ (0, Proto.ui 0) ]); ("tx", [ (0, Proto.uo 0) ]) ] in
  let t0 = 1000 in
  (* crossing n at t0 + n * half; level before t0 low *)
  drive bn "zc" (fun now -> Some { I.value = now >= t0 && ((now - t0) / half) mod 2 = 0; enable = true });
  let c = chip bn 0 in
  I.write c "x10_tx" "three_phase" (bits 1 (if three then 1 else 0));
  List.iter (fun (h, k) -> ignore (I.push c "x10_tx" "cmds" (bits 9 ((h lsl 5) lor k)))) cmds;
  I.start c "x10_tx" "xmit";
  let halves = if short then 10 else List.length cmds * 50 in
  run bn (t0 + (halves * half) + 2000);
  let bs = bursts bn in
  let per_half = if three then 3 else 1 in
  let firsts = List.filteri (fun i _ -> i mod per_half = 0) bs in
  let start b = fst (List.hd b) - 250 in
  let idx b = (start b - t0) / half in
  let lat = List.sort_uniq compare (List.map (fun b -> start b - (t0 + (idx b * half))) firsts) in
  Printf.printf "  (%d bursts; start after the crossing: %s cycles)\n" (List.length bs) (show_ints lat);
  check "every burst starts within 200 us (12000 cycles) of its crossing" (List.for_all (fun l -> l >= 0 && l < 12000) lat);
  let shape b =
    let rs = List.filter_map (fun (t, v) -> if v then Some t else None) b and fs = List.filter_map (fun (t, v) -> if v then None else Some t) b in
    (List.length rs, List.sort_uniq compare (List.map2 (fun r f -> f - r) rs fs), List.sort_uniq compare (match rs with [] -> [] | x :: r -> snd (List.fold_left (fun (p, a) y -> (y, (y - p) :: a)) (x, []) r)))
  in
  check "every burst: 120 periods of 120 kHz (500 cycles: 250 high), 1 ms" (List.for_all (fun b -> shape b = (120, [ 250 ], [ 500 ])) bs);
  if three then begin
    let groups = List.init (List.length bs / 3) (fun g -> List.map start (List.filteri (fun i _ -> i / 3 = g) bs)) in
    Printf.printf "  (3 phase offsets: %s)\n" (String.concat " " (List.sort_uniq compare (List.map (function [ a; b; c ] -> Printf.sprintf "+%d/+%d" (b - a) (c - a) | _ -> "?") groups)));
    check "3 phase: bursts at +166 667 and +333 333 cycles (2.778 / 5.556 ms)"
      (groups <> [] && List.for_all (function [ a; b; c ] -> b - a = 166_667 && c - a = 333_333 | _ -> false) groups)
  end;
  let n = halves in
  let got = String.init n (fun i -> if List.exists (fun b -> idx b = i) firsts then '1' else '0') in
  let want =
    let s = String.concat "" (List.map (fun (h, k) -> let f = frame h k in f ^ f ^ "000000") cmds) in
    String.sub (s ^ String.make n '0') 0 n
  in
  check_eq "half cycles with a burst (1110, bits + complements, twice, 6 silent)" (fun s -> s) want got

let run () =
  if short then case "A1 (house A, unit 1 = 01100)" ~half:62_500 ~three:false [ (0, 0b01100) ]
  else begin
    (* A1 then A On (00101), as a controller sends them *)
    case "A1, A On" ~half:500_000 ~three:false [ (0, 0b01100); (0, 0b00101) ];
    case "P16, 3 phase (P 1100, unit 16 = 1100 0)" ~half:500_000 ~three:true [ (15, 0b11000) ]
  end
