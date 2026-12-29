(* CPPM: a behavioural transmitter (positive 400 us separator pulses, a
   value = leading edge to leading edge) sends frames A A B B .. (15.5 ms
   each: 8 channels and a sync gap > 3 ms) into the decoder; the servo
   generator plays the decoded values on 8 wires at 50 Hz. Checked: the
   pushed values (exact, in cycles), each servo pulse's width against the
   value decoded before the pulse started, one pulse per servo per frame
   in order, and the 20 ms period. *)
open Protodsl
open Dut
open Harness
module I = Interp

let ui = Proto.ui and uo = Proto.uo
let us x = x * 60
let a = [ 1000; 1500; 2000; 1100; 1200; 1300; 1400; 1900 ]
let b = [ 1900; 1000; 1250; 1750; 2000; 1001; 1600; 1450 ]
let frame_len = us 15_500
let sep = us 400
let start = 1000
let nframes = 4

(* the pulse leading edges: frame k from [start + k * frame_len] *)
let frames = List.init nframes (fun k -> if k < 2 then a else b)
let leads =
  List.concat
    (List.mapi
       (fun k chs ->
         let t0 = start + (k * frame_len) in
         let _, l = List.fold_left (fun (t, acc) c -> (t + us c, (t + us c) :: acc)) (t0, [ t0 ]) chs in
         List.rev l)
       frames)

let ppm_level t = List.exists (fun r -> t >= r && t < r + sep) leads

(* when each channel's value is known: (channel, cycle of the pulse ending it, value) *)
let decoded =
  List.concat
    (List.mapi
       (fun k chs ->
         let t0 = start + (k * frame_len) in
         let _, l = List.fold_left (fun (t, acc) (i, c) -> (t + us c, (i, t + us c, us c) :: acc)) (t0, []) (List.mapi (fun i c -> (i, c)) chs) in
         List.rev l)
       frames)

let rises l = List.filter_map (fun (c, v) -> if v then Some c else None) l
let falls l = List.filter_map (fun (c, v) -> if v then None else Some c) l
let uniq l = List.sort_uniq compare l
let diffs = function [] -> [] | x :: r -> List.rev (snd (List.fold_left (fun (p, acc) y -> (y, (y - p) :: acc)) (x, []) r))

(* the 8-servo board where it is built (neutral target), else (barrel
   target, or CPPM_SERVOS=6: the e2e) the 6-servo one *)
let nservo, board =
  match (Cppm.cppm_board, Sys.getenv_opt "CPPM_SERVOS") with
  | Some b, (None | Some "8") -> (8, b)
  | _ -> (6, Cppm.cppm_board6)

let run () =
  Printf.printf "cppm: transmitter -> decoder -> %d servo outputs\n" nservo;
  let servo_nets = List.init nservo (fun i -> (Printf.sprintf "s%d" i, [ (0, uo i) ])) in
  let bn = bench [ Proto.ir board ] ((("ppm", [ (0, ui 0) ]) :: servo_nets)) in
  drive bn "ppm" (fun t -> Some { I.value = ppm_level t; enable = true });
  let c = chip bn 0 in
  I.start c "cppm_decoder" "decode";
  I.start c (if nservo = 8 then "servo_gen" else "servo_gen6") (if nservo = 8 then "pwm" else "pwm6");
  let horizon = start + (nframes * frame_len) + us 1000 in
  (* the to_host FIFO holds 8 words of 20 bits: drain it every 5 ms *)
  let words = ref [] in
  while bn.now < horizon do
    run bn (us 5000);
    words := !words @ drain c "cppm_decoder" "frames"
  done;
  let got = List.map (fun w -> (w lsr 17, w land 0x1FFFF)) !words in
  (* the first frame's first pulse ends no channel (no sync before it) *)
  let want = List.concat_map (fun chs -> List.mapi (fun i c -> (i, us c)) chs) (List.tl frames) in
  let show l = "[" ^ String.concat "; " (List.map (fun (i, v) -> Printf.sprintf "%d:%d" i v) l) ^ "]" in
  check_eq "decoded channels (index, cycles = us * 60), 4 frames" show want got;
  (* servo pulses *)
  let pulses = List.init nservo (fun i -> let e = edges bn (Printf.sprintf "s%d" i) in List.combine (List.filteri (fun j _ -> j < List.length (falls e)) (rises e)) (falls e)) in
  let value_at i t =
    (* the last value of channel i decoded more than 20 cycles before t; None if within 20 *)
    let ds = List.filter (fun (j, _, _) -> j = i) decoded in
    if List.exists (fun (_, d, _) -> abs (d - t) <= 20) ds then None
    else List.fold_left (fun v (_, d, x) -> if d < t then Some x else v) (Some 0) ds
  in
  let bad = ref [] and n = ref 0 in
  List.iteri
    (fun i ps ->
      List.iter
        (fun (r, f) ->
          match value_at i r with
          | None | Some 0 -> () (* no signal yet: 900 us *)
          | Some v ->
              incr n;
              let want = max v (us 900) in
              if f - r <> want then bad := Printf.sprintf "s%d at %d: %d want %d" i r (f - r) want :: !bad)
        ps)
    pulses;
  Printf.printf "  (%d servo pulses checked; first: %s)\n" !n (String.concat " " (List.filteri (fun i _ -> i < 9) (List.rev !bad)));
  check "every servo pulse = the channel's decoded time (from the first decoded frame on)" (!bad = [] && !n >= 15);
  (* in order: servo i+1 rises as servo i falls *)
  let order_ok =
    List.for_all
      (fun i ->
        let fi = List.map snd (List.nth pulses i) and ri = List.map fst (List.nth pulses (i + 1)) in
        let k = min (List.length fi) (List.length ri) in
        let take l = List.filteri (fun j _ -> j < k) l in
        k >= 3 && List.for_all2 (fun f r -> r - f >= 0 && r - f <= 2) (take fi) (take ri))
      (List.init (nservo - 1) Fun.id)
  in
  if not order_ok then List.iteri (fun i ps -> Printf.printf "  s%d: %s\n" i (String.concat " " (List.map (fun (r, f) -> Printf.sprintf "%d-%d" r f) ps))) pulses;
  check "servo i+1 rises within 2 cycles of servo i's fall (one after another)" order_ok;
  let per = uniq (diffs (List.map fst (List.nth pulses 0))) in
  Printf.printf "  (s0 periods %s; 20 ms = 1200000)\n" (show_ints per);
  check "50 Hz: period 1 200 000 .. +5 cycles" (per <> [] && List.for_all (fun d -> d >= 1_200_000 && d <= 1_200_005) per)
