(* PSI5 sync mode: the chip's ECU sends sync pulses; the chip's two
   sensors (slots at 50 us and 200 us) answer; the bus model adds their
   currents (OR of the two wires) into the ECU's input. Each sensor wire is
   decoded here from its edges by the spec's rule (0 = rising, 1 = falling
   at mid-bit), and the CRC worked out here from its definition. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let ui = Proto.ui and uo = Proto.uo and uio = Proto.uio

let level b name = match b.last.(net b name) with Some v -> v | None -> false
let rises l = List.filter_map (fun (c, v) -> if v then Some c else None) l
let diffs = function [] -> [] | x :: r -> List.rev (snd (List.fold_left (fun (p, acc) y -> (y, (y - p) :: acc)) (x, []) r))
let uniq l = List.sort_uniq compare l

(* PSI5 v2.1 CRC: g(x) = x^3 + x + 1, start 111, over the data bits in
   transmission order (LSB first); the 3 bits sent MSB first. *)
let crc3 d =
  let r = ref 7 in
  for i = 0 to 9 do
    let b = (d lsr i) land 1 in
    let f = b lxor ((!r lsr 2) land 1) in
    r := ((!r lsl 1) land 7) lxor (if f = 1 then 0b011 else 0)
  done;
  !r

(* the frame's 15 bits as sent: 0 0, d0..d9, c2 c1 c0 *)
let frame_bits d = [ 0; 0 ] @ List.init 10 (fun i -> (d lsr i) land 1) @ List.init 3 (fun i -> (crc3 d lsr (2 - i)) land 1)

(* decode a wire from [from]: the first rise is S1's middle (a 0 after the
   idle low); then a bit's middle every 480; at each middle a rise is a 0,
   a fall a 1 (an edge within 20 cycles of the middle). *)
let decode edges from =
  match List.find_opt (fun (t, v) -> t >= from && v) edges with
  | None -> None
  | Some (m0, _) ->
      let bit k =
        let m = m0 + (480 * k) in
        match List.find_opt (fun (t, _) -> abs (t - m) <= 20) edges with Some (_, true) -> 0 | Some (_, false) -> 1 | None -> -1
      in
      Some (m0, List.init 15 bit)

let run () =
  print_endline "psi5: ECU sync -> 2 sensors in slots (50 us, 200 us) -> bus -> ECU";
  let bn =
    bench [ Proto.ir Psi5_copy.psi5_board ]
      [ ("sync", [ (0, uo 4); (0, ui 2) ]); ("s1", [ (0, uo 0) ]); ("s2", [ (0, uo 2) ]); ("bus", [ (0, ui 1) ]) ]
  in
  (* corruption (set below): sensor 1's wire inverted for one bit time in
     the 4th sync period, [off] after its sync rise *)
  let off = ref max_int and nsync = ref 0 and last_sync = ref 0 and prev = ref false in
  drive bn "bus" (fun now ->
      let sy = level bn "sync" in
      if sy && not !prev then (incr nsync; last_sync := now);
      prev := sy;
      let d = now - !last_sync in
      let flip = !nsync = 4 && d >= !off && d < !off + 480 in
      Some { I.value = (level bn "s1" <> flip) || level bn "s2"; enable = true });
  let c = chip bn 0 in
  let s1 = "psi5_sensor#1" and s2 = "psi5_sensor#2" in
  I.write c s1 "slot" (bits 16 3000) (* 50 us *);
  I.write c s2 "slot" (bits 16 12000) (* 200 us *);
  List.iter (fun v -> ignore (I.push c s1 "sample" (bits 10 v))) [ 0x155; 0x2AA ];
  List.iter (fun v -> ignore (I.push c s2 "sample" (bits 10 v))) [ 0x001; 0x3FF ];
  I.start c s1 "answer";
  I.start c s2 "answer";
  run bn 200 (* the sensors work out their first frame, then wait *);
  I.start c "psi5_ecu" "ecu";
  run bn 95_000 (* 3 sync periods and a bit *);
  let got = drain c "psi5_ecu" "frames" in
  let ok v = 0xC00 lor v in
  check_eq "ECU frames (crc ok, start ok, data)" show_hexes
    [ ok 0x155; ok 0x001; ok 0x2AA; ok 0x3FF; ok 0x2AA; ok 0x3FF ] got;
  let syncs = rises (edges bn "sync") in
  Printf.printf "  (sync rises %s; periods %s)\n" (show_ints syncs) (show_ints (uniq (diffs syncs)));
  check "sync period 500 us (30000 cycles) .. +10" (List.for_all (fun d -> d >= 30_000 && d <= 30_010) (diffs syncs));
  let sync_w = List.map2 (fun r (f, _) -> f - r) syncs (List.filter (fun (_, v) -> not v) (edges bn "sync") |> List.filteri (fun i _ -> i < List.length syncs)) in
  check_eq "sync pulse 25 us (1500)" show_ints [ 1500 ] (uniq sync_w);
  let wires = [ ("s1", 3000, [ 0x155; 0x2AA; 0x2AA ]); ("s2", 12000, [ 0x001; 0x3FF; 0x3FF ]) ] in
  List.iter
    (fun (w, slot, vals) ->
      List.iteri
        (fun i v ->
          match decode (edges bn w) (List.nth syncs i) with
          | None -> check (Printf.sprintf "%s frame %d on the wire" w i) false
          | Some (m0, bs) ->
              let start = m0 - 240 - List.nth syncs i in
              check_eq (Printf.sprintf "%s frame %d: 00, data LSB first, CRC3 (as decoded by the spec's edge rule)" w i) show_ints (frame_bits v) bs;
              Printf.printf "  (%s frame %d starts %d cycles after the trigger: slot %d %+d)\n" w i start slot (start - slot);
              check (Printf.sprintf "%s frame %d slot start within 1 us of t_slot (from the sync rise)" w i) (start - slot >= 0 && start - slot <= 60))
        vals;
      (* every edge on the half-bit grid of its frame *)
      let e = List.map fst (edges bn w) in
      let m0 = match decode (edges bn w) (List.hd syncs) with Some (m, _) -> m | None -> 0 in
      let fr = List.filter (fun t -> t >= m0 - 240 && t < m0 + (15 * 480)) e in
      check (w ^ ": first frame's edges on the 240-cycle half-bit grid") (List.for_all (fun t -> (t - m0) mod 240 = 0) fr))
    wires;
  (* a corrupted bit: the bus model inverts sensor 1's data bit 5 in the
     4th period (a Manchester bit inverted reads as its complement); the
     ECU flags the CRC, sensor 2's frame is still good *)
  (match decode (edges bn "s1") (List.hd syncs) with
  | Some (m0, _) -> off := m0 - 240 - List.hd syncs + (7 * 480) (* S1 S2 d0..d4, then d5 *)
  | None -> ());
  run bn 16_800 (* ends 2.5 k cycles after the 4th period's last frame, 8 k before the 5th sync: the RTL runs on a little past the bench (e2e) *);
  check_eq "4th period: sensor 1's frame with d5 flipped: CRC error (0x8xx: crc_ok 0), sensor 2 good" show_hexes
    [ 0x400 lor (0x2AA lxor 0x20); ok 0x3FF ] (drain c "psi5_ecu" "frames")
