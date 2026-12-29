(* SIRC: the transmitter's LED pin decoded by the spec's rules (carrier
   period and duty, burst and space lengths, frame period), and the
   receiver fed by a model of the IR receiver module (low while the LED's
   carrier lasts). 12-bit x3 (a held key), 15-bit, 20-bit; the cells form
   checked to make the same waveform. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and ui = Proto.ui
let tu = Sirc.t_unit

(* the receiver module: low from a rise of the LED until 1600 cycles
   after the last (a carrier period is 1500) *)
let tsop bn =
  let led = net bn "led" and last_rise = ref min_int and prev = ref false in
  fun t ->
    let hi = bn.last.(led) = Some true in
    if hi && not !prev then last_rise := t;
    prev := hi;
    Some { I.value = not (!last_rise <> min_int && t - !last_rise < 1600); enable = true }

(* bursts on the LED: (first rise, last fall); and the carrier's own
   checks (every rise-to-rise inside a burst 1500, every high 500) *)
let bursts bn =
  let e = edges bn "led" in
  let rec go acc cur prev_rise = function
    | (r, true) :: (f, false) :: rest ->
        let ok_hi = f - r = 500 in
        let cur, acc =
          match cur with
          | Some (s, _, ok) when r - prev_rise = 1500 -> (Some (s, f, ok && ok_hi), acc)
          | Some b -> (Some (r, f, ok_hi), b :: acc)
          | None -> (Some (r, f, ok_hi), acc)
        in
        go acc cur r rest
    | [] -> List.rev (Option.to_list cur @ acc)
    | _ -> failwith "led: unpaired edge"
  in
  go [] None min_int e

(* frames from bursts: (start, bits as an int, n, all carrier ok, timing ok) *)
let frames_of bs =
  let len (s, e, _) = e - s + 1000 in (* k T of cells: k*24 periods, the last one's 1000 low cycles included *)
  let rec go acc = function
    | ((s, _, _) as h) :: rest when len h = 4 * tu ->
        let rec bits v n ok prev_end = function
          | ((bs, _, _) as b) :: more when len b <> 4 * tu ->
              let gap = bs - prev_end in (* last fall to next rise: 1000 + T *)
              let one = len b = 2 * tu in
              let ok = ok && gap = 1000 + tu && (len b = tu || one) in
              let (_, be, _) = b in
              bits (if one then v lor (1 lsl n) else v) (n + 1) ok be more
          | more -> (v, n, ok, more)
        in
        let (_, he, _) = h in
        let v, n, ok, more = bits 0 0 true he rest in
        let carrier = List.for_all (fun (_, _, c) -> c) (h :: List.filteri (fun i _ -> i < n) rest) in
        go ((s, v, n, carrier, ok) :: acc) more
    | _ :: rest -> go acc rest
    | [] -> List.rev acc
  in
  go [] bs

let show_frames l = String.concat " " (List.map (fun (s, v, n, c, ok) -> Printf.sprintf "@%d:%d bits %x%s%s" s n v (if c then "" else " BADCARRIER") (if ok then "" else " BADTIMING")) l)

let send bn c ~code ~kind ~frames =
  I.write c "sirc_tx" "code" (bits 20 code);
  I.write c "sirc_tx" "kind" (bits 2 kind);
  I.write c "sirc_tx" "frames" (bits 4 frames);
  I.start c "sirc_tx" "transmit";
  run_until ~limit:20_000_000 bn (fun () -> I.status c "sirc_tx" = I.Done);
  run bn 200_000 (* the receiver's end-of-frame timeout *)

let mk prog =
  let bn = bench [ Proto.ir prog ] [ ("led", [ (0, uo 0) ]); ("ir", [ (0, ui 0) ]) ] in
  drive bn "ir" (tsop bn);
  bn

let run () =
  print_endline "sirc: 12-bit x3 (held key), 15-bit, 20-bit; TX looped through the receiver module model";
  let bn = mk Sirc.board in
  let c = chip bn 0 in
  I.start c "sirc_rx" "receive_codes";
  run bn 1000;
  let c12 = (0x01 lsl 7) lor 0x15 (* TV, power *) in
  let c15 = (0xA4 lsl 7) lor 0x2A in
  let c20 = (0xB7 lsl 12) lor (0x1A lsl 7) lor 0x3D in
  send bn c ~code:c12 ~kind:0 ~frames:3;
  send bn c ~code:c15 ~kind:1 ~frames:1;
  send bn c ~code:c20 ~kind:2 ~frames:1;
  let fr = frames_of (bursts bn) in
  print_endline ("  frames: " ^ show_frames fr);
  check_eq "frames on the LED (n bits, value)" (fun l -> String.concat " " (List.map (fun (n, v) -> Printf.sprintf "%d:%x" n v) l))
    [ (12, c12); (12, c12); (12, c12); (15, c15); (20, c20) ]
    (List.map (fun (_, v, n, _, _) -> (n, v)) fr);
  check "carrier: 1500-cycle period (40 kHz), 500 high (1/3), in every burst" (List.for_all (fun (_, _, _, c, _) -> c) fr);
  check "bursts T / 2T / 4T and spaces T exact" (List.for_all (fun (_, _, _, _, ok) -> ok) fr);
  (match fr with
   | (s0, _, _, _, _) :: (s1, _, _, _, _) :: (s2, _, _, _, _) :: _ ->
       check_eq "held key: frame starts 45 ms apart (cycles)" show_ints [ 2_700_000; 2_700_000 ] [ s1 - s0; s2 - s1 ]
   | _ -> check "three frames" false);
  check_eq "receiver: codes (kind @ 00 @ code)" show_hexes
    [ c12; c12; c12; (1 lsl 22) lor c15; (2 lsl 22) lor c20 ]
    (drain c "sirc_rx" "codes");
  check_eq "receiver: no frames of another length" show_ints [] (drain c "sirc_rx" "bad");
  if Sirc.neutral then begin
  print_endline "sirc: the cells form (Coding.cells carrier) makes the same LED waveform";
  let bn2 = mk (Lazy.force Sirc.board_cells) in
  let c2 = chip bn2 0 in
  I.start c2 "sirc_rx" "receive_codes";
  run bn2 1000;
  I.write c2 "sirc_tx_cells" "code" (bits 20 c20);
  I.write c2 "sirc_tx_cells" "kind" (bits 2 2);
  I.write c2 "sirc_tx_cells" "frames" (bits 4 1);
  I.start c2 "sirc_tx_cells" "transmit_c";
  run_until ~limit:5_000_000 bn2 (fun () -> I.status c2 "sirc_tx_cells" = I.Done);
  run bn2 200_000;
  let fr2 = frames_of (bursts bn2) in
  check_eq "cells form: frame" (fun l -> String.concat " " (List.map (fun (n, v) -> Printf.sprintf "%d:%x" n v) l)) [ (20, c20) ]
    (List.map (fun (_, v, n, _, _) -> (n, v)) fr2);
  check "cells form: carrier and timing" (List.for_all (fun (_, _, _, c, ok) -> c && ok) fr2);
  check_eq "cells form: receiver" show_hexes [ (2 lsl 22) lor c20 ] (drain c2 "sirc_rx" "codes")
  end
