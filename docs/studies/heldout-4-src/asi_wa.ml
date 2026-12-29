(* AS-Interface slave (data exchange and write parameter).

   Spec: IEC 62026-2 / EN 50295 (AS-i), not at hand (spec caveat). The
   numbers are from secondary sources read for this probe:
   - Lenze E84DGFCA manual, 7 "Data transfer", 7.1 "AS-i messages": a
     master call is 14 bits (84 us; 1 bit time = 6 us, 167 kbit/s), pause
     1 typically 16 us (synchronised slave), the slave response 7 bits
     (42 us), pause 2 about 9..12 us;
   - Renesas/ZMDI A2SI slave IC data sheets (ASI4U, SAP5), receiver rules
     (as quoted in search results): the first pulse after a pause must be
     negative (else Start_bit_error), it is the reference for bit decoding;
     the end pulse must be positive, at n = 13 (78 us) after the start pulse
     for a master request and n = 6 (36 us) for a slave response; the
     information bits, start and end bits excluded and the parity bit
     included, sum to even;
   - from memory (spec caveat): Manchester II bits, the line current's
     edges giving the signed voltage pulses (alternating pulse modulation:
     a rising current edge a positive pulse, a falling one a negative
     pulse; the pulses alternate in sign); master request ST SB A4..A0
     I4..I0 PB EB, slave response ST I3..I0 PB EB; ST = 0, EB = 1; SB = 0
     data exchange (I4 = 0, I3..I0 the outputs), SB = 1 with I4 = 0 write
     parameter (I3..I0 the parameter, the slave echoes it); the slave pause
     (request end to response start) 1..2 bit times; here 2 (12 us).
   Bit coding as the rules above fix it: a bit's middle always has an
   edge, negative for a 0 (ST), positive for a 1 (EB); between two equal
   bits there is one more, positive between two 0s, negative between two
   1s. Pulses fall on a 3 us (half-bit) grid from the start pulse.

   Pins: the two signs of the pulse as two logic signals (a receiver IC's
   comparators; a driver's two inputs; in asi_wa: an / ap, active low),
   a pulse high for less than a half bit from its edge (the bench: 2 us;
   this side sends 3 us, a whole half-bit cell).
   1 cycle = 16.67 ns: 3 us = 180 cycles. *)
(* asi_wa: the barrel workaround of asi.ml (same constants and spec
   references; see there). The barrel lowers lanes only on the chip's one
   lane group, 4 pins on uio 0..3 (the leader on uio 0), so the two pulse
   signs go on uio 0 (negative) and uio 1 (positive) of a 4-lane line,
   uio 2..3 unused lanes, released; rx and tx share the 4 pins, open
   drain, and a pulse is a low (active-low comparator / driver signals:
   [~inverted] is not lowered with lanes, and an idle released line must
   mean no pulse). Cells are 4 bits (unused, unused, positive, negative),
   0 = a pulse. *)
open Protodsl.Proto

let%pin an = open_drain and ap = open_drain and u2 = open_drain and u3 = open_drain

let ln = line ~tx:(lanes [ u3; u2; ap; an ]) ~rx:(lanes [ u3; u2; ap; an ]) (Timing.period ~sample:(cycles 60) (cycles 180))

(* a frame's cells as (neg, pos) pulses, as asi.ml *)
let cells_of (bits : bool list) =
  let rec go = function
    | [] -> []
    | [ b ] -> [ (not b, b) ]
    | b :: (c :: _ as r) -> (not b, b) :: (b && c, (not b) && not c) :: go r
  in
  go bits

(* the response's cells on the wire, 4 bits each, 1 = released: unused
   lanes 1, a pulse 0 *)
let wire (n, p) = 0b1100 lor (if p then 0 else 2) lor if n then 0 else 1
let response_wire info =
  let i = List.init 4 (fun k -> (info lsr (3 - k)) land 1 = 1) in
  let pb = List.fold_left (fun a b -> a <> b) false i in
  List.map wire (cells_of ((false :: i) @ [ pb; true ]))
let pack l = List.fold_left (fun a c -> (a lsl 4) lor c) 0 l

(* 13 cells = 52 bits: a table's elements are at most 32 bits, so two:
   cells 0..5 (24 bits) and 6..12 (28 bits) *)
let%table resp_a = table ~width:24 (List.init 16 (fun i -> pack (List.filteri (fun k _ -> k < 6) (response_wire i))))
let%table resp_b = table ~width:28 (List.init 16 (fun i -> pack (List.filteri (fun k _ -> k >= 6) (response_wire i))))

let%param addr = bits 5
let%from_host inputs = bits 4 (* the sensor bits the slave answers with; the latest is kept *)
let%to_host outputs = bits 5 (* bit 4: 1 = a parameter (write parameter), 0 = outputs (data exchange); bits 3..0 *)
let%var raw = bits 108 and got = bits 54 and exp = bits 54 and eq = bits 1 and par = bits 1 and ok = bits 1 and req_bits = bits 14 and cur = bits 4 and info = bits 4
let%anchor req = anchor

(* cell k's (positive, negative) lanes are raw's bits 105 - 4k, 104 - 4k
   (cell 0 first: raw's top 4 bits), 0 = a pulse; bit i of the request is
   the positive half of cell 2i *)
let gathered = concat_msb (List.init 27 (fun k -> raw.:[105 - (4 * k), 104 - (4 * k)]))
let b i = ~:(raw.:[105 - (8 * i), 105 - (8 * i)])
let rb i = req_bits.:[13 - i, 13 - i]

(* what the 14 bits read imply, as wire levels (positive, negative) *)
let expected =
  let bs = List.init 14 rb in
  let rec go = function
    | [] -> []
    | [ x ] -> [ ~:x; x ]
    | x :: (y :: _ as r) -> [ ~:x; x; x |: y; ~:x |: ~:y ] @ go r
  in
  concat_msb (go bs)

(* The response: its start pulse 2 bit times after the request's end, so
   96 us after the request's start pulse (EB's middle at 78, its end at
   81, the response's ST middle at 81 + 12 + 3). The anchor is where the
   engine sees the start pulse (2 cycles after the pin), the send's first
   change reaches the pin 1 cycle after issue: 5760 - 3. A window from a
   slave pause of 1.5 bit times (93 us) to 2 (96 us): the barrel's anchor
   on a receive the other side starts is its first read's time, up to 2
   op gaps late, so it takes no exact placement (the checker's rule); the
   interpreter places it at the window's start, 93 us. *)
let resp_at = window (cycles ((93 * 60) - 3)) (cycles ((96 * 60) - 3))

let%transaction slave =
  [ forever
      [ (* a start only after a pause: no pulse for 1.5 bit times (inside a
           frame the line is quiet at most 4 us: a 2 us pulse every 6 us at
           least); also the timed step a fresh [~on_edge] receive needs *)
        wait (stable (is an high &: is ap high) ~for_:(us 9));
        receive ~mark:req ~on_edge:(falls an) ln [ field raw ];
        req_bits := concat_msb (List.init 14 b);
        (* ST 0, EB 1, Manchester and alternation (expected), even parity
           over SB..PB *)
        got := gathered;
        exp := expected;
        eq := got ==: exp;
        par := reduce ~f:( ^: ) (List.init 12 (fun i -> rb (i + 1)));
        ok := eq &: ~:(rb 0) &: rb 13 &: ~:par;
        branch (has_data inputs) [ pop inputs ~into:cur ];
        (* the request's bits: SB = b1, A4..A0 = b2..b6, I4..I0 = b7..b11 *)
        branch (ok &: (req_bits.:[11, 7] ==: addr) &: ~:(req_bits.:[6, 6]))
          [ branch (~:(req_bits.:[12, 12]))
              [ (* data exchange: answer the inputs, pass the outputs on *)
                info := cur;
                push outputs (gnd @: req_bits.:[5, 2]);
                hold (cycles 1) (* WORKAROUND: rx and tx are one line: the send would continue the receive's grid, and ~at is for a fresh one *);
                send ~from:req ~at:resp_at ln [ field resp_a.%(info); field resp_b.%(info) ] ]
              ~else_:
                [ (* write parameter: echo it *)
                  info := req_bits.:[5, 2];
                  push outputs (vdd @: req_bits.:[5, 2]);
                  hold (cycles 1) (* WORKAROUND: rx and tx are one line: the send would continue the receive's grid, and ~at is for a fresh one *);
                send ~from:req ~at:resp_at ln [ field resp_a.%(info); field resp_b.%(info) ] ] ] ] ]

let%process asi_slave = [ slave ]
let%program asi_board = chip [ place asi_slave [ an => uio 0; ap => uio 1; u2 => uio 2; u3 => uio 3 ] ]
let programs = [ ("asi_board", asi_board) ]
