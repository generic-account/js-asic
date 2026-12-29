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
   comparators; a driver's two inputs): rx_n / rx_p in, tx_n / tx_p out,
   a pulse high for less than a half bit from its edge (the bench: 2 us;
   this side sends 3 us, a whole half-bit cell).
   1 cycle = 16.67 ns: 3 us = 180 cycles. *)
open Protodsl.Proto

let%pin rx_n = input and rx_p = input and tx_n = output and tx_p = output

(* A half-bit cell carries 2 bits: (negative, positive). Read 1 us into
   the cell: the pulse is high from the cell's edge for at least 2 us, and
   a 1 % rate error moves the 27th cell's read by 48 cycles (inside 0..120). *)
let rxl = line ~rx:(lanes [ rx_n; rx_p ]) (Timing.period ~sample:(cycles 60) (cycles 180))
let txl = line ~tx:(lanes [ tx_n; tx_p ]) ~idle:low (Timing.period (cycles 180))

(* the cells of a frame of bits b0..b(n-1): the middle of each bit, and
   between bits the extra pulse (as (neg, pos) pairs, first first) *)
let cells_of (bits : bool list) =
  let rec go = function
    | [] -> []
    | [ b ] -> [ (not b, b) ]
    | b :: (c :: _ as r) -> (not b, b) :: (b && c, (not b) && not c) :: go r
  in
  go bits

(* the slave response for info I3..I0 (ST I3 I2 I1 I0 PB EB), 13 cells,
   26 bits, cell 0 first (MSB) *)
let response_cells info =
  let i = List.init 4 (fun k -> (info lsr (3 - k)) land 1 = 1) in
  let pb = List.fold_left (fun a b -> a <> b) false i in
  let cs = cells_of ((false :: i) @ [ pb; true ]) in
  List.fold_left (fun a (n, p) -> (a lsl 2) lor ((if n then 2 else 0) lor if p then 1 else 0)) 0 cs

let%table resp = table ~width:26 (List.init 16 response_cells)

let%param addr = bits 5
let%from_host inputs = bits 4 (* the sensor bits the slave answers with; the latest is kept *)
let%to_host outputs = bits 5 (* bit 4: 1 = a parameter (write parameter), 0 = outputs (data exchange); bits 3..0 *)
let%var raw = bits 54 and exp = bits 54 and eq = bits 1 and par = bits 1 and ok = bits 1 and req_bits = bits 14 and cur = bits 4 and info = bits 4
let%anchor req = anchor

(* bit i of the request is the positive half of cell 2i: raw's bit 52 - 4i
   (cell 0, the first read, is raw's top 2 bits) *)
let b i = raw.:[52 - (4 * i), 52 - (4 * i)]

(* the cells the 14 bits read imply: equal to what was read iff every pulse
   is where Manchester puts it, with alternating signs *)
let rb i = req_bits.:[13 - i, 13 - i]
let expected =
  let bs = List.init 14 rb in
  let rec go = function
    | [] -> []
    | [ x ] -> [ ~:x; x ]
    | x :: (y :: _ as r) -> [ ~:x; x; x &: y; ~:x &: ~:y ] @ go r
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
        wait (stable (is rx_n low &: is rx_p low) ~for_:(us 9));
        receive ~mark:req ~on_edge:(rises rx_n) rxl [ field raw ];
        req_bits := concat_msb (List.init 14 b);
        (* ST 0, EB 1, Manchester and alternation (expected), even parity
           over SB..PB *)
        exp := expected;
        eq := raw ==: exp;
        par := reduce ~f:( ^: ) (List.init 12 (fun i -> rb (i + 1)));
        ok := eq &: ~:(rb 0) &: rb 13 &: ~:par;
        branch (has_data inputs) [ pop inputs ~into:cur ];
        (* the request's bits: SB = b1, A4..A0 = b2..b6, I4..I0 = b7..b11 *)
        branch (ok &: (req_bits.:[11, 7] ==: addr) &: ~:(req_bits.:[6, 6]))
          [ branch (~:(req_bits.:[12, 12]))
              [ (* data exchange: answer the inputs, pass the outputs on *)
                info := cur;
                push outputs (gnd @: req_bits.:[5, 2]);
                send ~from:req ~at:resp_at txl [ field resp.%(info) ] ]
              ~else_:
                [ (* write parameter: echo it *)
                  info := req_bits.:[5, 2];
                  push outputs (vdd @: req_bits.:[5, 2]);
                  send ~from:req ~at:resp_at txl [ field resp.%(info) ] ] ] ] ]

let%process asi_slave = [ slave ]
let%program asi_board = chip [ place asi_slave [ rx_n => ui 0; rx_p => ui 1; tx_n => uo 0; tx_p => uo 1 ] ]
let programs = [ ("asi_board", asi_board) ]
