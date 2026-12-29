(* DisplayPort AUX channel, source side (the requester): native and
   I2C-over-AUX request transactions and their replies.

   Spec: VESA DisplayPort Standard v1.2, 2.7 (AUX channel) and 3.4 (AUX
   electrical). SPEC CAVEAT: written from memory, the standard not at
   hand (the bit order, polarity and sync form cross-checked against
   patent descriptions of the DP AUX sync only):
   - 3.4: 1 Mbit/s, Manchester-II, UI 0.4 to 0.6 us (0.5 nominal: 2 UI a
     bit); a 1 is a low-to-high transition in the middle of the bit, a 0
     high-to-low;
   - 2.7.3: a transaction starts with SYNC: 10 to 16 pre-charge zeros,
     then 16 zeros, then the AUX_SYNC_END pattern: 2 UI high, then 2 UI
     low (a Manchester violation); it ends with STOP, the same pattern,
     after which the transmitter releases the line;
   - 2.7.4 (request syntax): COMM[3:0] (bit 3: 1 native, 0 I2C-over-AUX;
     native 1000 write, 1001 read; I2C bit 2 MOT, bits 1:0 00 write, 01
     read, 10 write-status-update), ADDR[19:0], LEN[7:0] (bytes - 1, at
     most 16 bytes), the data for writes; MSB first. An I2C address-only
     transaction (a start or a stop on the I2C bus) has no LEN and no data;
   - reply: SYNC, the reply command in the upper nibble of the first byte
     (bits 1:0 native, 3:2 I2C: 00 ACK, 01 NACK, 10 DEFER) and 0000, then
     data (reads), then STOP;
   - 2.7.x: the replier answers within 300 us; the requester times out a
     reply that has not started 400 us after its request's STOP.
   On digital pins: one inout uio pin for the AUX pair through a
   transceiver (idle: released, the bench's pull-up).

   Feature probed: Manchester-II at 1 Mbit/s; the SYNC pattern of 16 zeros
   + sync end (a violation); the 400 us reply timeout; native and I2C
   requests.

   Expression. The request is sent on an NRZ period line of half bits (30
   cycles = 1 UI): the pre-charge/SYNC and AUX_SYNC_END/STOP are constant
   cells, each data bit two cells from a nibble table. The direct form, a
   Manchester line with a raw violation item ([cells "1100"]), is not in
   the language: raw cells are for NRZ and Coding.cells lines, not
   Manchester. The reply is read on a Manchester line, which resyncs on
   every transition (the replier's UI may be 0.4 to 0.6 us), but its
   reader cannot take the sync end: the violation (one bit time high, one
   low) makes it take a bit edge as a middle when the first data bit is a
   0. So the sync end is found by timing the high phases (a 2 UI one ends
   the SYNC, measured with ~elapsed), and a fresh Manchester receive is
   started 2.5 UI (1.25 x the measured high) after its fall: inside the
   first data bit's first half, so its first transition is that bit's
   middle. *)
open Protodsl.Proto

let ui = 30 (* cycles: 0.5 us *)
let bit = 2 * ui

let%pin aux = inout

(* ---------------- request ---------------- *)

let tx_line = line ~tx:aux ~rx:aux (Timing.period (cycles ui))

(* a bit is two cells: 1 = low, high; 0 = high, low *)
let man_bits n v = List.concat (List.init n (fun i -> let b = (v lsr (n - 1 - i)) land 1 = 1 in [ not b; b ]))
let cells_int l = List.fold_left (fun a c -> (a lsl 1) lor if c then 1 else 0) 0 l
let%table man4 = table ~width:8 (List.init 16 (fun v -> cells_int (man_bits 4 v)))
let man8 v = man4.%(v.:[7, 4]) @: man4.%(v.:[3, 0])

(* 26 zeros (10 pre-charge + 16 SYNC), then AUX_SYNC_END: 52 + 4 cells *)
let sync = reserved (concat_msb (List.init 26 (fun _ -> of_int ~width:2 0b10)) @: of_int ~width:4 0b1100)
let stop = reserved (of_int ~width:4 0b1100)

let%param comm = bits 4
let%param addr = bits 20
let%param len = bits 8 (* bytes - 1 *)
let%param addr_only = bits 1 (* I2C address-only: no LEN, no data *)
let%param n_data = bits 5 (* data bytes to send (writes: len + 1; else 0) *)
let%from_host tx_data = bits 8 ~depth:16

(* ---------------- reply ---------------- *)

let rx_line = line ~rx:aux ~coding:Manchester (Timing.period (cycles bit))
let%to_host reply = bits 8 ~depth:20 (* the reply command byte, then the data *)
let%result rcount = bits 5 (* bytes in the reply *)
let%var h = bits 8 and tb = bits 8 and nd = bits 5 and di = bits 5
let%table buf = array ~len:16 (bits 8) (* the write data, popped before the request *)

type err = Timeout | No_sync
type st = Stop | Hunt | Got

(* each data byte's cells are worked out in the cell before it: a
   separate send per byte (pop + encode in the run between) continues the
   grid with 15 cycles for its run, and is late (Timing_violation "a
   transfer continuing a bit grid starts 27 cycles late") *)
let data_items = List.init 16 (fun k -> branch (nd >:. k) [ field (man8 buf.%(of_int ~width:4 k)) ])

let%transaction transact =
  [ nd := n_data;
    loop ~index:di nd [ pop tx_data ~into:tb; buf.%(di) <- tb ];
    send tx_line ([ sync; field (man8 (comm @: addr.:[19, 16])); field (man8 addr.:[15, 8]); field (man8 addr.:[7, 0]); branch (~:addr_only) [ field (man8 len) ] ] @ data_items @ [ stop ]);
    machine Stop (function
      | Stop ->
          [
            (* the reply: its first transition within 400 us of the STOP *)
            wait (falls aux) ~timeout:(us 400) ~else_:[ fail Timeout ];
            goto Hunt ]
      | Hunt ->
          [ wait (rises aux) ~timeout:(us 4) ~else_:[ fail No_sync ];
            wait (falls aux) ~elapsed:h ~timeout:(us 4) ~else_:[ fail No_sync ];
            branch (h >:. (3 * ui / 2)) [ goto Got ] ~else_:[ goto Hunt ] ]
      | Got ->
          [ (* the sync end's fall: data from 2 UI; start inside the first bit's first half *)
            hold (cycles_of ~min:(cycles 4) ((gnd @: h) +: (gnd @: srl h 2)));
            receive rx_line [ stream ~count:rcount ~until:(stable (is aux high) ~for_:(us 3)) reply ] ]) ]

let%process dp_source = [ transact ]
let%program board = chip [ place dp_source [ aux => uio 0 ] ]
let programs = [ ("board", board) ]
