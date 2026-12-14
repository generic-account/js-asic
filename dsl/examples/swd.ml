(* ARM Serial Wire Debug host (ADIv5.2, chapter B4), SWCLK = 60 MHz / 15.

   read : Start APnDP 1 A[2:3] Par Stop Park | trn | ACK(3) | RDATA(32) Par | trn
   write: Start APnDP 0 A[2:3] Par Stop Park | trn | ACK(3) | trn | WDATA(32) Par
   LSB first. ACK OK = 001, WAIT = 010, FAULT = 100 (written MSB first). *)
open Protodsl.Proto

type error = Wait_timeout | Fault | No_response | Parity_error

let%pin swclk = output
let%pin swdio = inout

(* We drive SWDIO while SWCLK is low; the target drives it after the rise,
   so we read its bits on the rise. *)
let swd =
  Line.create ~tx:swdio ~rx:swdio ~start:Immediately ~bit_order:Lsb_first
    (Timing.clocked swclk ~low:(cycles 8) ~high:(cycles 7) ~setup:(cycles 2) ~hold:(cycles 1))

let%param ap = bits 1 (* APnDP *) and addr = bits 2 (* A[3:2] *) and wdata = bits 32
let%result rdata = bits 32
let%var ack = bits 3 and tries = bits 4 and parity_ok = bits 1

let request rnw = frame [ field vdd; parity Even [ field ap; field rnw; field addr ]; field gnd; field vdd ]
let target_drives items = by_receiver (frame ~sample:Clock_rise items)

let read_frame =
  [ request vdd;
    skip 1 (* turnaround *);
    target_drives [ field ack ];
    branch (ack ==:. 0b001) [ target_drives [ parity Even ~ok:parity_ok [ field rdata ] ] ];
    skip 1 ]

let write_frame =
  [ request gnd;
    skip 1;
    target_drives [ field ack ];
    skip 1;
    branch (ack ==:. 0b001) [ parity Even [ field wdata ] ] ]

(* Repeat the whole transfer while the target answers WAIT. *)
let with_retries frame =
  seq
    [ tries := zero 4;
      ack := of_int ~width:3 0b010;
      while_ (ack ==:. 0b010)
        [ check (tries <:. 8) ~else_:[ fail Wait_timeout ];
          tries := tries +:. 1;
          send swd frame ];
      choose ack [ case 0b001 []; case 0b100 [ fail Fault ] ] ~else_:[ fail No_response ] ]

let%transaction read = [ parity_ok := vdd; with_retries read_frame; check parity_ok ~else_:[ fail Parity_error ] ]
let%transaction write = [ with_retries write_frame ]

(* At least 50 ones, then at least 2 idle cycles. *)
let%transaction line_reset = [ send swd [ field (ones 56); field (zero 2) ] ]

let%process swd_host = [ read; write; line_reset ]
