(* ARM Serial Wire Debug host (ADIv5.2, chapter B4), SWCLK = 60 MHz / 15.

   read : Start APnDP 1 A[2:3] Par Stop Park | trn | ACK(3) | RDATA(32) Par | trn
   write: Start APnDP 0 A[2:3] Par Stop Park | trn | ACK(3) | trn | WDATA(32) Par
   LSB first. ACK OK = 001, WAIT = 010, FAULT = 100 (written MSB first). *)
open Protodsl.Proto

type error = Wait_timeout | Fault | No_response | Parity_error

let%pin swclk = output
let%pin swdio = inout

(* We drive SWDIO while SWCLK is low and read the target's bits on the rise. *)
let swd =
  line ~tx:swdio ~rx:swdio ~bit_order:Lsb_first ~byte_order:Little_endian
    (Timing.clocked swclk ~t_low:(cycles 8) ~t_high:(cycles 7) ~t_setup:(cycles 2) ~t_hold:(cycles 1))

let%param ap = bits 1 (* APnDP *) and addr = bits 2 (* A[3:2] *) and wdata = bits 32
let%result rdata = bits 32
let%var ack = bits 3 and tries = bits 4 and request_ok = bits 1 and data_ok = bits 1

let request rnw =
  [ reserved vdd (* start *);
    parity Even ~ok:request_ok [ field ap; reserved rnw; field addr ];
    reserved gnd (* stop *);
    reserved vdd (* park *) ]

let read_frame =
  request vdd
  @ [ skip 1 (* turnaround *);
      by_receiver [ field ack ];
      branch (ack ==:. 0b001) [ by_receiver [ parity Even ~ok:data_ok [ field rdata ] ] ];
      skip 1 ]

let write_frame =
  request gnd
  @ [ skip 1;
      by_receiver [ field ack ];
      skip 1;
      branch (ack ==:. 0b001) [ parity Even ~ok:data_ok [ field wdata ]; reserved (zero 8) (* idle cycles *) ] ]

(* Repeat the whole transfer while the target answers WAIT. *)
type state = Try

let with_retries frame =
  seq
    [ tries := zero 4;
      machine Try (function
        | Try ->
            [ branch (tries ==:. 8) [ fail Wait_timeout ];
              tries := tries +:. 1;
              send swd frame;
              branch (ack ==:. 0b010) [ goto Try ] ]);
      branch (ack ==:. 0b100) [ fail Fault ];
      branch (ack <>:. 0b001) [ fail No_response ] ]

let%transaction read = [ with_retries read_frame; branch (~:data_ok) [ fail Parity_error ] ]
let%transaction write = [ with_retries write_frame ]

(* At least 50 ones, then at least 2 idle cycles. *)
let%transaction line_reset = [ send swd [ reserved (ones 56); reserved (zero 2) ] ]

let%process swd_host = [ read; write; line_reset ]
