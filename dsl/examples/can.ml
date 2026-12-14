(* CAN 2.0 node at 500 kbit/s (ISO 11898-1), through a transceiver:
   tx and rx pins, dominant = 0. One process: it is either sending its own
   frame or receiving one, and it keeps the error counters of fault
   confinement (error-active / error-passive / bus-off).

   SOF | ID(11) RTR IDE r0 | DLC(4) | DATA(0..8 bytes) | CRC(15) | CRC-del
       | ACK | ACK-del | EOF(7)
   Extended (IDE = 1): ID(11) SRR IDE ID-ext(18) RTR r1 r0 ... *)
open Protodsl.Proto

type error = Bit_error | Stuff_error | Crc_error | Form_error | Ack_error | Arbitration_lost

let%pin can_tx = output
let%pin can_rx = input

(* 20 quanta of 100 ns = 2 us per bit; sample point at 85 %. *)
let can =
  Line.create ~tx:can_tx ~rx:can_rx ~start:Falling_edge
    (Timing.bit_timing ~quantum:(ns 100) ~segments:(1, 8, 8, 3) ~sjw:3)

let%fields can_frame = { id = bits 11; rtr = bits 1; ide = bits 1; id_ext = bits 18; dlc = bits 4; data = bits 64 }
let%var tx = can_frame and rx = can_frame and crc_ok = bits 1
let%var tx_errors = bits 9 and rx_errors = bits 8 and recovered = bits 8 and pending = bits 1
let%from_host tx_queue = bits 99
let%to_host rx_frames = bits 99

(* How a frame travels to and from the host. *)
let packed f = concat_msb [ f.ide; f.id; f.id_ext; f.rtr; f.dlc; f.data ]

(* SOF to EOF, for both sides. In an extended frame the bit after the ID
   is SRR: a receiver stores it into [rtr], and the real RTR overwrites it.
   GAP: a sender must send SRR = 1, but this sends [rtr] there. *)
let frame f ~ack ~eof7 =
  [ monitored ~else_:[ fail Bit_error ]
      [ stuffed ~after:5 ~else_:[ fail Stuff_error ]
          [ crc ~width:15 ~poly:0x4599 ~ok:crc_ok
              [ field gnd (* SOF *);
                monitored ~else_:[ fail Arbitration_lost ]
                  [ field f.id; field f.rtr; field f.ide;
                    branch f.ide [ field f.id_ext; field f.rtr; reserved gnd (* r1 *) ] ];
                reserved gnd (* r0 *);
                field f.dlc;
                branch (f.rtr ==:. 0) [ field f.data ~bytes:f.dlc ~max_bytes:8 ] ] ];
        field vdd (* CRC delimiter *);
        by_receiver ack;
        field vdd (* ACK delimiter *);
        check crc_ok ~else_:[ fail Crc_error ] (* signalled after the ACK delimiter *);
        field (ones 6) (* EOF *);
        eof7 ] ]

let passive = (tx_errors >=:. 128) |: (rx_errors >=:. 128)
let bus_off = tx_errors >=:. 256
let delimiter = seq [ wait (is can_rx high); send can [ field (ones 7) ] ]
let error_frame = seq [ send can [ branch passive [ field (ones 6) ] ~else_:[ field (zero 6) ] ]; delimiter ]
let overload_frame = seq [ send can [ field (zero 6) ]; delimiter ]
let bus_idle = stable (is can_rx high) ~for_:(bit_times 11)
let down x = branch (x <>:. 0) [ x := x -:. 1 ]

let transmit =
  seq
    [ send can (frame tx ~ack:(field gnd ~else_:[ fail Ack_error ]) ~eof7:(field vdd));
      down tx_errors ]

(* A receiver ACKs every frame with a good CRC, whoever it is for. *)
let receive_one =
  seq
    [ receive can
        (frame rx
           ~ack:(branch crc_ok [ field gnd ] ~else_:[ field vdd ])
           ~eof7:(field vdd ~else_:[ overload_frame ]))
        ~else_:[ fail Form_error ];
      push rx_frames (packed rx);
      down rx_errors ]

let recover =
  seq
    [ recovered := zero 8;
      while_ (recovered <>:. 128) [ wait bus_idle; recovered := recovered +:. 1 ];
      tx_errors := zero 9;
      rx_errors := zero 8 ]

let%transaction node =
  [ wait bus_idle;
    forever
      [ wait (any [ falls can_rx; pending; has_data tx_queue ]);
        branch (~:pending &: has_data tx_queue) [ pop tx_queue ~into:(packed tx); pending := vdd ];
        (* the frame stays pending until sent, so errors retransmit it *)
        branch (pending &: is can_rx high)
          [ catch
              [ transmit; pending := gnd ]
              ~on_error:(function
                | Arbitration_lost -> [ wait bus_idle (* simplification: we drop the winner's frame *) ]
                | _ -> [ error_frame; tx_errors := tx_errors +:. 8 ]) ]
          ~else_:[ catch [ receive_one ] ~on_error:(fun _ -> [ error_frame; rx_errors := rx_errors +:. 1 ]) ];
        branch bus_off [ recover ] ] ]

let%process can_node = [ node ]
