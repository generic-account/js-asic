(* CAN 2.0 node at 500 kbit/s (ISO 11898-1), through a transceiver:
   tx and rx pins, dominant = 0. One process: it is either sending its own
   frame or receiving one, and it keeps the error counters of fault
   confinement (error-active / error-passive / bus-off).

   SOF | ID(11) RTR IDE r0 | DLC(4) | DATA(0..8 bytes) | CRC(15) | CRC-del
       | ACK | ACK-del | EOF(7)
   Extended (IDE = 1): ID(11) SRR IDE ID-ext(18) RTR r1 r0 ...

   Known gap: after losing arbitration the node reads and ACKs the
   winner's frame, but does not pass it to the host. *)
open Protodsl.Proto

type error = Bit_error | Stuff_error | Crc_error | Form_error | Ack_error | Arbitration_lost

let%pin can_tx = output
let%pin can_rx = input

(* 20 quanta of 100 ns = 2 us per bit; sample point at 85 %. *)
let can = line ~tx:can_tx ~rx:can_rx (Timing.quanta ~quantum:(ns 100) ~segments:(1, 8, 8, 3) ~sjw:3)

let%fields can_frame = { id = bits 11; rtr = bits 1; ide = bits 1; id_ext = bits 18; dlc = bits 4; data = bits 64 }
let%var tx = can_frame and rx = can_frame and tx_crc_ok = bits 1 and rx_crc_ok = bits 1
let%var queued = bits 99 and pending = bits 1
let%var tx_errors = bits 9 and rx_errors = bits 8 and recovered = bits 8
let%from_host tx_queue = bits 99
let%to_host rx_frames = bits 99

(* How a frame travels to and from the host. *)
let packed f = concat_msb [ f.ide; f.id; f.id_ext; f.rtr; f.dlc; f.data ]

(* SOF to EOF, for both sides. [bit12] follows the ID: RTR, or SRR in an
   extended frame. The side-specific parts are arguments. *)
let frame_bits f ~crc_ok ~bit12 ~ack ~eof7 =
  [ monitored ~else_:[ fail Bit_error ]
      [ stuffed ~after:5 ~else_:[ fail Stuff_error ]
          [ crc ~width:15 ~poly:0x4599 ~ok:crc_ok
              [ expect gnd ~else_:[ fail Form_error ] (* SOF *);
                monitored ~on_loss:Listen ~else_:[ fail Arbitration_lost ]
                  [ field f.id; bit12; field f.ide; branch f.ide [ field f.id_ext; field f.rtr ] ];
                branch f.ide [ reserved gnd (* r1 *) ];
                reserved gnd (* r0 *);
                field f.dlc;
                branch (f.rtr ==:. 0) [ field f.data ~bytes:(mux2 (f.dlc >:. 8) (of_int ~width:4 8) f.dlc) ] ] ];
      expect vdd ~else_:[ fail Form_error ] (* CRC delimiter *);
      by_receiver [ ack ];
      expect vdd ~else_:[ fail Form_error ] (* ACK delimiter *);
      branch (~:crc_ok) [ fail Crc_error ] (* signalled after the ACK delimiter *);
      expect (ones 6) ~else_:[ fail Form_error ] (* EOF *);
      eof7 ] ]

let passive = (tx_errors >=:. 128) |: (rx_errors >=:. 128)
let bus_off = tx_errors >=:. 256
let bus_idle = stable (is can_rx high) ~for_:(bit_times can 11)
let delimiter = seq [ wait (is can_rx high); send can [ reserved (ones 7) ] ]
let error_frame = seq [ send can [ branch passive [ reserved (ones 6) ] ~else_:[ reserved (zero 6) ] ]; delimiter ]
let overload_frame = seq [ send can [ reserved (zero 6) ]; delimiter ]
let down x = branch (x <>:. 0) [ x := x -:. 1 ]

type state = Start | Waiting | Sending | Receiving | Suspended | Recovering

let%transaction node =
  [ machine Start (function
      | Start -> [ wait bus_idle; goto Waiting ]
      | Waiting ->
          [ wait (falls can_rx |: pending |: has_data tx_queue);
            branch (is can_rx low) [ goto Receiving ];
            branch pending [ goto Sending ];
            pop tx_queue ~into:queued;
            pending := vdd;
            goto Sending ]
      | Sending ->
          [ packed tx := queued (* losing arbitration reads the winner into tx *);
            catch
              [ send can
                  (frame_bits tx ~crc_ok:tx_crc_ok
                     ~bit12:(field (mux2 tx.ide vdd tx.rtr))
                     ~ack:(expect gnd ~else_:[ fail Ack_error ])
                     ~eof7:(reserved vdd));
                pending := gnd;
                down tx_errors ]
              ~on_error:(function
                | Arbitration_lost -> []
                | _ -> [ error_frame; tx_errors := tx_errors +:. 8 ]);
            branch bus_off [ recovered := zero 8; goto Recovering ];
            hold (bit_times can 3) (* intermission *);
            branch passive [ goto Suspended ] ~else_:[ goto Waiting ] ]
      | Receiving ->
          [ catch
              [ receive can
                  (frame_bits rx ~crc_ok:rx_crc_ok ~bit12:(field rx.rtr)
                     ~ack:(branch rx_crc_ok [ reserved gnd ] ~else_:[ reserved vdd ])
                     ~eof7:(expect vdd ~else_:[ overload_frame ]));
                push rx_frames (packed rx);
                down rx_errors ]
              ~on_error:(fun _ -> [ error_frame; rx_errors := mux2 (rx_errors ==:. 255) rx_errors (rx_errors +:. 1) ]);
            hold (bit_times can 3) (* intermission *);
            goto Waiting ]
      | Suspended (* an error-passive transmitter waits 8 more bits *) ->
          [ wait (falls can_rx) ~timeout:(bit_times can 8) ~else_:[ goto Waiting ]; goto Receiving ]
      | Recovering (* bus-off: 128 runs of 11 recessive bits *) ->
          [ wait bus_idle;
            recovered := recovered +:. 1;
            branch (recovered ==:. 128) [ tx_errors := zero 9; rx_errors := zero 8; goto Waiting ];
            hold (bit_times can 11);
            goto Recovering ]) ]

let%process can_node = [ node ]
