(* CAN 2.0 node at 500 kbit/s (ISO 11898-1), through a transceiver:
   tx and rx pins, dominant = 0. One process: it is either sending its own
   frame or receiving one, and it keeps the error counters of fault
   confinement (error-active / error-passive / bus-off).

   SOF | ID(11) RTR IDE r0 | DLC(4) | DATA(0..8 bytes) | CRC(15) | CRC-del
       | ACK | ACK-del | EOF(7)
   Extended (IDE = 1): ID(11) SRR IDE ID-ext(18) RTR r1 r0 ... *)
open Protodsl.Proto

let%pin can_tx = output
let%pin can_rx = input

(* 20 quanta of 100 ns = 2 us per bit; sample point at 85 %. *)
let can = line ~tx:can_tx ~rx:can_rx (Timing.quanta ~quantum:(ns 100) ~segments:(16, 3) ~sjw:3)

(* [bit12] follows the ID: RTR, or SRR (always 1) in an extended frame. *)
let%fields can_frame =
  { id = bits 11; bit12 = bits 1; ide = bits 1; id_ext = bits 18; rtr = bits 1; dlc = bits 4; data = bits 64 }

let%var tx = can_frame and rx = can_frame and tx_crc_ok = bits 1 and rx_crc_ok = bits 1
let%var queued = bits 99 and pending = bits 1 and transmitted = bits 1
let%var tx_errors = bits 9 and rx_errors = bits 8 and recovered = bits 8
let%from_host tx_queue = bits 99
let%to_host rx_frames = bits 99

(* How a frame travels to and from the host. *)
let packed f = concat_msb [ f.ide; f.id; f.id_ext; f.rtr; f.dlc; f.data ]

type state = Start | Idle | Sending | Receiving | Received | Intermission | Suspended | Recovering

let passive = (tx_errors >=:. 128) |: (rx_errors >=:. 128)
let bus_off = tx_errors >=:. 256
let bus_idle = stable (is can_rx high) ~for_:(bit_times can 11)
let delimiter = seq [ wait (is can_rx high); send can [ reserved (ones 8) ] ]
let error_flag = seq [ send can [ branch passive [ reserved (ones 6) ] ~else_:[ reserved (zero 6) ] ]; delimiter ]
let overload = seq [ send can [ reserved (zero 6) ]; delimiter; goto Intermission ]
let down x = branch (x <>:. 0) [ x := x -:. 1 ]

(* ISO 11898-1 12.1.4.2: a transmitter's error costs 8, a receiver's 1. *)
let tx_error = seq [ error_flag; tx_errors := tx_errors +:. 8; goto Intermission ]
let rx_error = seq [ error_flag; rx_errors := mux2 (rx_errors ==:. 255) rx_errors (rx_errors +:. 1); goto Intermission ]
let error = branch transmitted [ tx_error ] ~else_:[ rx_error ] (* after losing arbitration we are a receiver *)

(* SOF to the ACK delimiter, for both sides. A CRC error is signalled
   after the ACK delimiter, so the receiver tests [crc_ok] then. *)
let frame_bits f ~crc_ok ~nack =
  [ monitored ~else_:[ error ]
      [ stuffed ~after:5 ~else_:[ error ]
          [ crc ~width:15 ~poly:0x4599 ~ok:crc_ok
              [ expect gnd ~else_:[ error ] (* SOF *);
                arbitration ~else_:[ transmitted := gnd ]
                  [ field f.id; field f.bit12; field f.ide; branch f.ide [ field f.id_ext; field f.rtr ] ];
                branch f.ide [ reserved gnd (* r1 *) ];
                reserved gnd (* r0 *);
                field f.dlc;
                branch (mux2 f.ide f.rtr f.bit12 ==:. 0) [ field f.data ~bytes:f.dlc ] ] ];
      expect vdd ~else_:[ error ] (* CRC delimiter *);
      by_receiver [ branch crc_ok [ expect gnd ~else_:nack ] ~else_:[ reserved vdd ] ] (* ACK *);
      expect vdd ~else_:[ error ] (* ACK delimiter *) ] ]

(* ISO 11898-1 12.1.4.2: a good reception brings an error-passive counter back to 119..127. *)
let received_ok = branch (rx_errors >:. 127) [ rx_errors := of_int ~width:8 119 ] ~else_:[ down rx_errors ]
let deliver f = seq [ branch (~:(f.ide)) [ f.rtr := f.bit12 ]; push rx_frames (packed f); received_ok ]

let%transaction node =
  [ drive can_tx high;
    machine Start (function
      | Start -> [ wait bus_idle; goto Idle ]
      | Idle ->
          [ wait (falls can_rx |: pending |: has_data tx_queue);
            branch (is can_rx low) [ goto Receiving ];
            branch (~:pending &: has_data tx_queue) [ pop tx_queue ~into:queued; pending := vdd ];
            branch pending [ goto Sending ] ~else_:[ goto Idle ] ]
      | Sending ->
          [ packed tx := queued;
            tx.bit12 := mux2 tx.ide vdd tx.rtr;
            transmitted := vdd;
            send can
              (frame_bits tx ~crc_ok:tx_crc_ok
                 ~nack:[ error_flag; branch (~:passive) [ tx_errors := tx_errors +:. 8 ]; goto Intermission ]);
            branch (~:transmitted)
              [ (* lost arbitration: the winner's frame was read into tx *)
                packed rx := packed tx; rx.bit12 := tx.bit12; rx_crc_ok := tx_crc_ok; goto Received ];
            send can [ monitored ~else_:[ tx_error ] [ reserved (ones 7) (* EOF *) ] ];
            pending := gnd;
            down tx_errors;
            goto Intermission ]
      | Receiving -> [ receive can (frame_bits rx ~crc_ok:rx_crc_ok ~nack:[]); goto Received ]
      | Received (* the frame counts once 6 EOF bits are good; a 7th dominant is an overload *) ->
          [ branch (~:rx_crc_ok) [ rx_error ];
            receive can [ expect (ones 6) ~else_:[ rx_error ] ];
            deliver rx;
            receive can [ expect vdd ~else_:[ overload ] ];
            goto Intermission ]
      | Intermission ->
          [ branch bus_off [ recovered := zero 8; goto Recovering ];
            receive can [ expect (ones 2) ~else_:[ overload ] ];
            branch (passive &: transmitted) [ transmitted := gnd; goto Suspended ];
            transmitted := gnd;
            wait (is can_rx low) ~timeout:(bit_times can 1) ~else_:[ goto Idle ] (* a SOF in bit 3 *);
            goto Receiving ]
      | Suspended (* an error-passive transmitter waits 8 more bits *) ->
          [ wait (is can_rx low) ~timeout:(bit_times can 9) ~else_:[ goto Idle ]; goto Receiving ]
      | Recovering (* bus-off: 128 runs of 11 recessive bits *) ->
          [ wait bus_idle;
            recovered := recovered +:. 1;
            branch (recovered ==:. 128) [ tx_errors := zero 9; rx_errors := zero 8; goto Idle ];
            hold (bit_times can 11);
            goto Recovering ]) ]

let%process can_node = [ node ]
