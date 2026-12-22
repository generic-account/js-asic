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

(* 20 quanta of 100 ns = 2 us per bit; sample point at 75 %. A resync
   may shorten [after] by sjw quanta, so the steps after a bit get
   (after - sjw) quanta = 24 cycles before the next one. *)
let can = line ~tx:can_tx ~rx:can_rx (Timing.quanta ~quantum:(ns 100) ~before:14 ~after:5 ~sjw:1)
let bit_times n = us (2 * n)

(* The frame we send, or read (also after losing arbitration). [bit12]
   follows the ID: RTR, or SRR (always 1) in an extended frame. *)
let%var id = bits 11 and bit12 = bits 1 and ide = bits 1 and id_ext = bits 18 and rtr = bits 1 and dlc = bits 4
let%var data = bits 64
let%var crc_ok = bits 1 and transmitted = bits 1
let%var queued = bits 99 and pending = bits 1
let%var tx_errors = bits 9 and rx_errors = bits 8 and recovered = bits 8
let%from_host tx_queue = bits 99
let%to_host rx_frames = bits 99

(* How a frame travels to and from the host. *)
let packed = concat_msb [ ide; id; id_ext; rtr; dlc; data ]

type state =
  | Start | Idle | Sending | Receiving | Received | Error_flag | Flag_done | Dominant | Overload | Delimiter
  | Intermission | Suspended | Recovering

let passive = (tx_errors >=:. 128) |: (rx_errors >=:. 128)
let bus_off = tx_errors >=:. 256
let bus_idle = stable (is can_rx high) ~for_:(bit_times 11)
let down x = branch (x <>:. 0) [ x := x -:. 1 ]
let rx_plus n = rx_errors := mux2 (rx_errors >:. 255 - n) (ones 8) (rx_errors +:. n)

(* ISO 11898-1 12.1.4.2: a transmitter's error costs 8, a receiver's 1;
   rules 2, 4, 5 and 6 cost either 8. *)
let error = seq [ branch transmitted [ tx_errors := tx_errors +:. 8 ] ~else_:[ rx_plus 1 ]; goto Error_flag ]
let plus8 = branch transmitted [ tx_errors := tx_errors +:. 8 ] ~else_:[ rx_plus 8 ]
let dominant_flag = monitored ~else_:[ plus8; goto Error_flag ] [ reserved (zero 6) ] (* rules 4, 5 *)
let nack = seq [ branch (~:passive) [ tx_errors := tx_errors +:. 8 ]; goto Error_flag ]
let check_bus_off = branch bus_off [ recovered := zero 8; goto Recovering ]

(* Our frame into the frame vars, ready to send; we read the ACK slot as
   if our CRC matched. *)
let load = seq [ packed := queued; bit12 := mux2 ide vdd rtr; crc_ok := vdd ]

(* SOF to the ACK delimiter, for both sides. A CRC error is signalled
   after the ACK delimiter, so the receiver tests [crc_ok] then. *)
let frame_bits =
  [ monitored ~else_:[ error ]
      [ stuffed ~after:5 ~else_:[ error ]
          [ crc ~width:15 ~poly:0x4599 ~ok:crc_ok
              [ expect gnd ~else_:[ error ] (* SOF *);
                arbitration ~won:transmitted
                  [ field id; field bit12; field ide; branch ide [ field id_ext; field rtr ] ];
                branch ide [ reserved gnd (* r1 *) ];
                reserved gnd (* r0 *);
                field dlc;
                branch (~:(mux2 ide rtr bit12)) [ field data ~bits:(dlc @: zero 3) ] ] ];
      expect vdd ~else_:[ error ] (* CRC delimiter *);
      by_receiver [ branch crc_ok [ expect gnd ~else_:[ nack ] ] ~else_:[ reserved vdd ] ] (* ACK *);
      expect vdd ~else_:[ error ] (* ACK delimiter *) ] ]

(* ISO 11898-1 12.1.4.2: a good reception brings an error-passive counter back to 119..127. *)
let received_ok = branch (rx_errors >:. 127) [ rx_errors := of_int ~width:8 119 ] ~else_:[ down rx_errors ]
let deliver = seq [ branch (~:ide) [ rtr := bit12 ]; push rx_frames packed; received_ok ]

let%transaction node =
  [ machine Start (function
      | Start -> [ wait bus_idle; goto Idle ]
      | Idle ->
          [ wait (is can_rx low |: pending |: has_data tx_queue);
            branch (is can_rx low) [ goto Receiving ];
            branch (~:pending) [ pop tx_queue ~into:queued; pending := vdd ];
            load;
            goto Sending ]
      | Sending ->
          [ send can frame_bits;
            branch (~:transmitted) [ goto Received ] (* lost arbitration: the vars hold the winner's frame *);
            send can [ monitored ~else_:[ error ] [ reserved (ones 7) (* EOF *) ] ];
            pending := gnd;
            down tx_errors;
            goto Intermission ]
      | Receiving -> [ receive can frame_bits; goto Received ]
      | Received (* the frame counts once 6 EOF bits are good; a 7th dominant is an overload *) ->
          [ branch (~:crc_ok) [ error ];
            receive can [ expect (ones 6) ~else_:[ error ] ];
            deliver;
            receive can [ expect vdd ~else_:[ goto Overload ] ];
            goto Intermission ]
      | Error_flag ->
          [ check_bus_off;
            branch passive
              [ (* a passive flag ends at 6 equal bits on the bus, which stuffing detects;
                   128 bits outlast any frame *)
                receive can [ stuffed ~after:5 ~else_:[ goto Flag_done ] [ reserved (zero 128) ] ] ]
              ~else_:[ send can [ dominant_flag ] ];
            goto Flag_done ]
      | Flag_done (* rule 2: a receiver's first bit after its flag *) ->
          [ branch transmitted [ goto Dominant ];
            receive can [ expect gnd ~else_:[ goto Delimiter ] ];
            rx_plus 8;
            receive can [ expect (zero 7) ~else_:[ goto Delimiter ] ];
            plus8;
            goto Dominant ]
      | Dominant (* rule 6: each 8 dominant bits after a flag cost 8 *) ->
          [ check_bus_off; receive can [ expect (zero 8) ~else_:[ goto Delimiter ] ]; plus8; goto Dominant ]
      | Overload -> [ send can [ dominant_flag ]; goto Dominant ]
      | Delimiter (* its first recessive bit is read: 6 more; a dominant 8th is an overload *) ->
          [ receive can [ expect (ones 6) ~else_:[ error ]; expect vdd ~else_:[ goto Overload ] ]; goto Intermission ]
      | Intermission ->
          [ receive can [ expect (ones 2) ~else_:[ goto Overload ] ];
            branch (passive &: transmitted) [ goto Suspended ];
            branch pending [ load ] (* ahead of a SOF in bit 3 *);
            wait (is can_rx low) ~timeout:(ns 2_500) ~else_:[ goto Idle ] (* bit 2's after segment, then bit 3 *);
            branch pending [ goto Sending ] (* a SOF in bit 3: ours too, if one is waiting *);
            goto Receiving ]
      | Suspended (* an error-passive transmitter waits 8 more bits *) ->
          [ wait (is can_rx low) ~timeout:(ns 18_500) ~else_:[ goto Idle ]; goto Receiving ]
      | Recovering (* bus-off: 128 runs of 11 recessive bits *) ->
          [ wait bus_idle;
            recovered := recovered +:. 1;
            branch (recovered ==:. 128) [ tx_errors := zero 9; rx_errors := zero 8; goto Idle ];
            hold (bit_times 11);
            goto Recovering ]) ]

let%process can_node = [ node ]
