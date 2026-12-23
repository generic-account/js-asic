(* CAN FD node (ISO 11898-1:2015), through a transceiver: tx and rx pins,
   dominant = 0. Like examples/can.ml (fault confinement, error and
   overload frames), but it sends and receives FD frames (FBFF / FEFF):

   SOF | ID(11) RRS IDE FDF res BRS ESI | DLC(4) | DATA(0..64 bytes)
       | stuff count(3) parity | CRC(17 or 21) | CRC-del | ACK | ACK-del | EOF(7)
   Extended (IDE = 1): ID(11) SRR IDE ID-ext(18) RRS FDF res BRS ESI ...

   If BRS is 1, the bits from BRS's sample point to the CRC delimiter's
   sample point go at the data bit rate (10.4.2.4, 11.3.1). There are no
   remote frames in FD format. *)
open Protodsl.Proto

let%pin can_tx = output
let%pin can_rx = input

(* Nominal (arbitration) phase, 125 kbit/s: 8 us a bit, sample point at
   75 %, resync by up to 400 ns. A resync may shorten the rest of a bit by
   that, so the steps between two bits get 2 us - 400 ns = 96 cycles. At
   500 kbit/s (as in examples/can.ml) they would get 24. *)
let can = line ~tx:can_tx ~rx:can_rx (Timing.period ~sample:(us 6) ~resync:(ns 400) (us 8))
let bit_times n = us (8 * n)

(* GAP: the data phase. With BRS = 1 the frame switches to the data bit rate
   (e.g. 1 Mbit/s: [Timing.period ~sample:(ns 750) ~resync:(ns 100) (us 1)];
   slack 250 - 100 ns = 9 cycles) at BRS's sample point, and back to [can] at the
   CRC delimiter's sample point (11.3.1); a transmitter reads its own bits
   back at a secondary sample point, its loop delay plus an offset
   (transmitter delay compensation, 11.3.3), because at 1 Mbit/s and up the
   transceiver's delay is a large part of a bit. A line has one timing for
   the whole of a transfer, so [frame_bits] runs on [can] throughout. *)

(* The frame we send, or read (also after losing arbitration). [bit12]
   follows the ID: RRS (sent 0; read as either) in a base frame, SRR
   (always 1) in an extended one, where [rrs] follows the ID extension. *)
let%var id = bits 11 and bit12 = bits 1 and ide = bits 1 and id_ext = bits 18 and rrs = bits 1
let%var brs = bits 1 and esi = bits 1 and dlc = bits 4
let%var sc_gray = bits 3 and crc_ok = bits 1 and sc_ok = bits 1 and ack_tail = bits 1 and transmitted = bits 1
let%var queued = bits 36 and pending = bits 1
let%var tx_errors = bits 9 and rx_errors = bits 8 and recovered = bits 8

(* A frame travels to and from the host as a head and its data bytes: 64
   of them do not fit in an engine's registers, so they are streamed (a
   64-byte FIFO each way). A sent frame's bytes stay in [tx_data]
   until it is sent whole, so a retry sends them again; the host pushes
   them before the head. Each received frame (also one we lose
   arbitration to) pushes its bytes as they come, then a head: 1 and the
   head if the frame is good, else 0 (the host drops the bytes since the
   last head). The host's [esi] is ignored. *)
let%from_host tx_heads = bits 36
let%from_host tx_data = bits 8 ~depth:64
let%to_host rx_heads = bits 37
let%to_host rx_data = bits 8 ~depth:64

let head = concat_msb [ ide; id; id_ext; brs; esi; dlc ]

type state =
  | Start | Idle | Sending | Receiving | Received | Error_flag | Flag_done | Dominant | Overload | Delimiter
  | Intermission | Suspended | Recovering | Foreign | Rx_error

let passive = (tx_errors >=:. 128) |: (rx_errors >=:. 128)
let bus_off = tx_errors >=:. 256
let bus_idle = stable (is can_rx high) ~for_:(bit_times 11)
let down x = branch (x <>:. 0) [ x := x -:. 1 ]
let rx_plus n = rx_errors := mux2 (rx_errors >:. 255 - n) (ones 8) (rx_errors +:. n)

(* 12.1.4.2: a transmitter's error costs 8, a receiver's 1; rules 2, 4, 5
   and 6 cost either 8. *)
let error = seq [ branch transmitted [ tx_errors := tx_errors +:. 8 ] ~else_:[ rx_plus 1 ]; goto Error_flag ]

(* A receiver's error (also after losing arbitration) drops the bytes: a
   state, so the frame's items share its code. *)
let rx_error = goto Rx_error
let plus8 = branch transmitted [ tx_errors := tx_errors +:. 8 ] ~else_:[ rx_plus 8 ]
let dominant_flag = monitored ~else_:[ plus8; goto Error_flag ] [ reserved (zero 6) ]
let nack = seq [ branch (~:passive) [ tx_errors := tx_errors +:. 8 ]; goto Error_flag ]
let check_bus_off = branch bus_off [ recovered := zero 8; goto Recovering ]

(* 10.4.2.5: DLC 0..8 is that many bytes; 9..15 are 12, 16, 20, 24, 32, 48, 64. *)
let dlc_bytes = mux dlc (List.map (of_int ~width:7) [ 0; 1; 2; 3; 4; 5; 6; 7; 8; 12; 16; 20; 24; 32; 48; 64 ])

(* Our frame into the frame vars, ready to send. ESI (10.4.2.4) is 0 while
   we are error active. We read the ACK slot as if our CRC matched, and
   drive a recessive ACK tail if we lose arbitration. *)
let load =
  seq [ head := queued; bit12 := ide; rrs := gnd; esi := passive; crc_ok := vdd; sc_ok := vdd; ack_tail := vdd ]

(* SOF to the ACK delimiter, for both sides. A node that loses arbitration
   in the ID reads the rest: the winner's frame, its bytes into [rx_data]
   (the payload's ~into), and ACKs it. *)
let frame_bits ~payload =
  [ monitored ~else_:[ rx_error ]
      [ (* GAP: the CRC is CRC-17 if DLC <= 10, else CRC-21 (10.4.2.6). The
           DLC is read inside the CRC, and a frame may not test a var it reads
           later, so [branch (dlc >:. 10) [ crc ~width:21 .. ] ~else_:[ crc
           ~width:17 .. ]] around the items is a build error. A controller
           runs both CRCs (and CRC-15 for classic frames) from SOF and picks
           one at the CRC field. Written: CRC-21 always. *)
        crc ~width:21 ~poly:0x102899 ~init:0x100000 ~ok:crc_ok
          [ (* GAP: in FD frames the CRC covers the dynamic stuff bits too
               (10.4.2.6), but [crc] around [stuffed] covers data bits only. *)
            stuffed ~after:5 ~else_:[ rx_error ]
              [ expect gnd ~else_:[ rx_error ] (* SOF *);
                arbitration ~won:transmitted [ field id; field bit12; field ide; branch ide [ field id_ext; field rrs ] ];
                (* GAP: a classic frame (FDF = 0) has a CRC-15 and no stuff
                   count, so it cannot share this frame (see the CRC GAP above).
                   Written: it is ignored until the bus is idle, like a
                   protocol exception. *)
                expect vdd ~else_:[ goto Foreign ] (* FDF *);
                expect gnd ~else_:[ goto Foreign ] (* res: 1 is a protocol exception (10.4.2.4) *);
                field brs (* GAP: the data phase starts at this bit's sample point *);
                field esi;
                field dlc;
                payload ];
            (* GAP: [stuffed] puts a stuff bit after its last bit if the last
               5 are equal, but here the first fixed stuff bit replaces it
               (10.5, as I read it). *)
            (* GAP: fixed stuff bits (10.5): one before the stuff count, then
               one after every 4 bits up to the end of the CRC, each the
               complement of the bit before it, whatever the run. The reader
               checks them (form error). [stuffed] only knows runs. *)
            (* GAP: the stuff count is the number of dynamic stuff bits mod 8,
               Gray coded (10.4.2.6). [stuffed] does not give its count, and a
               frame cannot compute anything mid-transfer. The transmitter
               cannot precompute it either without simulating the stuffing.
               Written: whatever [sc_gray] holds is sent, and the receiver
               checks only its parity. *)
            crc ~width:1 ~poly:1 ~ok:sc_ok [ field sc_gray ] (* even parity *) ];
      expect vdd ~else_:[ rx_error ] (* CRC delimiter; GAP: the data phase ends at its sample point *);
      by_receiver [ branch (crc_ok &: sc_ok) [ expect gnd ~else_:[ nack ] ] ~else_:[ reserved vdd ] ] (* ACK *);
      (* 10.4.2.7: after a bit rate switch, receivers' ACKs may be out of
         phase, so a transmitter accepts a 2-bit ACK. Receivers drive a
         recessive bit here (it is the ACK delimiter for them, unchecked:
         [by_receiver] has no [monitored]); if the transmitter reads it as
         dominant, the delimiter is the next bit. *)
      by_receiver [ field ack_tail ];
      branch (~:ack_tail) [ expect vdd ~else_:[ rx_error ] (* ACK delimiter *) ] ] ]

(* 12.1.4.2: a good reception brings an error-passive counter back to 119..127. *)
let received_ok = branch (rx_errors >:. 127) [ rx_errors := of_int ~width:8 119 ] ~else_:[ down rx_errors ]
let deliver = seq [ push rx_heads (vdd @: head); received_ok ]

(* Sent with its EOF, so its bytes leave [tx_data] only once it is through.
   A node that has lost (they stay) ends the frame after the ACK delimiter,
   as a receiver does. *)
let sent_frame =
  frame_bits ~payload:(stream tx_data ~words:dlc_bytes ~into:rx_data)
  @ [ branch transmitted [ monitored ~else_:[ rx_error ] [ reserved (ones 7) (* EOF *) ] ] ]
  (* rx_error, as [error] here (transmitted): the frame's handler, so one context fewer *)

let received_frame = frame_bits ~payload:(stream rx_data ~words:dlc_bytes)

let%transaction node =
  [ machine Start (function
      | Start -> [ wait bus_idle; goto Idle ]
      | Idle ->
          [ wait (is can_rx low |: pending |: has_data tx_heads);
            branch (is can_rx low) [ goto Receiving ];
            branch (~:pending) [ pop tx_heads ~into:queued; pending := vdd ];
            load;
            goto Sending ]
      | Sending ->
          [ send can sent_frame;
            branch (~:transmitted) [ goto Received ] (* lost arbitration: the vars hold the winner's frame *);
            pending := gnd;
            down tx_errors;
            goto Intermission ]
      | Receiving -> [ ack_tail := vdd; transmitted := gnd; receive can received_frame; goto Received ]
      | Received (* 10.4.2.6: a stuff count error is a CRC error, signalled after the ACK delimiter *) ->
          [ (* GAP: also compare [sc_gray] with our own count of stuff bits. *)
            branch (~:(crc_ok &: sc_ok)) [ rx_error ];
            receive can [ expect (ones 6) ~else_:[ rx_error ] ];
            deliver;
            receive can [ expect vdd ~else_:[ goto Overload ] ];
            goto Intermission ]
      | Error_flag ->
          [ check_bus_off;
            branch passive
              [ receive can [ stuffed ~after:5 ~else_:[ goto Flag_done ] [ reserved (zero 128) ] ] ]
              ~else_:[ send can [ dominant_flag ] ];
            goto Flag_done ]
      | Flag_done ->
          [ branch transmitted [ goto Dominant ];
            receive can [ expect gnd ~else_:[ goto Delimiter ] ];
            rx_plus 8;
            receive can [ expect (zero 7) ~else_:[ goto Delimiter ] ];
            plus8;
            goto Dominant ]
      | Dominant -> [ check_bus_off; receive can [ expect (zero 8) ~else_:[ goto Delimiter ] ]; plus8; goto Dominant ]
      | Overload -> [ send can [ dominant_flag ]; goto Dominant ]
      | Delimiter ->
          [ receive can [ expect (ones 6) ~else_:[ error ]; expect vdd ~else_:[ goto Overload ] ]; goto Intermission ]
      | Intermission ->
          [ receive can [ expect (ones 2) ~else_:[ goto Overload ] ];
            branch (passive &: transmitted) [ goto Suspended ];
            (* The receive ends at the 2nd bit's sample point, with 2 us
               (120 cycles) of it to go; about 25 cycles of steps
               come before the wait, so it starts in that segment, before bit
               3, and its timeout is that segment and bit 3 (2 + 8 us). At
               500 kbit/s that segment is 30 cycles. *)
            branch pending [ load ];
            wait (is can_rx low) ~timeout:(us 10) ~else_:[ goto Idle ];
            branch pending [ goto Sending ];
            goto Receiving ]
      | Suspended -> [ wait (is can_rx low) ~timeout:(us 74) ~else_:[ goto Idle ]; goto Receiving ]
      | Recovering ->
          [ wait bus_idle;
            recovered := recovered +:. 1;
            branch (recovered ==:. 128) [ tx_errors := zero 9; rx_errors := zero 8; goto Idle ];
            hold (bit_times 11);
            goto Recovering ]
      | Foreign (* a protocol exception, or a classic frame: wait for 11 recessive bits (10.4.2.4) *) ->
          [ wait bus_idle; goto Idle ]
      | Rx_error -> [ branch (~:transmitted) [ push rx_heads (gnd @: zero 36) ]; error ]) ]

let%process can_fd_node = [ node ]
let%program can_fd_board = chip [ place can_fd_node [ can_tx => uo 0; can_rx => ui 0 ] ]
