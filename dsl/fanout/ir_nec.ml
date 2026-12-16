(* NEC infrared remote control protocol (NEC uPD6121 / uPD6122):
   38 kHz carrier (1/3 duty cycle), pulse-distance coding with unit T = 562.5 us,
   LSB first, 108 ms repeat period, and repeat codes.

   Data frame (standard NEC):
     9.0 ms mark | 4.5 ms space | addr(8) ~addr(8) cmd(8) ~cmd(8) | 562.5 us mark
   Extended NEC replaces ~addr(8) with the upper 8 bits of a 16-bit address.
   Bit '0': 562.5 us mark + 562.5 us space (2T).
   Bit '1': 562.5 us mark + 1687.5 us space (4T).
   Repeat code (every 108 ms while held):
     9.0 ms mark | 2.25 ms space | 562.5 us mark

   Transmitter drives an active-high IR LED pin with a 38 kHz carrier.
   Receiver reads an active-low demodulator output (e.g. Vishay TSOP38238). *)
open Protodsl.Proto

(* ---------------- Transmitter ---------------- *)

let%pin ir_out = output (* active high: rests low (LED off) *)
let%param tx_extended = bits 1 (* 0 = standard NEC, 1 = 16-bit extended address *)
let%from_host tx_cmd = bits 32 (* repeats(8), addr(16), cmd(8) *)
let%var tx_word = bits 32 and tx_data = bits 32 and tx_reps = bits 8 and tx_timer = bits 1

(* GAP: no carrier on a line, so the carrier is written as bits: a line
   of 526-cycle bits, and a carrier period is 1 0 0 (1578 cycles: 38.02
   kHz, 1/3 duty). A mark is n carrier periods, a space n zero bits. *)
let ir = line ~tx:ir_out ~idle:low (Timing.period (cycles 526))
let mark n = reserved (repeat (of_int ~width:3 0b100) n)
let space n = reserved (zero n)

(* uPD6121: a mark of 21 carrier periods is 552.6 us (~562.5 us); 342 are 9.0 ms. *)
let nec_bit b = branch b [ mark 21; space 192 (* 1683 us *) ] ~else_:[ mark 21; space 64 (* 561 us *) ]
let data_frame = [ mark 342; space 513 (* 4.5 ms *) ] @ List.map nec_bit (bits_lsb tx_data) @ [ mark 21 ]
let repeat_frame = [ mark 342; space 257 (* 2.25 ms *); mark 21 ]

(* 108 ms from the start of one frame to the next: a [stable] timer that
   restarts at each frame. *)
let start_timer = seq [ tx_timer := gnd; tx_timer := vdd ]
let period_over = stable tx_timer ~for_:(ms 108)

type tx_state = Tx_next | Tx_repeat | Tx_wait

let%transaction send_nec =
  [ machine Tx_next (function
      | Tx_next ->
          [ pop tx_cmd ~into:tx_word;
            tx_reps := tx_word.:[31, 24];
            tx_data :=
              ~:(tx_word.:[7, 0])
              @: tx_word.:[7, 0]
              @: mux2 tx_extended tx_word.:[23, 16] (~:(tx_word.:[15, 8]))
              @: tx_word.:[15, 8];
            start_timer;
            send ir data_frame;
            goto Tx_wait ]
      | Tx_repeat -> [ start_timer; send ir repeat_frame; tx_reps := tx_reps -:. 1; goto Tx_wait ]
      | Tx_wait -> [ wait period_over; branch (tx_reps ==:. 0) [ goto Tx_next ]; goto Tx_repeat ]) ]

let%process ir_tx = [ send_nec ]

(* ---------------- Receiver (active-low demodulator, e.g. TSOP38238) ---------------- *)

let%pin ir_in = input (* idle high; low during 38 kHz mark *)
let%param rx_extended = bits 1 (* 0 = check ~addr and ~cmd, 1 = check ~cmd only *)
let%to_host rx_events = bits 26 (* status(2), addr(16), cmd(8) *)
let%var rx_data = bits 32 and width = bits 20 and last_payload = bits 24 and has_last = bits 1 and in_frame = bits 1

type status = Frame | Repeat | Bad_inverse | Bad_timing

(* The data bits as pulses that start at the end of a mark: a space, then
   the next mark (the 32nd bit's mark is the stop mark). The level 1.5 T
   into a bit is the bit: still space (high) for a 1, the next mark (low)
   for a 0. *)
let nec =
  line ~rx:ir_in ~bit_order:Lsb_first
    (Timing.pulses
       ~zero:[ (high, ns 562_500); (low, ns 562_500) ]
       ~one:[ (high, ns 1_687_500); (low, ns 562_500) ]
       ~read:(ns 843_750) ())

(* Demodulator timing windows (TSOP38238 allows ~+/-200 us pulse-width
   distortion), in cycles of [width]:
     Leader mark (9.0 ms):    7.5 .. 10.5 ms   (450_000 ..)
     Repeat space (2.25 ms):  1.7 .. 3.0 ms    (102_000 .. 180_000)
     Data space (4.5 ms):     3.5 .. 5.5 ms    (210_000 ..)
     Stop mark (562.5 us):    300 .. 850 us    (18_000 ..)
     A space in the data:     at most 2.25 ms
   Repeat validity window: 150 ms from the previous valid frame or repeat. *)
let rx_addr_lo = rx_data.:[7, 0]
let rx_addr_hi = rx_data.:[15, 8]
let rx_cmd = rx_data.:[23, 16]
let rx_cmd_inv = rx_data.:[31, 24]
let rx_ok = (rx_extended |: (rx_addr_hi ==: ~:rx_addr_lo)) &: (rx_cmd_inv ==: ~:rx_cmd)
let rx_payload = mux2 rx_extended rx_addr_hi (zero 8) @: rx_addr_lo @: rx_cmd
let event status payload = push rx_events (code status ~width:2 @: payload)
let broken = in_frame &: stable (is ir_in high) ~for_:(us 2250)

type rx_state = Rx_idle | Leader | Data | Repeat_stop | Frame_err

let%transaction receive_nec =
  [ machine Rx_idle ~on:[ (broken, Frame_err) ] (function
      | Rx_idle ->
          [ wait (is ir_in high);
            wait (is ir_in low) ~timeout:(ms 150) ~else_:[ has_last := gnd; goto Rx_idle ];
            goto Leader ]
      | Leader ->
          [ wait (is ir_in high) ~elapsed:width ~timeout:(us 10_500) ~else_:[ goto Rx_idle ];
            branch (width <:. 450_000) [ goto Rx_idle ] (* short ambient noise pulse: ignore *);
            wait (is ir_in low) ~elapsed:width ~timeout:(us 5_500) ~else_:[ goto Frame_err ];
            branch (width <:. 102_000) [ goto Frame_err ];
            branch (width <:. 180_000) [ goto Repeat_stop ];
            branch (width <:. 210_000) [ goto Frame_err ] (* dead zone between 3.0 ms and 3.5 ms *);
            goto Data ]
      | Data (* in the first data mark *) ->
          [ in_frame := vdd;
            receive nec [ field rx_data ];
            in_frame := gnd;
            branch rx_ok [ last_payload := rx_payload; has_last := vdd; event Frame rx_payload ]
              ~else_:[ has_last := gnd; event Bad_inverse (rx_addr_hi @: rx_addr_lo @: rx_cmd) ];
            goto Rx_idle ]
      | Repeat_stop ->
          [ wait (is ir_in high) ~elapsed:width ~timeout:(us 850) ~else_:[ goto Frame_err ];
            branch (width <:. 18_000) [ goto Frame_err ];
            branch has_last [ event Repeat last_payload ] ~else_:[ event Bad_timing (zero 24) ];
            goto Rx_idle ]
      | Frame_err -> [ in_frame := gnd; has_last := gnd; event Bad_timing (zero 24); goto Rx_idle ]) ]

let%process ir_rx = [ receive_nec ]

let%program ir_nec_board =
  chip [ place ir_tx [ ir_out => uo 0 ]; place ir_rx [ ir_in => ui 0 ] ]
