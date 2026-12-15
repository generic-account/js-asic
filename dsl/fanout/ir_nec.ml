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
let%var tx_word = bits 32 and tx_shift = bits 32 and tx_bits = bits 6 and tx_reps = bits 8
let%var carrier_n = bits 9 and rem_cycles = bits 24

(* GAP: No carrier modulation (OOK / PWM) on pins or lines, and no variable-length
   pulse-distance coding in [line]. We bit-bang the 38 kHz 1/3-duty carrier with a
   cycle-counted [machine] loop (an alternative using a second engine + [custom]
   share AND-gate burns an extra engine and still lacks phase sync, risking sliver
   pulses). Also, [line ~tx] on an [output] pin hardcodes idle HIGH, which cannot
   drive an active-high IR LED directly. *)

(* 38 kHz at 60 MHz: 1579 cycles/period = 37.999 kHz, 1/3 duty (526 high, 1053 low).
   Loop timing:
     high = hold 525 + drive low (1) = 526 cycles;
     low  = hold 1047 + dec (2) + branch+goto (3) + drive high (1) = 1053 cycles. *)
type burst_state = Burst

let mark n =
  seq
    [ carrier_n := of_int ~width:9 n;
      machine Burst (function
        | Burst ->
            [ drive ir_out high;
              hold (cycles 525);
              drive ir_out low;
              hold (cycles 1047);
              carrier_n := carrier_n -:. 1;
              branch (carrier_n <>:. 0) [ goto Burst ] ]) ]

(* uPD6121 burst counts: 342 cycles = 9.000 ms, 21 cycles = 552.7 us (~562.5 us). *)
let leader_burst = 342
let bit_burst = 21
let frame_period_cycles = 6_480_000 (* 108 ms at 60 MHz *)
let leader_cycles = (leader_burst * 1579) + 270_000 (* 9.0 ms mark + 4.5 ms space *)
let burst_cycles = bit_burst * 1579
let bit0_cycles = burst_cycles + 33_750 (* + 562.5 us space *)
let bit1_cycles = burst_cycles + 101_250 (* + 1687.5 us space *)
let repeat_idle_cycles = frame_period_cycles - (leader_burst * 1579) - 135_000 - burst_cycles

type tx_state = Tx_idle | Tx_bits | Tx_repeat

let%transaction send_nec =
  [ machine Tx_idle (function
      | Tx_idle ->
          [ pop tx_cmd ~into:tx_word;
            tx_reps := tx_word.:[31, 24];
            tx_shift :=
              ~:(tx_word.:[7, 0])
              @: tx_word.:[7, 0]
              @: mux2 tx_extended tx_word.:[23, 16] (~:(tx_word.:[15, 8]))
              @: tx_word.:[15, 8];
            tx_bits := zero 6;
            mark leader_burst;
            hold (ns 4_500_000);
            rem_cycles := of_int ~width:24 (frame_period_cycles - leader_cycles);
            goto Tx_bits ]
      | Tx_bits ->
          [ mark bit_burst;
            branch (lsb tx_shift)
              [ hold (ns 1_687_500); rem_cycles := rem_cycles -:. bit1_cycles ]
              ~else_:[ hold (ns 562_500); rem_cycles := rem_cycles -:. bit0_cycles ];
            tx_shift := gnd @: tx_shift.:[31, 1];
            tx_bits := tx_bits +:. 1;
            branch (tx_bits <>:. 32) [ goto Tx_bits ];
            mark bit_burst (* trailing stop burst *);
            rem_cycles := rem_cycles -:. burst_cycles;
            hold (cycles_of rem_cycles);
            branch (tx_reps <>:. 0) [ goto Tx_repeat ];
            goto Tx_idle ]
      | Tx_repeat ->
          [ mark leader_burst;
            hold (ns 2_250_000);
            mark bit_burst;
            hold (cycles repeat_idle_cycles);
            tx_reps := tx_reps -:. 1;
            branch (tx_reps <>:. 0) [ goto Tx_repeat ];
            goto Tx_idle ]) ]

let%process ir_tx = [ send_nec ]

(* ---------------- Receiver (active-low demodulator, e.g. TSOP38238) ---------------- *)

let%pin ir_in = input (* idle high; low during 38 kHz mark *)
let%param rx_extended = bits 1 (* 0 = check ~addr and ~cmd, 1 = check ~cmd only *)
let%to_host rx_events = bits 26 (* status(2), addr(16), cmd(8); 0=ok 1=repeat 2=bad_inv 3=frame_err *)
let%var rx_shift = bits 32 and rx_bits = bits 6 and last_payload = bits 24 and has_last = bits 1

(* GAP: No timer-capture / pulse-width measurement primitive (measuring elapsed cycles
   until an edge into a register). Each pulse-width acceptance window is split into
   chained [wait ~timeout ~else_] states testing the pin level (testing [rises]/[falls]
   across states would risk losing an edge during the 1-cycle [goto]). *)

(* Demodulator timing windows (TSOP38238 allows ~+/-200 us pulse-width distortion):
   Leader mark (9.0 ms):    7.5 .. 10.5 ms
   Repeat space (2.25 ms):  1.7 .. 3.0 ms
   Data space (4.5 ms):     3.5 .. 5.5 ms
   Bit / stop mark (562.5): 300 .. 850 us
   '0' space (562.5 us):    300 .. 1125 us
   '1' space (1687.5 us):  1125 .. 2250 us
   Repeat validity window:  150 ms from previous valid frame or repeat *)
type rx_state =
  | Rx_sync
  | Rx_idle
  | Rx_idle_repeat
  | Leader_mark_min
  | Leader_mark_max
  | Leader_space_min
  | Leader_space_rep
  | Leader_space_gap
  | Leader_space_data
  | Bit_mark_min
  | Bit_mark_max
  | Bit_space_min
  | Bit_space_zero
  | Bit_space_one
  | Check_frame
  | Repeat_stop_min
  | Repeat_stop_max
  | Frame_err

let rx_addr_lo = rx_shift.:[7, 0]
let rx_addr_hi = rx_shift.:[15, 8]
let rx_cmd = rx_shift.:[23, 16]
let rx_cmd_inv = rx_shift.:[31, 24]
let rx_addr_ok = rx_extended |: (rx_addr_hi ==: ~:rx_addr_lo)
let rx_cmd_ok = rx_cmd_inv ==: ~:rx_cmd
let rx_good_payload = mux2 rx_extended rx_addr_hi (zero 8) @: rx_addr_lo @: rx_cmd

let%transaction receive_nec =
  [ machine Rx_sync (function
      | Rx_sync ->
          [ wait (is ir_in high);
            branch has_last [ goto Rx_idle_repeat ];
            goto Rx_idle ]
      | Rx_idle -> [ wait (falls ir_in); goto Leader_mark_min ]
      | Rx_idle_repeat ->
          [ wait (falls ir_in) ~timeout:(ms 150) ~else_:[ has_last := gnd; goto Rx_idle ];
            goto Leader_mark_min ]
      | Leader_mark_min ->
          [ wait (is ir_in high) ~timeout:(us 7500) ~else_:[ goto Leader_mark_max ];
            goto Rx_sync (* short ambient noise pulse: ignore *) ]
      | Leader_mark_max ->
          [ wait (is ir_in high) ~timeout:(us 3000) ~else_:[ goto Rx_sync ];
            goto Leader_space_min ]
      | Leader_space_min ->
          [ wait (is ir_in low) ~timeout:(us 1700) ~else_:[ goto Leader_space_rep ];
            goto Frame_err ]
      | Leader_space_rep ->
          [ wait (is ir_in low) ~timeout:(us 1300) ~else_:[ goto Leader_space_gap ];
            goto Repeat_stop_min ]
      | Leader_space_gap ->
          [ wait (is ir_in low) ~timeout:(us 500) ~else_:[ goto Leader_space_data ];
            goto Frame_err (* dead zone between 3.0 ms and 3.5 ms *) ]
      | Leader_space_data ->
          [ wait (is ir_in low) ~timeout:(us 2000) ~else_:[ goto Frame_err ];
            rx_shift := zero 32;
            rx_bits := zero 6;
            goto Bit_mark_min ]
      | Bit_mark_min ->
          [ wait (is ir_in high) ~timeout:(us 300) ~else_:[ goto Bit_mark_max ];
            goto Frame_err ]
      | Bit_mark_max ->
          [ wait (is ir_in high) ~timeout:(us 550) ~else_:[ goto Frame_err ];
            branch (rx_bits ==:. 32) [ goto Check_frame ] (* trailing stop burst *);
            goto Bit_space_min ]
      | Bit_space_min ->
          [ wait (is ir_in low) ~timeout:(us 300) ~else_:[ goto Bit_space_zero ];
            goto Frame_err ]
      | Bit_space_zero ->
          [ wait (is ir_in low) ~timeout:(us 825) ~else_:[ goto Bit_space_one ];
            rx_shift := gnd @: rx_shift.:[31, 1];
            rx_bits := rx_bits +:. 1;
            goto Bit_mark_min ]
      | Bit_space_one ->
          [ wait (is ir_in low) ~timeout:(us 1125) ~else_:[ goto Frame_err ];
            rx_shift := vdd @: rx_shift.:[31, 1];
            rx_bits := rx_bits +:. 1;
            goto Bit_mark_min ]
      | Check_frame ->
          [ branch (rx_addr_ok &: rx_cmd_ok)
              [ last_payload := rx_good_payload;
                has_last := vdd;
                push rx_events (of_int ~width:2 0 @: rx_good_payload) ]
              ~else_:
                [ has_last := gnd;
                  push rx_events (of_int ~width:2 2 @: (rx_addr_hi @: rx_addr_lo @: rx_cmd)) ];
            goto Rx_sync ]
      | Repeat_stop_min ->
          [ wait (is ir_in high) ~timeout:(us 300) ~else_:[ goto Repeat_stop_max ];
            goto Frame_err ]
      | Repeat_stop_max ->
          [ wait (is ir_in high) ~timeout:(us 550) ~else_:[ goto Frame_err ];
            branch has_last
              [ push rx_events (of_int ~width:2 1 @: last_payload) ]
              ~else_:[ push rx_events (of_int ~width:2 3 @: zero 24) ];
            goto Rx_sync ]
      | Frame_err ->
          [ has_last := gnd;
            push rx_events (of_int ~width:2 3 @: zero 24);
            goto Rx_sync ]) ]

let%process ir_rx = [ receive_nec ]

let%program ir_nec_board =
  chip [ place ir_tx [ ir_out => uo 0 ]; place ir_rx [ ir_in => ui 0 ] ]
