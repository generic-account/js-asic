(* Philips RC-5 infrared remote control (as in the Philips/NXP RC-5 spec
   and SAA3010 data sheet), extended form (RC-5X command bit 6 = ~S2).

   Carrier 36 kHz (Fc/... 27.778 us period), 25..33 % duty.
   Bit time 1.778 ms = 64 carrier periods; Manchester, half-bit 889 us
   = 32 carrier periods. A logical 1 is a space then a burst (mark); a 0
   is a burst then a space. 14 bits, MSB first:
     S1 (=1) | S2 (= ~command bit 6) | T (toggle) | A4..A0 | C5..C0
   Frame repeat period while a key is held: 113.778 ms (4096 carrier
   periods / 64 bit times). The toggle bit flips on each new key press and
   stays the same on repeats.

   Transmitter: an active-high IR LED driver pin.
   Receiver: an active-low demodulator output (TSOP4836 style: low while a
   36 kHz burst is present). *)
open Protodsl.Proto

(* ---------------- Transmitter ---------------- *)

let%pin ir_out = output (* rests low: LED off *)
let%from_host tx_cmd = bits 20 (* repeats(8) addr(5) cmd(7) *)
let%var tx_word = bits 20 and tx_data = bits 14 and tx_reps = bits 8 and toggle = bits 1 and tx_timer = bits 1

(* WORKAROUND (no carrier on a line): the carrier is written as bits. A
   line of 556-cycle bits; one carrier period is 1 0 0 = 1668 cycles
   (35.97 kHz, 1/3 duty). A half-bit is 32 carrier periods = 96 such bits
   = 53376 cycles = 889.6 us (exactly 32 carrier periods, as the spec
   defines it). Manchester is then written by hand with a branch per bit:
   the line's own [Manchester] coding cannot be used because a burst is
   not a level. *)
let ir = line ~tx:ir_out ~idle:low (Timing.period (cycles 556))
let burst = reserved (repeat (of_int ~width:3 0b100) 32)
let space = reserved (zero 96)
let rc5_bit b = branch b [ space; burst ] ~else_:[ burst; space ]
let frame = List.map rc5_bit (bits_msb tx_data)

(* 113.778 ms frame to frame = 4096 carrier periods = 4096 * 1668 cycles *)
let start_timer = tx_timer := vdd
let period_over = stable tx_timer ~for_:(cycles 6_832_128)

type tx_state = Tx_next | Tx_send | Tx_wait

let%transaction send_rc5 =
  [ machine Tx_next (function
      | Tx_next ->
          [ pop tx_cmd ~into:tx_word;
            toggle := ~:toggle;
            tx_reps := tx_word.:[19, 12];
            (* S1 = 1, S2 = ~cmd6, T, addr(5), cmd(5..0) *)
            tx_data := vdd @: ~:(tx_word.:(6)) @: toggle @: tx_word.:[11, 7] @: tx_word.:[5, 0];
            goto Tx_send ]
      | Tx_send -> [ start_timer; send ir frame; goto Tx_wait ]
      | Tx_wait -> [ wait period_over; branch (tx_reps ==:. 0) [ goto Tx_next ]; tx_reps := tx_reps -:. 1; goto Tx_send ]) ]

let%process rc5_tx = [ send_rc5 ]

(* ---------------- Receiver ---------------- *)

let%pin ir_in = input (* demodulator: idle high, low during a burst *)
let%to_host rx_codes = bits 15 (* status(2) toggle(1) addr(5) cmd(7) *)
let%var rx_bits = bits 14 and has_last = bits 1 and last_t = bits 1

type status = Code | Repeat | Bad_frame

(* At the demodulator pin a logical 1 (space, burst) is high then low,
   which is the line coding's 0 (Manchester: 1 = low then high). So the
   line's bits are the complement of RC-5's. The first transition of a
   frame is S1's middle (the first burst starts there): the Manchester
   reader takes it as a middle. Bit period 1.778 ms = 106752 cycles (the
   transmitter's 64 * 1668); a demodulator's +/- 160 us width distortion
   moves middles less than the reader's 1/4 bit (444 us). *)
let rc5 = line ~rx:ir_in ~coding:Manchester (Timing.period (cycles 106_752))

let logical = ~:rx_bits
let s1 = logical.:(13)
let r_toggle = logical.:(11)
let r_addr = logical.:[10, 6]
let r_cmd = ~:(logical.:(12)) @: logical.:[5, 0]

(* GAP: inside a frame no level lasts more than a bit time (1.778 ms), so a
   frame cut short (signal lost) should end the receive. There is no way to
   say "no middle within 1.25 bit": a Manchester receive waits for its next
   middle forever, and a watchdog [stable (is ir_in high)] cannot be armed
   only after the receive's first transition (the receive itself waits in
   idle high). A truncated frame therefore merges with the next one's
   first bits (one bad code, then resynced by the 2.5 ms quiet wait). *)
let quiet = stable (is ir_in high) ~for_:(ms 100)

type rx_state = Rx_idle | Rx_frame | Rx_err | Rx_forget

let%transaction receive_rc5 =
  [ machine Rx_idle ~on:[ (quiet &: has_last, Rx_forget) ] (function
      | Rx_idle -> [ wait (stable (is ir_in high) ~for_:(us 2500)); goto Rx_frame ]
      | Rx_frame ->
          [ receive rc5 [ field rx_bits ];
            branch (~:s1) [ goto Rx_err ];
            (* a repeat: the same toggle as the frame before, within ~114 ms *)
            branch (has_last &: (last_t ==: r_toggle))
              [ push rx_codes (code Repeat ~width:2 @: r_toggle @: r_addr @: r_cmd) ]
              ~else_:[ push rx_codes (code Code ~width:2 @: r_toggle @: r_addr @: r_cmd) ];
            last_t := r_toggle;
            has_last := vdd;
            goto Rx_idle ]
      | Rx_err -> [ has_last := gnd; push rx_codes (code Bad_frame ~width:2 @: zero 13); goto Rx_idle ]
      | Rx_forget -> [ has_last := gnd; goto Rx_idle ]) ]

let%process rc5_rx = [ receive_rc5 ]

let%program rc5_board = chip [ place rc5_tx [ ir_out => uo 0 ]; place rc5_rx [ ir_in => ui 0 ] ]

let programs = [ ("rc5", rc5_board) ]
