(* ARINC 429 (ARINC Specification 429 Part 1), high speed 100 kbit/s (low
   speed 12.5 kbit/s: SPEED=low).

     word = 32 bits, bit 1 first:
       1-8   label, its MSB first (the label goes "reversed")
       9-10  SDI, 11-29 data, 30-31 SSM (these LSB first)
       32    parity: odd over the 32 bits
     at least 4 bit times of NULL between words.
   Bipolar return to zero: each bit is HI (1) or LO (0) for the first half
   and NULL for the second. A line driver/receiver pair (HI-8585 / HI-8588
   style) turns it into two logic signals: [a] high for HI, [b] high for
   LO, both low for NULL.

   Host word (both ways): bits 30..8 = ARINC bits 31..9, bits 7..0 = the
   label in its usual (octal) order; the chip reverses the label and adds
   or checks the parity. RX also pushes parity_ok in bit 31.

   TX: both pins move together, so they are one [lanes [a; b]] line at half
   a bit: per ARINC bit two bit times, (a, b) = (b, ~b) then (0, 0); each
   bit is a 4-bit sent item. The parity is worked out in software (no crc
   on lanes for a 1-bit width over 2 lanes).
   RX WORKAROUND: no frame item reads RZ bipolar (two pins, a level per
   pin, the bit clock in the pulses), so the receiver is a software bit
   loop: wait for a rise on a or b, take a, check exactly one of a, b is
   high; a bit that does not come within 1.5 bit times ends the word.
   That also resyncs every bit, as ARINC's +-1 % (high) / 12-14.5 kbit/s
   (low) rates need. *)
open Protodsl.Proto

let low_speed = Sys.getenv_opt "SPEED" = Some "low"
let half = if low_speed then us 40 else us 5

let%pin a = output and b = output
let%pin rx_a = input and rx_b = input

let arinc = line ~tx:(lanes [ a; b ]) ~idle:low (Timing.period ~sample:(cycles 1) half)

(* ---------------- Transmitter ---------------- *)

let%from_host tx_words = bits 31
let%var w = bits 31 and x16 = bits 16 and x8 = bits 8 and x4 = bits 4 and par = bits 1

(* one ARINC bit as two lane bit times: (bit, ~bit) then NULL *)
let arinc_bit v = field (mux2 v (of_int ~width:4 0b1000) (of_int ~width:4 0b0100))

(* wire order: label bits 7..0, then bits 8..30, then the parity *)
let word = List.init 8 (fun i -> arinc_bit (select w (7 - i) (7 - i))) @ List.init 23 (fun i -> arinc_bit (select w (8 + i) (8 + i))) @ [ arinc_bit par ]

let%transaction transmit =
  [ forever
      [ pop tx_words ~into:w;
        (* odd parity over the 31 bits and itself *)
        x16 := (gnd @: w.:[30, 16]) ^: w.:[15, 0];
        x8 := x16.:[15, 8] ^: x16.:[7, 0];
        x4 := x8.:[7, 4] ^: x8.:[3, 0];
        par := ~:(x4.:[3, 3] ^: x4.:[2, 2] ^: x4.:[1, 1] ^: x4.:[0, 0]);
        send arinc word;
        (* the send ends in bit 32's NULL half; then 4 more bit times of NULL *)
        hold (if low_speed then us 320 else us 40) ] ]

let%process arinc_tx = [ transmit ]

(* ---------------- Receiver ---------------- *)

let%to_host rx_words = bits 32 (* parity ok, ARINC 31..9, label *)
let%to_host rx_errors = bits 2 (* 1: a bit with both or neither pin high; 2: a short word *)
let%var r = bits 32 and k = bits 6 and y16 = bits 16 and y8 = bits 8 and y4 = bits 4 and ok = bits 1

let bit_time = if low_speed then us 80 else us 10
let null_gap = stable (is rx_a low &: is rx_b low) ~for_:(if low_speed then us 160 else us 20)
let pulse_rise = rises rx_a |: rises rx_b

type st = Gap | First | Bit | Done

let%transaction receive_words =
  [ machine Gap (function
      | Gap -> [ wait null_gap; goto First ]
      | First -> [ wait pulse_rise; k := zero 6; goto Bit ]
      | Bit ->
          [ (* the pulse rose: a HI on a or a LO on b, not both *)
            branch (is rx_a high ==: is rx_b high) [ push rx_errors (of_int ~width:2 1); goto Gap ];
            r := (is rx_a high) @: r.:[31, 1];
            k := k +:. 1;
            branch (k ==:. 32) [ goto Done ];
            wait pulse_rise ~timeout:(if low_speed then us 120 else us 15) ~else_:[ push rx_errors (of_int ~width:2 2); goto Gap ];
            goto Bit ]
      | Done ->
          [ (* r.[0] is bit 1 (label MSB), r.[31] the parity *)
            y16 := r.:[31, 16] ^: r.:[15, 0];
            y8 := y16.:[15, 8] ^: y16.:[7, 0];
            y4 := y8.:[7, 4] ^: y8.:[3, 0];
            ok := y4.:[3, 3] ^: y4.:[2, 2] ^: y4.:[1, 1] ^: y4.:[0, 0];
            push rx_words (ok @: r.:[30, 8] @: concat_msb (List.init 8 (fun i -> select r i i)));
            goto Gap ]) ]

let%process arinc_rx = [ receive_words ]

let%program arinc_board = chip [ place arinc_tx [ a => uo 0; b => uo 1 ]; place arinc_rx [ rx_a => ui 0; rx_b => ui 1 ] ]
let programs = [ ("arinc429", arinc_board) ]
