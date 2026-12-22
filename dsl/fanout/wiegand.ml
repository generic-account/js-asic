(* Wiegand 26-bit reader (SIA AC-01-1996.10 / HID H10301).
   Two externally pulled-up open-collector data lines, DATA0 (d0) and DATA1 (d1):
   both idle HIGH; a LOW pulse on d0 is bit '0', on d1 is bit '1'; both LOW at
   the same time is a line fault / short / tamper.

   Timing (SIA AC-01):
     Pulse width T_pw:         20..100 us (nominal 50 us; accepted 15..150 us)
     Inter-pulse interval T_pi: 200 us..20 ms (nominal 2 ms; min high gap 100 us)
     End-of-frame quiet:       > 25 ms with both lines high

   26-bit H10301 frame (MSB first):
     P_even(1) | Facility(8) | Card(16) | P_odd(1)
     P_even: even parity over bits 0..12 (leading parity + facility + card[15:12])
     P_odd:  odd parity over bits 13..25 (card[11:0] + trailing parity) *)
open Protodsl.Proto

(* GAP: a [line] has one rx pin (or [lanes], every pin a bit each bit
   time); Wiegand sends each bit as a pulse on one of two pins. So the
   bits are taken one by one in steps, and the parities are kept by hand
   ([crc] puts its check after the items; P_even comes first anyway).
   Smallest fix: a dual-rail coding on [lanes [ d1; d0 ]] (a bit is a low
   pulse on the lane of its value), read with [Timing.pulses]-style
   start detection; then [receive] with [field]s and a [stream ~until] on
   the 25 ms quiet. *)

let%pin d0 = input and d1 = input

(* status(3), bit count(5), facility(8), card(16) *)
type status = Good | Bad_parity | Short_frame | Long_frame | Bad_pulse | Line_fault

let%to_host rx_cards = bits 32
let%var frame = bits 26 and count = bits 5 and bit = bits 1
let%var p_even = bits 1 and p_odd = bits 1
let%var elapsed = bits 14 (* cycles, 60 per us; all 1s if longer *)

let both_low = is d0 low &: is d1 low
let any_low = is d0 low |: is d1 low
let quiet = stable (is d0 high &: is d1 high) ~for_:(ms 25) (* end of frame *)
let pulse_ended = (~:bit &: is d0 high) |: (bit &: is d1 high)

let report status = push rx_cards (code status ~width:3 @: count @: frame.:[24, 1])

type state = Resync | Idle | Pulse | Gap | Done | Fault

let%transaction read_cards =
  [ machine Resync ~on:[ (both_low, Fault) ] (function
      | Resync -> [ wait quiet; goto Idle ]
      | Idle ->
          [ frame := zero 26;
            count := zero 5;
            p_even := gnd;
            p_odd := gnd;
            wait any_low;
            goto Pulse ]
      | Pulse (* 15..150 us low *) ->
          [ bit := is d1 low;
            wait pulse_ended ~timeout:(us 150) ~elapsed ~else_:[ report Bad_pulse; goto Resync ];
            branch (elapsed <:. 900) [ report Bad_pulse; goto Resync ];
            frame := frame.:[24, 0] @: bit;
            branch (count <:. 13) [ p_even := p_even ^: bit ] ~else_:[ p_odd := p_odd ^: bit ];
            count := count +:. 1;
            goto Gap ]
      | Gap (* at least 100 us high; 25 ms ends the frame *) ->
          [ wait any_low ~timeout:(ms 25) ~elapsed ~else_:[ goto Done ];
            branch (elapsed <:. 6000) [ report Bad_pulse; goto Resync ];
            branch (count ==:. 26) [ report Long_frame; goto Resync ];
            goto Pulse ]
      | Done ->
          [ branch (count <>:. 26) [ report Short_frame; goto Idle ];
            branch (p_even |: ~:p_odd) [ report Bad_parity; goto Idle ];
            report Good;
            goto Idle ]
      | Fault -> [ report Line_fault; goto Resync ]) ]

let%process wiegand_reader = [ read_cards ]

let%program wiegand_board = chip [ place wiegand_reader [ d0 => ui 0; d1 => ui 1 ] ]
