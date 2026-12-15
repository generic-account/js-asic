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

(* GAP: No dual-rail / multi-pin [line] reception: [line] takes one [~rx] pin,
   whereas Wiegand self-clocks bits across two separate active-low lines (d0, d1).
   We decode bit-by-bit in a [machine], which also prevents using [crc] for the
   two 13-bit parities and forces chained [wait ~timeout] states for pulse-width
   validation (same missing timer-capture primitive as IR NEC). *)

let%pin d0 = input and d1 = input (* reading externally pulled-up open-collector lines *)

(* status(3), bit_cnt(5), facility(8), card(16):
   0 = ok, 1 = parity_err, 2 = short_frame, 3 = long_frame, 4 = pulse_err, 5 = line_fault *)
let%to_host rx_cards = bits 32
let%var frame = bits 26 and bit_cnt = bits 5 and cur_bit = bits 1
let%var p_even = bits 1 and p_odd = bits 1

let t_pw_min = us 15 (* SIA AC-01 min 20 us, with margin *)
let t_pw_span = us 135 (* 15 + 135 = 150 us; SIA max 100 us, with margin *)
let t_gap_min = us 100 (* SIA min T_pi 200 us minus max 100 us pulse *)
let t_frame_end = ms 25 (* > SIA max T_pi 20 ms *)

(* Watched conditions (each <= 4 inputs, 1 stable timer total): *)
let both_low = is d0 low &: is d1 low
let any_low = is d0 low |: is d1 low
let bus_idle = stable (is d0 high &: is d1 high) ~for_:t_frame_end
let pulse_ended = (~:cur_bit &: is d0 high) |: (cur_bit &: is d1 high)

let report code = push rx_cards (of_int ~width:3 code @: bit_cnt @: frame.:[24, 1])

type state =
  | Start
  | Idle
  | Sample_line
  | Pulse_min
  | Pulse_max
  | Record
  | Gap_min
  | Wait_next
  | Frame_done
  | Long_frame
  | Pulse_err
  | Line_fault
  | Resync

let%transaction read_cards =
  [ machine Start ~on:[ (both_low, Line_fault) ] (function
      | Start ->
          [ (* [~on] only triggers on 0 -> 1, so check for a bus already shorted at start. *)
            branch both_low [ goto Line_fault ];
            wait bus_idle;
            goto Idle ]
      | Idle ->
          [ frame := zero 26;
            bit_cnt := zero 5;
            p_even := gnd;
            p_odd := gnd;
            wait any_low;
            goto Sample_line ]
      | Sample_line ->
          [ branch both_low [ goto Line_fault ] (* simultaneous d0/d1 fall *);
            branch (is d0 low) [ cur_bit := gnd ] ~else_:[ cur_bit := vdd ];
            goto Pulse_min ]
      | Pulse_min ->
          [ wait pulse_ended ~timeout:t_pw_min ~else_:[ goto Pulse_max ];
            goto Pulse_err (* glitch: pulse shorter than t_pw_min *) ]
      | Pulse_max ->
          [ wait pulse_ended ~timeout:t_pw_span ~else_:[ goto Pulse_err ];
            goto Record ]
      | Record ->
          [ frame := frame.:[24, 0] @: cur_bit;
            branch (bit_cnt <:. 13) [ p_even := p_even ^: cur_bit ] ~else_:[ p_odd := p_odd ^: cur_bit ];
            bit_cnt := bit_cnt +:. 1;
            goto Gap_min ]
      | Gap_min ->
          [ wait any_low ~timeout:t_gap_min ~else_:[ goto Wait_next ];
            goto Pulse_err (* inter-pulse high gap too short *) ]
      | Wait_next ->
          [ wait any_low ~timeout:t_frame_end ~else_:[ goto Frame_done ];
            branch (bit_cnt ==:. 26) [ goto Long_frame ];
            goto Sample_line ]
      | Frame_done ->
          [ branch (bit_cnt <>:. 26) [ report 2; goto Idle ];
            branch (p_even |: ~:p_odd) [ report 1; goto Idle ];
            report 0;
            goto Idle ]
      | Long_frame -> [ report 3; goto Resync ]
      | Pulse_err -> [ report 4; goto Resync ]
      | Line_fault -> [ report 5; goto Resync ]
      | Resync -> [ wait bus_idle; goto Idle ]) ]

let%process wiegand_reader = [ read_cards ]

let%program wiegand_board = chip [ place wiegand_reader [ d0 => ui 0; d1 => ui 1 ] ]
