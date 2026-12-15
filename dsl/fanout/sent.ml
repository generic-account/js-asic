(* SAE J2716 SENT (Single Edge Nibble Transmission) transmitter (APR2016).
   Single-wire unidirectional sensor interface, falling-edge to falling-edge
   pulses measured in clock ticks (Section 5.2.1: 3 us .. 90 us per tick):

     Sync (56 ticks) | Status (12..27) | Data 1..N (12..27 each, N = 1..6)
       | CRC4 (12..27) | [Pause (12..768 ticks for constant frame length)]

   Every pulse starts with 5 ticks LOW (Section 5.4.1: >= 4 ticks), then
   (duration - 5) ticks HIGH. Line idles HIGH between bursts.
   CRC4 (Section 5.4.2.4): poly x^4 + x^3 + x^2 + 1 (0x1D), seed 0x5, over
   Data nibbles only (not Status), with a trailing zero nibble in the
   2010/2016 recommended implementation (optional 2007 legacy mode). *)
open Protodsl.Proto

type error = Bad_config | Bad_pause

let%pin sent_tx = output
let%param tick_cycles = bits 16 (* 180..5400 at 60 MHz -> 3..90 us (J2716 5.2.1) *)
let%param num_nibbles = bits 3 (* 1..6 data nibbles (J2716 5.4.2.3) *)
let%param pause_en = bits 1 (* 1 = append pause pulse for fixed frame_ticks *)
let%param frame_ticks = bits 10 (* target total ticks when pause_en = 1, e.g. 284..1023 *)
let%param legacy_crc = bits 1 (* 0 = J2716 2010/2016 (+0 nibble), 1 = 2007 legacy *)

(* Host pushes one 28-bit word per frame: status(4), d0(4), d1(4), d2(4), d3(4), d4(4), d5(4).
   When num_nibbles < 6, the upper num_nibbles data nibbles are sent. *)
let%from_host tx_frames = bits 28
let%var frame = bits 28 and data_shift = bits 24
let%var cur_nib = bits 4 and crc = bits 4 and nib_idx = bits 3 and stage = bits 2
let%var used = bits 10 and pad = bits 10

(* GAP: No variable-bit-count pulse/repeat item on a [line] (nor multiplication
   for [hold (cycles_of (n *: tick_cycles))]). We model each tick as 1 bit on a
   [Timing.period (cycles_of tick_cycles)] line and rely on bit-grid continuation
   across 1-bit [send] loops to emit variable HIGH widths without jitter; all
   inter-send step paths stay <= 40 cycles (< 90 cycles half-tick at 3 us). *)
let sent = line ~tx:sent_tx (Timing.period (cycles_of tick_cycles))

(* GAP: The hardware [crc] unit only runs over wire bits inside [send]/[receive],
   so protocols whose wire symbols are not 1:1 with data bits (pulse-width nibbles
   here) cannot use it. We compute SAE J2716 5.4.2.4.1 CRC4 in the ALU via its
   16-entry lookup table (15 cycles for the 16-way 4-bit mux + 1 for XOR). *)
let crc4_table c =
  mux c (List.map (of_int ~width:4) [ 0; 13; 7; 10; 14; 3; 9; 4; 1; 12; 6; 11; 15; 2; 8; 5 ])

type state = Idle | Sync | Nibble | Pad | Next | Load_crc | After_crc | Pause | Pause_pad | Finish

let%transaction transmit =
  [ branch ((tick_cycles <:. 180) |: (tick_cycles >:. 5400)) [ fail Bad_config ];
    branch ((num_nibbles ==:. 0) |: (num_nibbles >:. 6)) [ fail Bad_config ];
    machine Idle (function
      | Idle ->
          [ (* GAP: [pop] is always a timed step, even when [has_data tx_frames] is
               already true, so popping the next 28-bit frame breaks the tick grid by
               at least 1 cycle (~0.5% of a 3 us tick; [stream] avoids this only for
               8-bit raw-bit FIFOs). *)
            pop tx_frames ~into:frame;
            data_shift := frame.:[23, 0];
            crc := of_int ~width:4 5 (* J2716 5.4.2.4 seed = 0x5 *);
            used := of_int ~width:10 56 (* sync pulse = 56 ticks *);
            nib_idx := zero 3;
            stage := zero 2;
            goto Sync ]
      | Sync ->
          [ send sent [ reserved (zero 5); reserved (ones 51) ] (* J2716 5.4.2.1: 56 ticks *);
            cur_nib := frame.:[27, 24] (* J2716 5.4.2.2: status & comm nibble *);
            used := used +:. 12 +: (zero 6 @: cur_nib);
            goto Nibble ]
      | Nibble ->
          [ send sent [ reserved (zero 5); reserved (ones 7) ] (* base 12 ticks: 5 low, 7 high *);
            branch (cur_nib <>:. 0) [ pad := zero 6 @: cur_nib; goto Pad ];
            goto Next ]
      | Pad ->
          [ send sent [ reserved vdd ];
            pad := pad -:. 1;
            branch (pad <>:. 0) [ goto Pad ];
            goto Next ]
      | Next ->
          [ branch (stage ==:. 1) [ goto After_crc ];
            branch (nib_idx ==: num_nibbles) [ goto Load_crc ];
            cur_nib := data_shift.:[23, 20];
            data_shift := data_shift.:[19, 0] @: zero 4;
            crc := crc4_table crc ^: cur_nib;
            used := used +:. 12 +: (zero 6 @: cur_nib);
            nib_idx := nib_idx +:. 1;
            goto Nibble ]
      | Load_crc ->
          [ branch (~:legacy_crc) [ crc := crc4_table crc ] (* J2716 2010/2016 trailing 0 nibble *);
            cur_nib := crc;
            used := used +:. 12 +: (zero 6 @: cur_nib);
            stage := of_int ~width:2 1;
            goto Nibble ]
      | After_crc ->
          [ branch (~:pause_en) [ goto Finish ];
            (* J2716 5.4.2.5: pause pulse must be 12..768 ticks. *)
            branch (frame_ticks <: (used +:. 12)) [ fail Bad_pause ];
            pad := frame_ticks -: used;
            branch (pad >:. 768) [ fail Bad_pause ];
            pad := pad -:. 5;
            goto Pause ]
      | Pause -> [ send sent [ reserved (zero 5) ]; goto Pause_pad ]
      | Pause_pad ->
          [ send sent [ reserved vdd ];
            pad := pad -:. 1;
            branch (pad <>:. 0) [ goto Pause_pad ];
            goto Finish ]
      | Finish ->
          [ branch (has_data tx_frames) [ goto Idle ];
            (* Terminate the final pulse's falling edge before idling HIGH. *)
            send sent [ reserved (zero 5) ];
            goto Idle ]) ]

let%process sent_transmitter = [ transmit ]

let%program sent_board = chip [ place sent_transmitter [ sent_tx => uo 0 ] ]
