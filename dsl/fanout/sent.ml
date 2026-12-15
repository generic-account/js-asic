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
let%var frame = bits 28 and crc = bits 4 and used = bits 10 and pad = bits 10

(* GAP: pulses has two symbols, and a SENT pulse has 16 lengths. A tick is
   a bit here, and a pulse with value v is 5 low ticks, 7 high ones and
   then v more: a run-time [skip], where the line idles high. *)
let sent = line ~tx:sent_tx (Timing.period (cycles_of ~min:(us 3) tick_cycles))
let pulse v = [ reserved (zero 5); reserved (ones 7); skip v ]

(* GAP: the CRC unit only sees wire bits, and these are ticks. J2716
   5.4.2.4.1's 16-entry table, in the ALU (15 cycles for the mux). *)
let crc4_table c =
  mux c (List.map (of_int ~width:4) [ 0; 13; 7; 10; 14; 3; 9; 4; 1; 12; 6; 11; 15; 2; 8; 5 ])

(* Each pulse is its own send, so the CRC and the frame length can be
   worked out between them; the steps between take no time, so the ticks
   keep one grid. *)
let nibble v = seq [ used := used +:. 12 +: uresize v 10; send sent (pulse v) ]
let data k v = branch (num_nibbles >:. k) [ crc := crc4_table crc ^: v; nibble v ]

let%transaction transmit =
  [ branch ((tick_cycles <:. 180) |: (tick_cycles >:. 5400)) [ fail Bad_config ];
    branch ((num_nibbles ==:. 0) |: (num_nibbles >:. 6)) [ fail Bad_config ];
    forever
      [ pop tx_frames ~into:frame;
        crc := of_int ~width:4 5 (* J2716 5.4.2.4 seed = 0x5 *);
        used := of_int ~width:10 56;
        send sent [ reserved (zero 5); reserved (ones 51) ] (* J2716 5.4.2.1: sync, 56 ticks *);
        nibble frame.:[27, 24] (* J2716 5.4.2.2: status & comm nibble *);
        data 0 frame.:[23, 20];
        data 1 frame.:[19, 16];
        data 2 frame.:[15, 12];
        data 3 frame.:[11, 8];
        data 4 frame.:[7, 4];
        data 5 frame.:[3, 0];
        branch (~:legacy_crc) [ crc := crc4_table crc ] (* J2716 2010/2016 trailing 0 nibble *);
        nibble crc;
        (* J2716 5.4.2.5: pause pulse must be 12..768 ticks. *)
        branch pause_en
          [ branch (frame_ticks <: (used +:. 12)) [ fail Bad_pause ];
            pad := frame_ticks -: used;
            branch (pad >:. 768) [ fail Bad_pause ];
            send sent [ reserved (zero 5); skip (pad -:. 5) ] ];
        (* No next frame yet: end the last pulse with a falling edge, then idle high. *)
        branch (~:(has_data tx_frames)) [ send sent [ reserved (zero 5) ] ] ] ]

let%process sent_transmitter = [ transmit ]

let%program sent_board = chip [ place sent_transmitter [ sent_tx => uo 0 ] ]
