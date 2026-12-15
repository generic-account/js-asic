(* Absolute encoder master: SSI and BiSS C (point-to-point, one slave),
   through RS-422 transceivers: MA (clock, from us) and SLO (data, from
   the encoder). Both idle high.

   SSI (Stegmann; as in encoder data sheets): the first MA fall latches
   the position; the encoder puts out a bit on each MA rise, MSB first,
   and we read on each fall. After the LSB, SLO is low until the encoder's
   monoflop time t_m (about 20 us) has passed with MA high; SLO high again
   means ready.

     MA   ‾‾‾\_/‾\_/‾\_/‾ ... \_/‾\_/‾‾‾‾‾‾‾‾‾‾‾‾‾‾‾‾‾‾‾
     SLO  ‾‾‾‾‾‾‾| MSB | ... | LSB | 0 _____ t_m ____/‾‾‾‾‾

   BiSS C (iC-Haus, "BiSS C protocol description"): the slave answers the
   second MA rise with Ack (SLO low) for as long as it needs, then Start
   (1) and CDS (its control bit), then the single-cycle data: position,
   nE and nW (error and warning, low = set) and CRC6 (x^6 + x + 1, sent
   inverted). Then SLO stays low for the BiSS timeout, and goes high when
   the slave is ready for the next frame.

     SLO  ‾‾‾‾‾‾\__Ack__/ S | CDS | position | nE | nW | ~CRC6 |___timeout___/‾‾‾

   A clocked line's clock idles low and is read on the rise, so the engine
   drives MA inverted: the program inverts the pin (see [encoder_board]).
   The engine's rise is then an MA fall, where we read. *)
open Protodsl.Proto

(* GAP: Timing.clocked has no clock polarity; MA idles high, and it is
   read on the fall. The program's [custom] share inverts the pin, which
   works because the engine is the pin's only driver. A [~idle:high] on
   [Timing.clocked] (SPI CPOL = 1 too) would say it where it belongs. *)

type error = Busy | No_encoder | No_start | Crc_error | Encoder_error | No_timeout

let%pin ma = output
let%pin slo = input

(* MA = 60 MHz / (2 x ma_half): 100 kHz .. 2 MHz for SSI (ma_half 300..15),
   up to about 5 MHz for BiSS over a short cable. *)
let%param ma_half = bits 9

let encoder = line ~rx:slo (Timing.clocked ma ~t_low:(cycles_of ma_half) ~t_high:(cycles_of ma_half) ~t_hold:(cycles 1))

(* GAP: no line delay compensation. Data comes back a cable's round trip
   after the MA rise that sent it, and we read at the next MA fall, half a
   bit later: cable plus transceivers must stay under half an MA period
   (less 2 cycles for our synchroniser). BiSS masters at 10 MHz measure
   the delay (from the MA edge to the Ack's fall) and read that much later;
   a line has no run-time sample delay to do that. *)

(* GAP: the width of a position is fixed when the program is built (a
   field is as wide as its var; ~bytes counts whole bytes only). Encoders
   differ (13, 17, 25, 32 bits ...), so this is set here, not by the host. *)
let%result position = bits 25
let%result warning = bits 1

let%param gray = bits 1 (* SSI: the encoder sends Gray code *)

(* Gray to binary: each bit is the XOR of itself and all bits above it. *)
let from_gray =
  branch gray
    [ position := position ^: srl position 1;
      position := position ^: srl position 2;
      position := position ^: srl position 4;
      position := position ^: srl position 8;
      position := position ^: srl position 16 ]

(* The encoder is ready (SSI: t_m over; BiSS: timeout over). *)
let ready ~bad = wait (is slo high) ~timeout:(us 100) ~else_:[ bad Busy ]

(* ---------------- SSI ---------------- *)

(* We read at the first fall too: SLO is still high there (ready); a
   line left open reads high throughout (RS-422 fail-safe), which the
   0 after the LSB catches. *)
let%transaction read_ssi =
  [ ready ~bad:fail;
    receive encoder
      [ expect vdd ~else_:[ fail Busy ]; field position; expect gnd ~else_:[ fail No_encoder ] ];
    from_gray ]

(* ---------------- BiSS C ---------------- *)

let%param max_ack = bits 8 (* MA periods to wait for Start: line delay and the slave's processing *)
let%var bit = bits 1 and acked = bits 1 and waited = bits 8
let%var cds = bits 1 and n_error = bits 1 and n_warning = bits 1 and crc_ok = bits 1

type biss = Request | Ack | Frame | Done

(* [bad e] ends the frame on error [e]; [deliver] runs after a good one.
   Both must jump or end the machine. *)
(* GAP: the Ack / Start search is a loop of 1-bit receives (a [~hunt] for
   01 would have no limit: if the slave never answers, MA runs forever).
   Each pass stretches MA by about 8 cycles. *)
let biss_frame ~bad ~deliver =
  machine Request (function
    | Request -> [ ready ~bad; acked := gnd; waited := zero 8; goto Ack ]
    | Ack ->
        [ receive encoder [ field bit ];
          branch (bit &: acked) [ goto Frame ] (* Start *);
          acked := acked |: ~:bit;
          waited := waited +:. 1;
          branch (waited ==: max_ack) [ bad No_start ];
          goto Ack ]
    | Frame ->
        [ receive encoder
            [ field cds; crc ~width:6 ~poly:0x03 ~xor_out:0x3F ~ok:crc_ok [ field position; field n_error; field n_warning ] ];
          branch (~:crc_ok) [ bad Crc_error ];
          branch (~:n_error) [ bad Encoder_error ];
          warning := ~:n_warning;
          (* the slave's timeout: SLO low, then high *)
          wait (is slo high) ~timeout:(us 100) ~else_:[ bad No_timeout ];
          goto Done ]
    | Done -> deliver)

(* CDM, the master's control bit, is MA's level during the timeout,
   inverted: MA stays high here, so CDM is always 0 and the register
   channel (CDS / CDM over many frames) is not used. *)
let%transaction read_biss = [ biss_frame ~bad:fail ~deliver:[] ]

(* ---------------- Polling ---------------- *)

(* A frame every [interval] cycles (a servo's sample rate), each pushed
   as error code (3 bits, 0 = good), warning, position. Errors do not stop
   it. The interval counts from the end of one frame to the start of the
   next. *)
let%param interval = bits 16
let%to_host samples = bits 29 ~depth:32

let code = function Busy -> 1 | No_encoder -> 2 | No_start -> 3 | Crc_error -> 4 | Encoder_error -> 5 | No_timeout -> 6

let report e = seq [ push samples (of_int ~width:3 (code e) @: gnd @: zero 25); hold (cycles_of interval); goto Request ]

(* GAP: no repeat at a fixed rate. [hold] after each frame gives a period
   of interval plus the frame's own (varying) length; a steady sample rate
   needs a timer that runs across the frame. *)
let%transaction poll_biss =
  [ biss_frame ~bad:report ~deliver:[ push samples (zero 3 @: warning @: position); hold (cycles_of interval); goto Request ] ]

let%process encoder_master = [ read_ssi; read_biss; poll_biss ]

(* MA on uo 0, inverted on its way out; SLO on ui 0. *)
let master = place encoder_master [ ma => uo 0; slo => ui 0 ]

let%program encoder_board = chip ~share:[ (uo 0, custom (fun d -> { value = ~:((d master).value); enable = vdd })) ] [ master ]
