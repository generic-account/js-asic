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

   MA idles high. We sample SLO on each falling edge. *)
open Protodsl.Proto

type error = Busy | No_encoder | No_start | Crc_error | Encoder_error | No_timeout

let%pin ma = output
let%pin slo = input

(* MA = 60 MHz / (2 x ma_half): 100 kHz .. 2 MHz for SSI (ma_half 300..15),
   up to about 5 MHz for BiSS over a short cable. *)
let%param ma_half = bits 9

let half = cycles_of ~min:(cycles 6) ma_half
let encoder =
  line ~rx:slo
    (Timing.clocked ma ~idle:high ~t_low:half ~t_high:half ~t_hold:(cycles 1))

(* GAP: no line delay compensation. Data comes back a cable's round trip
   after the MA rise that sent it, and we read at the next MA fall, half a
   bit later: cable plus transceivers must stay under half an MA period
   (less 2 cycles for our synchroniser). BiSS masters at 10 MHz measure
   the delay (from the MA edge to the Ack's fall) and read that much later;
   a line has no run-time sample delay to do that. *)

(* MSB-first fields are left aligned. Return a right-aligned position. *)
let%param position_bits = bits 6 (* 1..32 *)
let%result position = bits 32
let position_field = field position ~bits:position_bits
let%var shift = bits 6

let align =
  seq
    [ shift := of_int ~width:6 32 -: position_bits;
      position := log_shift srl position shift.:[4, 0] ]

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
      [ expect vdd ~else_:[ fail Busy ]; position_field; expect gnd ~else_:[ fail No_encoder ] ];
    align;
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
   Add a clock limit and an error exit to [~hunt]. *)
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
            [ field cds; crc ~width:6 ~poly:0x03 ~xor_out:0x3F ~ok:crc_ok [ position_field; field n_error; field n_warning ] ];
          branch (~:crc_ok) [ bad Crc_error ];
          branch (~:n_error) [ bad Encoder_error ];
          warning := ~:n_warning;
          (* the slave's timeout: SLO low, then high *)
          wait (is slo high) ~timeout:(us 100) ~else_:[ bad No_timeout ];
          align;
          goto Done ]
    | Done -> deliver)

(* CDM, the master's control bit, is MA's level during the timeout,
   inverted: MA stays high here, so CDM is always 0 and the register
   channel (CDS / CDM over many frames) is not used. *)
let%transaction read_biss = [ biss_frame ~bad:fail ~deliver:[] ]

(* ---------------- Polling ---------------- *)

(* Leave [interval] cycles between frames. For a start-to-start period,
   restart a [stable] timer at Request and wait on it after reporting.
   Report 0 for success or
   the host error index plus one, then warning and position. *)
let%param interval = bits 16
let%to_host samples = bits 36 ~depth:32

let report e =
  seq
    [ push samples ((code e ~width:3 +:. 1) @: gnd @: zero 32);
      hold (cycles_of interval);
      goto Request ]

let%transaction poll_biss =
  [ biss_frame ~bad:report ~deliver:[ push samples (zero 3 @: warning @: position); hold (cycles_of interval); goto Request ] ]

let%process encoder_master = [ read_ssi; read_biss; poll_biss ]

let%program encoder_board = chip [ place encoder_master [ ma => uo 0; slo => ui 0 ] ]
