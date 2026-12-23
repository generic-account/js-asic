(* DShot600 ESC driver, with bidirectional DShot (eRPM telemetry on the
   same wire). DShot has no formal standard; this follows the Betaflight
   implementation and docs and the BLHeli_32 and Bluejay ESC firmware.

   Frame, 16 bits, MSB first:   throttle(11) | telemetry request(1) | CRC(4)
     throttle 0: disarmed; 1..47: commands; 48..2047: throttle
     CRC: the three nibbles of the first 12 bits XORed together
   Bit: 1.667 us (600 kbit/s); high 1.25 us for a 1, 0.625 us for a 0,
   then low. Frames repeat; the line idles low between them.

   Bidirectional DShot: everything is inverted (the line idles high, bits
   are low pulses) and so is the CRC. About 30 us after each frame the ESC
   answers on the same wire at 5/4 the bit rate (750 kbit/s): 21 bits,
   each a transition (1) or none (0), the first a falling edge. The 20
   after it are 4 GCR quintets, one per nibble of
     e e e m m m m m m m m m c c c c    (eRPM period = m << e us)
   and the 4 nibbles XOR to F. *)
open Protodsl.Proto

(* The ESC has a pull-up, so released is high (bidirectional idle). *)
let%pin esc = inout

(* A bit is 100 cycles; 0.625 us is 37.5 cycles, so a 0 is high for 38. Nothing
   reads these lines, so they have no [~read]. *)
let dshot =
  line ~tx:esc ~idle:low
    (Timing.pulses ~zero:[ (high, cycles 38); (low, cycles 62) ] ~one:[ (high, cycles 75); (low, cycles 25) ] ())

let inverted =
  line ~tx:esc (Timing.pulses ~zero:[ (low, cycles 38); (high, cycles 62) ] ~one:[ (low, cycles 75); (high, cycles 25) ] ())

(* Params change only while no transaction runs, and the throttle changes
   all the time, so it comes through a FIFO. The last word popped is sent
   again until the next one: the host pushes about one word per frame (a
   backlog in the FIFO is a delay; the oldest word goes first).
   A word goes out 1 + repeat times before the next one replaces it:
   commands such as "spin direction" need 6 (repeat 5); then push a
   throttle 0. *)
let%from_host commands = bits 16 (* repeat(4) throttle(11) telemetry request(1) *)
let%param pause = bits 16 (* cycles between frames, at least 120 (2 us): sets the frame rate *)
let%var word = bits 16 and left = bits 4

let next_word =
  branch (left ==:. 0)
    [ branch (has_data commands) [ pop commands ~into:word; left := word.:[15, 12] ] ]
    ~else_:[ left := left -:. 1 ]

(* On plain bits, the XOR of the three nibbles is a CRC with poly 1. *)
let frame = [ crc ~width:4 ~poly:1 [ field word.:[11, 0] ] ]
let inverted_frame = [ crc ~width:4 ~poly:1 ~xor_out:0xF [ field word.:[11, 0] ] ]
let between_frames = hold (cycles_of ~min:(us 2) pause)

(* ---------------- DShot ---------------- *)

let%transaction run = [ forever [ next_word; send dshot frame; between_frames ] ]

(* ---------------- Bidirectional DShot ---------------- *)

(* 80 cycles a bit, read in the middle. It resyncs on falling edges as
   CAN does, by up to 16 cycles: a 21-bit reply timed by the ESC's own
   clock needs that. With Nrzi a transition reads as 0, so the GCR bits
   arrive inverted. *)
let reply = line ~tx:esc ~rx:esc ~coding:Nrzi (Timing.period ~resync:(cycles 16) (cycles 80))

type status = Good | No_answer | Bad_code | Bad_crc

let%to_host telemetry = bits 14 (* status(2) value(12) *)
let%var not_gcr = bits 20 and n3 = bits 5 and n2 = bits 5 and n1 = bits 5 and n0 = bits 5

(* GCR quintet (0..31) -> nibble; 16 where the quintet is not a code. *)
let ungcr =
  [ 16; 16; 16; 16; 16; 16; 16; 16; 16; 9; 10; 11; 16; 13; 14; 15;
    16; 16; 2; 3; 16; 5; 6; 7; 16; 0; 8; 1; 16; 4; 12; 16 ]

let nibble q = mux (~:q) (List.map (of_int ~width:5) ungcr)

type state = Next | Pause

let report status value = seq [ push telemetry (code status ~width:2 @: value); goto Pause ]

let%transaction run_bidir =
  [ machine Next (function
      | Next ->
          [ next_word;
            send inverted inverted_frame;
            wait (falls esc) ~timeout:(us 60) ~else_:[ report No_answer (zero 12) ];
            (* The first bit is the fall the wait just took: the fresh
               receive starts from the level after it (proto.mli coding),
               so that bit reads as no change, 1 (still low). Every bit
               after it reads against the one before. *)
            receive reply [ expect vdd ~else_:[ report Bad_code (zero 12) ]; field not_gcr ];
            n3 := nibble not_gcr.:[19, 15];
            n2 := nibble not_gcr.:[14, 10];
            n1 := nibble not_gcr.:[9, 5];
            n0 := nibble not_gcr.:[4, 0];
            branch (msb (n3 |: n2 |: n1 |: n0)) [ report Bad_code (zero 12) ];
            branch ((n3 ^: n2 ^: n1 ^: n0).:[3, 0] <>:. 0xF) [ report Bad_crc (zero 12) ];
            report Good (n3.:[3, 0] @: n2.:[3, 0] @: n1.:[3, 0]) ]
      | Pause -> [ between_frames; goto Next ]) ]

(* One process per mode: a pin rests at its lines' idle (proto.mli Pins),
   low for plain DShot, released for bidirectional (high on the ESC's
   pull-up, which the ESC reads as the inverted protocol's idle). An ESC
   takes its mode at power-up, so it is fixed per placement. *)
let%process esc_driver = [ run ]
let%process esc_driver_bidir = [ run_bidir ]

(* A quadcopter: four ESCs, each on its own engine. *)
let%program quad =
  chip ~engines:Chip.[ times 4 mid ]
    [ place esc_driver [ esc => uio 0 ];
      place esc_driver [ esc => uio 1 ];
      place esc_driver [ esc => uio 2 ];
      place esc_driver [ esc => uio 3 ] ]

(* The same with bidirectional DShot (eRPM telemetry for an RPM filter). *)
let%program quad_bidir =
  chip ~engines:Chip.[ times 4 mid ]
    [ place esc_driver_bidir [ esc => uio 0 ];
      place esc_driver_bidir [ esc => uio 1 ];
      place esc_driver_bidir [ esc => uio 2 ];
      place esc_driver_bidir [ esc => uio 3 ] ]
