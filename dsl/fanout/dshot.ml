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

(* GAP: no pulse-width coding (as for WS2812). A bit is 8 eighths here:
   high for 3 (a 0) or 6 (a 1), then low. An eighth of 100 cycles is
   12.5 cycles, which a period line cannot have, so this uses 12: 625
   kbit/s, 4 % fast, T0H 600 ns, T1H 1.2 us. With a pulse-width coding the
   bit could be 100 cycles with a 38- or 75-cycle high. *)
let dshot = line ~tx:esc (Timing.period (cycles 12))

let mark b = [ reserved (ones 3); field (repeat b 3); reserved (zero 2) ]
let inverted b = [ reserved (zero 3); field (repeat (~:b) 3); reserved (ones 2) ]

(* Params change only while no transaction runs, and the throttle changes
   all the time, so it comes through a FIFO. The last word popped is sent
   again until the next one: the host pushes about one word per frame (a
   backlog in the FIFO is a delay; the oldest word goes first).
   A word goes out 1 + repeat times before the next one replaces it:
   commands such as "spin direction" need 6 (repeat 5); then push a
   throttle 0. *)
let%from_host commands = bits 16 (* repeat(4) throttle(11) telemetry request(1) *)
let%param pause = bits 16 (* cycles between frames, at least 120 (2 us): sets the frame rate *)
let%var word = bits 16 and left = bits 4 and frame = bits 16

let next_word =
  branch (left ==:. 0)
    [ branch (has_data commands) [ pop commands ~into:word; left := word.:[15, 12] ] ]
    ~else_:[ left := left -:. 1 ]

let crc4 = word.:[11, 8] ^: word.:[7, 4] ^: word.:[3, 0]

(* The CRC is computed by the ALU: the CRC unit would also count the
   eighths. (With plain bits, [crc ~width:4 ~poly:1] is exactly this XOR
   of nibbles.) *)
let frame_bits code = List.concat_map code (bits_msb frame)

(* ---------------- DShot ---------------- *)

type frame_state = Frame

let%transaction run =
  [ drive esc low;
    machine Frame (function
      | Frame ->
          [ next_word;
            frame := word.:[11, 0] @: crc4;
            send dshot (frame_bits mark);
            drive esc low (* the frame's end leaves the line released; DShot idles low *);
            hold (cycles_of pause);
            goto Frame ]) ]

(* ---------------- Bidirectional DShot ---------------- *)

(* 80 cycles a bit, read in the middle. Timing.quanta rather than period,
   because it resyncs on falling edges as CAN does, and a 21-bit reply
   timed by the ESC's own clock needs that: 20 quanta of 4 cycles, the
   read after 10. *)
let reply = line ~tx:esc ~rx:esc (Timing.quanta ~quantum:(cycles 4) ~before:9 ~after:10 ~sjw:4)

let%to_host telemetry = bits 14 (* status(2) value(12); status 0 good, 1 no answer, 2 bad code, 3 bad CRC *)
let%var levels = bits 20 and gcr = bits 20 and n3 = bits 5 and n2 = bits 5 and n1 = bits 5 and n0 = bits 5

(* GCR quintet (0..31) -> nibble; 16 where the quintet is not a code. *)
let ungcr =
  [ 16; 16; 16; 16; 16; 16; 16; 16; 16; 9; 10; 11; 16; 13; 14; 15;
    16; 16; 2; 3; 16; 5; 6; 7; 16; 0; 8; 1; 16; 4; 12; 16 ]

let nibble q = mux q (List.map (of_int ~width:5) ungcr)

type bidir_state = Next | Pause

let report status value = seq [ push telemetry (of_int ~width:2 status @: value); goto Pause ]

let%transaction run_bidir =
  [ machine Next (function
      | Next ->
          [ next_word;
            frame := word.:[11, 0] @: ~:crc4;
            send dshot (frame_bits inverted);
            wait (falls esc) ~timeout:(us 60) ~else_:[ report 1 (zero 12) ];
            receive reply [ expect gnd ~else_:[ report 2 (zero 12) ]; field levels ];
            (* a transition is a 1; the level before the first bit is 0 *)
            gcr := levels ^: srl levels 1;
            n3 := nibble gcr.:[19, 15];
            n2 := nibble gcr.:[14, 10];
            n1 := nibble gcr.:[9, 5];
            n0 := nibble gcr.:[4, 0];
            branch (msb (n3 |: n2 |: n1 |: n0)) [ report 2 (zero 12) ];
            branch ((n3 ^: n2 ^: n1 ^: n0).:[3, 0] <>:. 0xF) [ report 3 (zero 12) ];
            report 0 (n3.:[3, 0] @: n2.:[3, 0] @: n1.:[3, 0]) ]
      | Pause -> [ hold (cycles_of pause); goto Next ]) ]

let%process esc_driver = [ run; run_bidir ]

(* A quadcopter: four ESCs, each on its own engine. *)
let%program quad =
  chip
    [ place esc_driver [ esc => uio 0 ];
      place esc_driver [ esc => uio 1 ];
      place esc_driver [ esc => uio 2 ];
      place esc_driver [ esc => uio 3 ] ]
