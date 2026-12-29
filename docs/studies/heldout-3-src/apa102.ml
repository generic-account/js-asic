(* APA102 / SK9822 LED strip driver.

   Sources: APA102 data sheet (Shiji Lighting, "APA102-2020"), section
   "Data transmission"; SK9822 data sheet (Shenzhen Normand); the clone
   differences as analysed by T. Schmidt ("SK9822 - a clone of the
   APA102?", cpldcpu.wordpress.com, 2016).

   Two wires, CI (clock) and DI (data), MSB first, DI read on the rising
   edge of CI (APA102 data sheet timing diagram). Each LED forwards the
   stream to the next on CO/DO, delayed by half a clock.
     start frame: 32 bits of 0
     LED frame:   3 bits of 1, 5-bit global brightness, 8 bits blue, 8 green, 8 red
     end frame:   APA102 data sheet: 32 bits of 1. Since each LED delays
                  the data half a clock, n LEDs need at least n/2 more
                  clock edges after the last LED frame (Schmidt), and
                  ones there read as an all-white LED frame on a longer
                  strip, so zeros are the safer end frame.
     SK9822:      latches the new values only on a "reset frame" of 32
                  zeros after the data, and needs the n/2 end clocks too;
                  so: LED frames, 32 zeros, then the end frame.
   Clock: the APA102 data sheet gives no maximum; drivers commonly use
   1 to 12 MHz. Here 10 MHz (3 cycles high, 3 low) by default. *)
open Protodsl.Proto

let half = try int_of_string (Sys.getenv "APA102_HALF") with Not_found -> 3 (* cycles a phase: 10 MHz *)

let%pin ci = output
let%pin di = output
let strip = line ~tx:di ~idle:low (Timing.clocked ~sample:Rise ~t_low:(cycles half) ~t_high:(cycles half) ci)

(* Per refresh the host writes [n_leds] and pushes one word per LED:
   brightness(5) @ blue(8) @ green(8) @ red(8). *)
let%param n_leds = bits 16
let%param sk9822 = bits 1 (* 1: add the SK9822 reset frame *)
let%param end_ones = bits 1 (* end frame level: 1 as the APA102 data sheet, 0 safer *)
let%from_host leds = bits 29 ~depth:64
let%var n = bits 16 and k = bits 11 and pad = bits 16

type st = Frame | End

let%transaction refresh =
  [ n := n_leds;
    (* end frame: 16-bit words, at least 32 bits and at least n/2 bits *)
    k := n_leds.:[15, 5] +:. 1;
    branch (k <:. 2) [ k := of_int ~width:11 2 ];
    pad := mux2 end_ones (ones 16) (zero 16);
    send strip [ reserved (zero 32) ];
    machine Frame (function
      | Frame ->
          [ branch (n ==:. 0) [ goto End ];
            send strip [ reserved (ones 3); stream leds ];
            n := n -:. 1;
            goto Frame ]
      | End ->
          [ branch sk9822 [ send strip [ reserved (zero 32) ] ];
            machine Frame (function
              | Frame -> [ send strip [ field pad ]; k := k -:. 1; branch (k <>:. 0) [ goto Frame ] ]
              | End -> []) ]) ]

let%process apa102_driver = [ refresh ]

let%program apa102_board = chip [ place apa102_driver [ ci => uo 0; di => uo 1 ] ]

let programs = [ ("apa102_board", apa102_board) ]
