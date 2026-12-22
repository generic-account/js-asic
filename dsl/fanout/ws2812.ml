(* WS2812B LED strip driver (Worldsemi WS2812B data sheet: "Data transfer
   time", "Sequence chart", "Cascade method", "Composition of 24bit data").

   Each bit is a high pulse whose width is the bit, then low; 1.25 us a
   bit (+-600 ns). 24 bits per LED, G7..G0 R7..R0 B7..B0. Each LED keeps
   the first 24 bits it gets and passes the rest on. A low longer than RES
   latches every LED.

     T0H 0.40 us   T0L 0.85 us   T1H 0.80 us   T1L 0.45 us   (each +-150 ns)
     RES above 50 us (280 us on the later "V5" parts)

   Nothing comes back, so nothing on the wire can fail; the one error is
   the host not keeping up. *)
open Protodsl.Proto

type error = Underrun

let%pin dout = output

(* Nothing reads this line, so it has no [~read]. *)
let ws =
  line ~tx:dout ~idle:low
    (Timing.pulses ~zero:[ (high, ns 400); (low, ns 850) ] ~one:[ (high, ns 800); (low, ns 450) ] ())

let%param count = bits 10 (* LEDs in the strip *)
let%from_host pixels = bits 24 ~depth:8 (* G, R, B; a frame buffer's words have at most 16 bits *)
let%var sent = bits 10

type state = Pixel | Latch

(* One send per LED. The steps between them take no time, so the bits run
   on one grid. A host that falls behind stops the strip: the line rests
   low and the strip latches what it got. *)
let%transaction show =
  [ sent := zero 10;
    machine Pixel (function
      | Pixel ->
          [ branch (sent ==: count) [ goto Latch ];
            send ws [ stream pixels ~else_:[ fail Underrun ] ];
            sent := sent +:. 1;
            goto Pixel ]
      | Latch -> [ hold (us 300) ]) ]

let%process strip = [ show ]

(* Two strips, each on its own engine. *)
let%program ws2812_board = chip [ place strip [ dout => uo 0 ]; place strip [ dout => uo 1 ] ]
