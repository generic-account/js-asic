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

(* GAP: a line's tx idles high on an output pin, and DIN must idle low.
   There is no way to say so, so dout is an inout (on a uio pin): idle is
   released, and a pull-down on the board (10k) holds it low. *)
let%pin dout = inout

(* GAP: no line coding sends a bit as a pulse width. Each bit is written
   as three thirds of 1.25 us (25 cycles): high, the bit, low. That gives
   T0H = T1L = 417 ns and T1H = T0L = 833 ns, all within tolerance. *)
let ws = line ~tx:dout (Timing.period (cycles 25))

let%param count = bits 10 (* LEDs in the strip *)
let%from_host pixels = bits 24 ~depth:16 (* G, R, B *)
let%var grb = bits 24 and sent = bits 10

let code b = [ reserved vdd; field b; reserved gnd ]
let pixel = List.concat_map code (bits_msb grb)

type state = Pixel | Latch

(* Each LED's bits are a new transfer: the pop between them takes time,
   so they cannot continue one bit grid. The line stays low through the
   steps in between: 6 cycles, plus the wait and the pop (what those cost
   when a word is there is not stated; at 1 cycle each, 8 cycles, 133 ns).
   That is added to the last T0L (833 -> 967 ns, limit 1000) or T1L (417
   -> 550 ns, limit 600). Nothing checks this. *)
let%transaction show =
  [ sent := zero 10;
    machine Pixel (function
      | Pixel ->
          [ branch (sent ==: count) [ goto Latch ];
            (* clones latch after as little as 5-10 us of low *)
            wait (has_data pixels) ~timeout:(us 5) ~else_:[ fail Underrun ];
            pop pixels ~into:grb;
            send ws pixel;
            sent := sent +:. 1;
            goto Pixel ]
      | Latch -> [ hold (us 300) ]) ]
(* On Underrun the line rests low, and the strip latches what it got. *)

(* ---------------- The same with steps, for comparison ---------------- *)

(* Every cycle of every step between two drives is counted into the holds
   by hand (proto.mli "Time"): a drive reaches the pin in its last cycle;
   a branch on a 1-bit var is 1; [grb := sll grb 1] is 6 (two 16-bit
   words stored, a select and a concatenation of 24 bits); [msb grb] 2 and
   1 to store; [left -:. 1] 1 and 1; [==:.] 1 and the branch 1; goto 1.
     high = 2 + hold:   T1H 48 = 2 + 46,   T0H 24 = 2 + 22
     low  = 16 + hold:  T1L 27 = 16 + 11,  T0L 51 = 16 + 35
   The last bit of each LED goes through Next_pixel instead: about 12
   cycles more low, plus the wait and the pop. That makes its T0L about
   1.05 us, over the limit; a shorter hold there would need yet another
   branch, which changes the count again. *)
let%var this_bit = bits 1 and left = bits 5

type step_state = Next_pixel | Bit | Done

let%transaction show_by_steps =
  [ sent := zero 10;
    machine Next_pixel (function
      | Next_pixel ->
          [ branch (sent ==: count) [ goto Done ];
            wait (has_data pixels) ~timeout:(us 5) ~else_:[ fail Underrun ];
            pop pixels ~into:grb;
            this_bit := msb grb;
            left := of_int ~width:5 24;
            sent := sent +:. 1;
            goto Bit ]
      | Bit ->
          [ drive dout high;
            branch this_bit [ hold (cycles 46) ] ~else_:[ hold (cycles 22) ];
            drive dout low;
            branch this_bit [ hold (cycles 11) ] ~else_:[ hold (cycles 35) ];
            grb := sll grb 1;
            this_bit := msb grb;
            left := left -:. 1;
            branch (left ==:. 0) [ goto Next_pixel ] ~else_:[ goto Bit ] ]
      | Done -> [ drive dout low; hold (us 300) ]) ]

let%process strip = [ show; show_by_steps ]

(* Two strips, each on its own engine. *)
let%program ws2812_board = chip [ place strip [ dout => uio 0 ]; place strip [ dout => uio 1 ] ]
