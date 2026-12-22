(* A pulse on demand, for fault injection: wait [delay], then force the
   pin low for [length] (both in engine cycles). Released, the pin shows
   what the program copies onto it. *)
open Protodsl.Proto

let%pin pulse_out = inout
let%param delay = bits 16 and length = bits 16

let%transaction pulse =
  [ hold (cycles_of delay); drive pulse_out low; hold (cycles_of length); drive pulse_out released ]

let%process glitcher = [ pulse ]
