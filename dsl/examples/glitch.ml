(* A pulse on demand, for fault injection: wait [delay], then go high for
   [length] (both in engine cycles). Combined with a passing-through signal
   by the program's [~share]. *)
open Protodsl.Proto

type error = |

let%pin pulse_out = output
let%param delay = bits 16 and length = bits 16

let%transaction pulse = [ hold (cycles_of delay); drive pulse_out high; hold (cycles_of length); drive pulse_out low ]
let%process glitcher = [ pulse ]
