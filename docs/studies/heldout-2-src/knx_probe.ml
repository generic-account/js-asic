(* Probe: KNX's RZ bit as Timing.pulses (a 0 = 35 us low then released; a 1 = released). *)
open Protodsl.Proto

let%pin bus = open_drain
let%var b = bits 8
let l = line ~tx:bus ~rx:bus ~bit_order:Lsb_first (Timing.pulses ~zero:[ (low, cycles 2100); (released, cycles 4150) ] ~one:[ (released, cycles 6250) ] ~read:(cycles 1040) ())
let%transaction t = [ send l [ field b ] ]
let%process p = [ t ]
let%program probe = chip [ place p [ bus => uio 0 ] ]
let programs = [ ("probe", probe) ]
