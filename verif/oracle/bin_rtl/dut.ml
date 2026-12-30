(* The machine the board tests (dsl/interp/test) run on in the oracle:
   the barrel chip RTL in the bench, closed loop (../rtltap). *)
include Protointerp
module Interp = Oracle_rtltap.Interp
module Vcd = Oracle_rtltap.Vcd

let begin_test (_ : string) = ()

(* the core is the reference here (a bench of a core-only board runs) *)
let core_ref = false
