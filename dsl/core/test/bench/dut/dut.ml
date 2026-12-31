(* The machine the board tests (dsl/interp/test) run on here: the core
   interpreter (dsl/core/core_interp.ml) drives the bench, the old
   interpreter runs beside it closed-loop (dual.ml). *)
include Protointerp
module Interp = Dual

let begin_test = Dual.begin_test

(* the core is the reference here (a bench of a core-only board runs) *)
let core_ref = true
