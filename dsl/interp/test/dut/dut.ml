(* The machine the board tests (dsl/interp/test) run on: the reference
   interpreter. e2e/dut/dut.ml is the other one (the barrel chip's RTL);
   the tests are the same files, linked against one or the other. *)
include Protointerp

let begin_test (_ : string) = ()

(* the core is the reference here (a bench of a core-only board runs) *)
let core_ref = false
