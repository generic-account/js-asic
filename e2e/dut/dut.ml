(* The machine the board tests (dsl/interp/test) run on in the e2e: the
   barrel chip's RTL against the interpreter (E2e.Interp). *)
include E2e

let begin_test = E2e.Interp.begin_test
