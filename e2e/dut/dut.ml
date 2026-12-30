(* The machine the board tests (dsl/interp/test) run on in the e2e: the
   barrel chip's RTL against the interpreter (E2e.Interp). *)
include E2e

let begin_test = E2e.Interp.begin_test

(* the core is the reference (E2E_CORE, E2E_REF not old): a bench of a
   core-only board (Registry: no old version) runs *)
let core_ref = Sys.getenv_opt "E2E_CORE" <> None && Sys.getenv_opt "E2E_REF" <> Some "old"
