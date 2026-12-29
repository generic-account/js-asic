(* The machine the board tests (dsl/interp/test) run on in the oracle:
   the interpreter with its host calls and pins logged (../tap). *)
include Protointerp
module Interp = Oracle_tap.Interp
module Vcd = Oracle_tap.Vcd

let begin_test (_ : string) = ()
