(* dsl/interp/test/harness.ml (compiled here as Harness0), with every bench
   registered so the oracle can dump its nets after a test. *)
include Harness0

let benches : bench list ref = ref [] (* reversed *)

let bench ?vcd chips nets =
  let b = Harness0.bench ?vcd chips nets in
  benches := b :: !benches;
  b
