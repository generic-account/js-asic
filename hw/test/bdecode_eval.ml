(* Bdecode.decode evaluated on a constant word: field name -> value *)
open! Base
open Hardcaml

let ctl w =
  let i = Signal.input "w" 32 in
  let d = Js_asic.Bdecode.decode i in
  let outs = Js_asic.Bdecode.Ctl.(to_list (map2 port_names d ~f:(fun n s -> Signal.output n s))) in
  let c = Circuit.create_exn ~name:"dec" outs in
  let sim = Cyclesim.create c in
  Cyclesim.in_port sim "w" := Bits.of_int ~width:32 w;
  Cyclesim.cycle sim;
  fun n -> Bits.to_int !(Cyclesim.out_port sim n)
;;
