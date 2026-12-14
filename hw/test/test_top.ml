open! Base
open Hardcaml
open Hardcaml_waveterm
module Sim = Cyclesim.With_interface (Js_asic.Top.I) (Js_asic.Top.O)

let%expect_test "registered add" =
  let sim = Sim.create Js_asic.Top.create in
  let waves, sim = Waveform.create sim in
  let i = Cyclesim.inputs sim in
  i.ena := Bits.vdd;
  Cyclesim.cycle sim;
  i.rst_n := Bits.vdd;
  List.iter [ 20, 30; 1, 2; 255, 1 ] ~f:(fun (a, b) ->
    i.ui_in := Bits.of_int ~width:8 a;
    i.uio_in := Bits.of_int ~width:8 b;
    Cyclesim.cycle sim);
  Cyclesim.cycle sim;
  Waveform.print ~display_height:23 ~display_width:60 ~wave_width:1 waves;
  [%expect {|
    ┌Signals──────┐┌Waves──────────────────────────────────────┐
    │clk          ││┌─┐ ┌─┐ ┌─┐ ┌─┐ ┌─┐ ┌─┐ ┌─┐ ┌─┐ ┌─┐ ┌─┐ ┌─┐│
    │             ││  └─┘ └─┘ └─┘ └─┘ └─┘ └─┘ └─┘ └─┘ └─┘ └─┘ └│
    │ena          ││────────────────────                       │
    │             ││                                           │
    │rst_n        ││    ┌───────────────                       │
    │             ││────┘                                      │
    │             ││────┬───┬───┬───────                       │
    │ui_in        ││ 00 │14 │01 │FF                            │
    │             ││────┴───┴───┴───────                       │
    │             ││────┬───┬───┬───────                       │
    │uio_in       ││ 00 │1E │02 │01                            │
    │             ││────┴───┴───┴───────                       │
    │             ││────────────────────                       │
    │uio_oe       ││ 00                                        │
    │             ││────────────────────                       │
    │             ││────────────────────                       │
    │uio_out      ││ 00                                        │
    │             ││────────────────────                       │
    │             ││────────┬───┬───┬───                       │
    │uo_out       ││ 00     │32 │03 │00                        │
    │             ││────────┴───┴───┴───                       │
    └─────────────┘└───────────────────────────────────────────┘
    |}]
