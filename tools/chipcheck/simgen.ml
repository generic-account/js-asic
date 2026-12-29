(* simgen.exe OUT.v: bchip's simulation build (Sram.target = Simulation:
   enabled flops for the latch words, Hardcaml RAMs for the macros) as
   Verilog, the design e2e's Cyclesim runs; tb_replay.v compares it and
   the silicon build (gen --top barrel) on the same stimulus. *)
open Hardcaml

let () =
  let module C = Circuit.With_interface (Js_asic.Bchip.I) (Js_asic.Bchip.O) in
  Out_channel.with_open_text Sys.argv.(1) (fun oc ->
    Rtl.output ~output_mode:(To_channel oc) Verilog (C.create_exn ~name:Js_asic.Bchip.name Js_asic.Bchip.create))
