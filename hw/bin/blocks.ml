(* Usage: blocks.exe OUT_DIR -- writes each fixed block's Verilog, for area estimates. *)
open Hardcaml

let write dir name circuit =
  Out_channel.with_open_text (Filename.concat dir (name ^ ".v")) (fun oc ->
    Rtl.output ~output_mode:(To_channel oc) Verilog circuit)

module Pins = Js_asic.Pin_share.Make (struct let engines = 2 let engine_pins = 8 let base = 0x0200 end)
module Fifo = Js_asic.Fifo.Make (struct let width = 16 let depth = 8 end)

let () =
  let dir = Sys.argv.(1) in
  let module C = Circuit.With_interface (Pins.I) (Pins.O) in
  write dir "pin_share" (C.create_exn ~name:"pin_share" Pins.create);
  let module C = Circuit.With_interface (Fifo.I) (Fifo.O) in
  write dir "fifo" (C.create_exn ~name:"fifo" Fifo.create);
  let module C = Circuit.With_interface (Js_asic.Crc.I) (Js_asic.Crc.O) in
  write dir "crc" (C.create_exn ~name:"crc" Js_asic.Crc.create);
  let module C = Circuit.With_interface (Js_asic.Host_spi.I) (Js_asic.Host_spi.O) in
  write dir "host_spi" (C.create_exn ~name:"host_spi" Js_asic.Host_spi.create)
