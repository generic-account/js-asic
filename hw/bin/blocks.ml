(* Usage: blocks.exe OUT_DIR [CONFIG [RF]] -- writes each fixed block's
   Verilog, for area estimates; CONFIG, RF: the cells of the config tables
   and of the RF (Storage: flops, gated, latches; default flops). *)
open Hardcaml

let kind n = if Array.length Sys.argv > n then Some (Js_asic.Storage.kind_of_string Sys.argv.(n)) else None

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

(* Keep SRAM out of the standard cell count. *)
let channel ?(width = 8) ?(depth = 2048) dir name direction =
  let module F = Js_asic.Channel.Make (struct
      let entries = 1024
      let width = width
      let depth = depth
      let base = 0x300
      let direction = direction
    end)
  in
  let module C = Circuit.With_interface (F.I) (F.O) in
  let ram = Js_asic.Sram.instance ~name:"channel_ram" in
  write dir name (C.create_exn ~name (F.create_with_sram ram));
  let oc = open_out_gen [ Open_append; Open_text ] 0 (Filename.concat dir (name ^ ".v")) in
  output_string oc
    {|(* blackbox *) module channel_ram(input A_CLK, A_MEN, A_REN, A_WEN,
  input [9:0] A_ADDR, input [15:0] A_DIN, A_BM, output [15:0] A_DOUT);
endmodule
|};
  close_out oc

let () =
  channel Sys.argv.(1) "channel_tx" Js_asic.Channel.From_host;
  channel Sys.argv.(1) "channel_rx" Js_asic.Channel.To_host;
  (* words of 3 entries (biss) and of 7 (CAN) *)
  channel ~width:36 ~depth:341 Sys.argv.(1) "channel_tx36" Js_asic.Channel.From_host;
  channel ~width:99 ~depth:146 Sys.argv.(1) "channel_tx99" Js_asic.Channel.From_host

(* The engine's bit unit at Isa.default, its config tables in flops. *)
let () =
  let dir = Sys.argv.(1) in
  let p = Js_asic.Isa.default in
  let module Bc = Js_asic.Bit_config in
  let ls = Bc.stride (Bc.line_fields p) and cs = Bc.stride (Bc.context_fields p) in
  let module B = Js_asic.Bit_unit.Make (struct
      let p = p
      let line_at = 0x0400
      let context_at = 0x0400 + (p.lines * ls)
      let crc_at = 0x0400 + (p.lines * ls) + (p.contexts * cs)
    end)
  in
  let module C = Circuit.With_interface (B.I) (B.O) in
  write dir "bit_unit" (C.create_exn ~name:"bit_unit" (B.create ?cfg:None ?storage:(kind 2)))

(* The engine's control core at Isa.default; the program store SRAM is a blackbox. *)
let () =
  let dir = Sys.argv.(1) in
  let p = Js_asic.Isa.default in
  let module K = Js_asic.Core.Make (struct let p = p let base = 0x1000 end) in
  let module C = Circuit.With_interface (K.I) (K.O) in
  let ram = Js_asic.Prog_store.instance ~name:"prog_ram" in
  write dir "core" (C.create_exn ~name:"core" (K.create_with_sram ?storage:(kind 2) ?rf_storage:(kind 3) ram));
  let oc = open_out_gen [ Open_append; Open_text ] 0 (Filename.concat dir "core.v") in
  Printf.fprintf oc
    {|(* blackbox *) module prog_ram(input A_CLK, A_MEN, A_REN, A_WEN,
  input [%d:0] A_ADDR, input [63:0] A_DIN, A_BM, output [63:0] A_DOUT);
endmodule
|}
    (p.pc_bits - 1);
  close_out oc
