(* Usage: gen.exe OUT_DIR -- writes OUT_DIR/<top>.v *)
open Hardcaml
module C = Circuit.With_interface (Js_asic.Top.I) (Js_asic.Top.O)

let () =
  let circuit = C.create_exn ~name:Js_asic.Top.name Js_asic.Top.create in
  let file = Filename.concat Sys.argv.(1) (Js_asic.Top.name ^ ".v") in
  Out_channel.with_open_text file (fun oc ->
    Rtl.output ~output_mode:(To_channel oc) Verilog circuit)

module P = Js_asic.Host_spi_props
module Props = Circuit.With_interface (P.I) (P.O)

let () =
  let circuit = Props.create_exn ~name:"host_spi_props" P.create in
  Out_channel.with_open_text "formal/host_spi_props.v" (fun oc ->
    Rtl.output ~output_mode:(To_channel oc) Verilog circuit)
