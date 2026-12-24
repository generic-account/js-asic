(* Usage: barrel_blocks.exe OUT_DIR -- the barrel chip and its blocks as
   Verilog, silicon build (SRAM macros, latch RF), for hw/barrel_area.sh. *)
open Hardcaml

let write dir name circuit =
  Out_channel.with_open_text (Filename.concat dir (name ^ ".v")) (fun oc ->
    Rtl.output ~output_mode:(To_channel oc) Verilog circuit)

(* a blackbox declaration of the port module, for bchip_noports *)
let tport_blackbox () =
  let module P = Js_asic.Tport_stub in
  let decl dir (n, w) = Printf.sprintf "  %s %s%s" dir (if w = 1 then "" else Printf.sprintf "[%d:0] " (w - 1)) n in
  String.concat
    ",\n"
    (List.map (decl "input") (P.I.to_list P.I.port_names_and_widths)
     @ List.map (decl "output") (P.O.to_list P.O.port_names_and_widths))
  |> Printf.sprintf "(* blackbox *) module tport(\n%s);\nendmodule\n"

let () =
  let dir = Sys.argv.(1) in
  Js_asic.Sram.silicon (fun () ->
    let module C = Circuit.With_interface (Js_asic.Top.I) (Js_asic.Top.O) in
    write dir "bchip" (C.create_exn ~name:"bchip" Js_asic.Bchip.create);
    Js_asic.Bchip.ports_blackbox := true;
    write dir "bchip_noports" (C.create_exn ~name:"bchip_noports" Js_asic.Bchip.create);
    Js_asic.Bchip.ports_blackbox := false;
    Out_channel.with_open_gen [ Open_append; Open_text ] 0o644 (Filename.concat dir "bchip_noports.v") (fun oc ->
      output_string oc (tport_blackbox ()));
    let module C = Circuit.With_interface (Js_asic.Barrel.I) (Js_asic.Barrel.O) in
    write dir "barrel" (C.create_exn ~name:"barrel" Js_asic.Barrel.create);
    let module C = Circuit.With_interface (Js_asic.Barrel.Sched.I) (Js_asic.Barrel.Sched.O) in
    write dir "sched" (C.create_exn ~name:"sched" Js_asic.Barrel.Sched.create);
    let module C = Circuit.With_interface (Js_asic.Bchan.I) (Js_asic.Bchan.O) in
    write dir "bchan" (C.create_exn ~name:"bchan" Js_asic.Bchan.create);
    let module C = Circuit.With_interface (Js_asic.Tport_stub.I) (Js_asic.Tport_stub.O) in
    write dir "tport_stub" (C.create_exn ~name:"tport_stub" Js_asic.Tport_stub.create));
  (* the barrel with a flop RF, for comparison *)
  let module C = Circuit.With_interface (Js_asic.Barrel.I) (Js_asic.Barrel.O) in
  write dir "barrel_rf_flops" (C.create_exn ~name:"barrel_rf_flops" Js_asic.Barrel.create)
;;
