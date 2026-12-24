(* gen.exe OUT_DIR: Verilog of every measured variant (silicon target:
   program SRAM = IHP macro blackbox, RF latches = cell instances). *)
open! Base
open Hardcaml
open Barrel_proto.Barrel

let write dir c =
  Stdio.Out_channel.with_file
    (Stdlib.Filename.concat dir (Circuit.name c ^ ".v"))
    ~f:(fun oc -> Rtl.output ~output_mode:(To_channel oc) Verilog c)
;;

let () =
  let dir = (Sys.get_argv ()).(1) in
  target := Silicon;
  write dir (port_circuit ~name:"port");
  write dir (alu_circuit ~name:"blk_alu");
  write dir (crc_circuit ~name:"blk_crc");
  List.iter [ false; true ] ~f:(fun rst ->
    reset_all := rst;
    let sfx = if rst then "_rst" else "" in
    List.iter [ 4; 8 ] ~f:(fun threads ->
      List.iter [ Flops, "flops"; Latches, "latches" ] ~f:(fun (storage, s) ->
        let nm k = Printf.sprintf "%s_n%d_%s%s" k threads s sfx in
        if not rst
        then (
          write dir (rf_circuit ~threads ~storage ~name:(nm "blk_rf"));
          write dir (core_circuit ~threads ~storage ~name:(nm "core")));
        write dir (top_circuit ~threads ~storage ~name:(nm "top") ()))))
;;
