(* Usage: barrel_blocks.exe OUT_DIR -- the barrel chip and its blocks as
   Verilog, silicon build (SRAM macros, latch RF, latch port config), for
   hw/barrel_area.sh. *)
open Hardcaml

let write dir name circuit =
  Out_channel.with_open_text (Filename.concat dir (name ^ ".v")) (fun oc ->
    Rtl.output ~output_mode:(To_channel oc) Verilog circuit)

let classes = Js_asic.Bchip.[ Ui; Uo; Uio; Lead ]

(* blackbox declarations of the port modules, for bchip_noports *)
let tport_blackbox () =
  let module P = Js_asic.Bchip.Tp in
  let decl dir (n, w) = Printf.sprintf "  %s %s%s" dir (if w = 1 then "" else Printf.sprintf "[%d:0] " (w - 1)) n in
  let ports =
    String.concat
      ",\n"
      (List.map (decl "input") (P.I.to_list P.I.port_names_and_widths)
       @ List.map (decl "output") (P.O.to_list P.O.port_names_and_widths))
  in
  String.concat
    ""
    (List.map
       (fun c ->
         Printf.sprintf "(* blackbox *) module tport_%s(\n%s);\nendmodule\n" (Js_asic.Bchip.cls_name c) ports)
       classes)

let () =
  let dir = Sys.argv.(1) in
  Js_asic.Sram.silicon (fun () ->
    let module C = Circuit.With_interface (Js_asic.Bchip.I) (Js_asic.Bchip.O) in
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
    (* one port of each class, silicon (latch config, gated flops) *)
    List.iter
      (fun c ->
        let module T =
          Js_asic.Tport.Make (struct
            let p = Js_asic.Bchip.params ~silicon:true c
          end)
        in
        let module C = Circuit.With_interface (T.I) (T.O) in
        let n = "tport_" ^ Js_asic.Bchip.cls_name c in
        write dir n (C.create_exn ~name:n T.create))
      classes;
    (* TPORT_VARIANTS=1: per class, the port with each feature of tport.ml
       on top of a minimal set (tport_<class>_<variant>), for the area per
       feature *)
    if Sys.getenv_opt "TPORT_VARIANTS" = Some "1"
    then
      List.iter
        (fun c ->
          let p0 = Js_asic.Bchip.params ~silicon:true c in
          let f0 = p0.feat in
          let min =
            { f0 with co = false; rnet = false; code = false; stuff = false; psel = false; hs = false; nrzi = false; lend = false; pair = false }
          in
          let variants =
            [ "min", min
            ; "co", { min with co = true }
            ; "rnet", { min with rnet = true }
            ; "code", { min with code = true }
            ; "code_nomanch", { min with code = true; manch = false }
            ; "nomanch", { min with manch = false }
            ; "stuff", { min with stuff = true }
            ; "psel", { min with psel = true }
            ; "hs", { min with hs = true }
            ; "hs1", { min with hs = true; hs1 = true }
            ; "codetx", { min with code = true; code_rx = false }
            ; "nrzi", { min with nrzi = true }
            ; "lend", { min with lend = true }
            ; "pair", { min with pair = f0.drive && f0.mon }
            ; "usb", { min with stuff = true; nrzi = true; lend = true; pair = f0.drive && f0.mon }
            ; "usbhs", { min with stuff = true; nrzi = true; lend = true; pair = f0.drive && f0.mon; hs = true }
            ; "codestuff", { min with code = true; stuff = true }
            ; "codeusb", { min with code = true; stuff = true; lend = true; pair = f0.drive && f0.mon }
            ; "asbuilt", f0
              (* the package's tokens dropped one at a time (F2, R6') *)
            ; "noline", { f0 with stuff = false; nrzi = false; lend = false; pair = false }
            ; "nopair", { f0 with pair = false }
            ; "noodr", { f0 with odr = false }
            ; "noahead", { f0 with ahead = false } (* F8 + F9 *)
            ; "all", { f0 with co = f0.drive; rnet = true; code = true; stuff = true; psel = f0.drive && not f0.ahead; hs = true }
            ]
          in
          List.iter
            (fun (v, feat) ->
              let p = { p0 with feat } in
              match Js_asic.Tport.check p with
              | exception _ -> ()
              | () ->
                let module T =
                  Js_asic.Tport.Make (struct
                    let p = p
                  end)
                in
                let module C = Circuit.With_interface (T.I) (T.O) in
                let n = Printf.sprintf "tport_%s_%s" (Js_asic.Bchip.cls_name c) v in
                write dir n (C.create_exn ~name:n T.create))
            variants)
        classes);
  (* the barrel with a flop RF, for comparison *)
  let module C = Circuit.With_interface (Js_asic.Barrel.I) (Js_asic.Barrel.O) in
  write dir "barrel_rf_flops" (C.create_exn ~name:"barrel_rf_flops" Js_asic.Barrel.create)
;;
