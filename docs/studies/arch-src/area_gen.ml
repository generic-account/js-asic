(* Usage: CHIP_PKG=C area_gen.exe OUT_DIR -- Verilog for area-c.md
   (hw/barrel_area.sh): the blocks bchip.ml builds inline (cond at the
   package's size, host_spi, data1p), each port class's tport with one
   feature off at a time (tport_<cls>_no<f>), the base (drive only), and
   cond variants. Silicon build. *)
open Hardcaml
module B = Js_asic.Bchip
module T = Js_asic.Tport

let write dir name circuit =
  Out_channel.with_open_text (Filename.concat dir (name ^ ".v")) (fun oc ->
    Rtl.output ~output_mode:(To_channel oc) Verilog circuit)

let tport dir n p =
  match T.check p with
  | exception e -> Printf.eprintf "%s: skipped (%s)\n" n (Printexc.to_string e)
  | () ->
    let module X = T.Make (struct let p = p end) in
    let module C = Circuit.With_interface (X.I) (X.O) in
    write dir n (C.create_exn ~name:n X.create)

let cond dir n p =
  let module U = Js_asic.Cond.Make (struct let p = p end) in
  let module C = Circuit.With_interface (U.I) (U.O) in
  write dir n (C.create_exn ~name:n U.create)

let () =
  let dir = Sys.argv.(1) in
  Js_asic.Sram.silicon (fun () ->
    (* cond as bchip builds it *)
    let cp = B.cond_params () in
    cond dir "cond_pkg" cp;
    let bare = { cp with cnt_entries = 0; stamp_entries = 0; filt_entries = 0 } in
    List.iter
      (fun (n, p) -> cond dir ("cond_" ^ n) p)
      [ "bare", bare
      ; "e4_bare", { bare with entries = 4 }
      ; "e4", { cp with entries = 4 }
      ; "1src", { cp with srcs = 1 }
      ; "cnt1", { cp with cnt_entries = 1 }
      ; "cnt2", { cp with cnt_entries = 2 }
      ; "cnt3", { cp with cnt_entries = 3 }
      ; "notick", { cp with tick = 0 }
      ; "stamp1", { cp with stamp_entries = 1 }
      ; "stamp4", { cp with stamp_entries = 4 }
      ; "filt1", { cp with filt_entries = 1 }
      ; "filt4", { cp with filt_entries = 4 }
      ];
    (* bchan scratch variants (bchan_var.ml): channels, pow2 rings, read back *)
    if Sys.getenv_opt "BCHAN" = Some "1" then
    List.iter
      (fun (ch, pow2, rb) ->
        let module B = Bchan_var.Make (struct let channels = ch let pow2 = pow2 let readback = rb end) in
        let module C = Circuit.With_interface (B.I) (B.O) in
        let n = Printf.sprintf "bchan%d_%s%s" ch (if pow2 then "pow2" else "mod") (if rb then "" else "_nord") in
        write dir n (C.create_exn ~name:n B.create))
      (List.concat_map (fun ch -> [ ch, false, true; ch, true, true; ch, false, false; ch, true, false ]) [ 8; 6; 4 ]);
    let module H = Circuit.With_interface (Js_asic.Host_spi.I) (Js_asic.Host_spi.O) in
    write dir "host_spi" (H.create_exn ~name:"host_spi" (fun i -> Js_asic.Host_spi.create i));
    let module D1 = Js_asic.Data1p.Make (struct let aw = 10 let dw = 16 end) in
    let module C = Circuit.With_interface (D1.I) (D1.O) in
    write dir "data1p" (C.create_exn ~name:"data1p" D1.create);
    (* tport: per class at the package, one feature off at a time *)
    let classes = List.sort_uniq compare B.pkg.classes in
    List.iter
      (fun c ->
        let p0 = B.params ~silicon:true c in
        let f = p0.feat in
        let n v = Printf.sprintf "tport_%s_%s" (B.cls_name c) v in
        tport dir (n "pkg") p0;
        let offs =
          [ "manch", f.manch, { f with manch = false }
          ; "ck", f.ck, { f with ck = false }
          ; "mon", f.mon, { f with mon = false }
          ; "rsy", f.rsy, { f with rsy = false }
          ; "es", f.es, { f with es = false }
          ; "stamp", f.stamp, { f with stamp = false }
          ; "lanes", f.lanes, { f with lanes = false }
          ; "co", f.co, { f with co = false }
          ; "rnet", f.rnet, { f with rnet = false }
          ; "hs", f.hs, { f with hs = false; hs1 = false }
          ; "hs1", f.hs1, { f with hs1 = false }
          ; "tick", f.tick > 0, { f with tick = 0 }
          ; "od", f.od, { f with od = false }
          ; "code", f.code, { f with code = false }
          ; "code_rx", f.code && f.code_rx, { f with code_rx = false }
          ; "stuff", f.stuff, { f with stuff = false }
          ; "psel", f.psel, { f with psel = false }
          ]
        in
        List.iter (fun (v, on, feat) -> if on then tport dir (n ("no" ^ v)) { p0 with feat }) offs;
        (* features off at the package, added one at a time *)
        let ons =
          [ "code", not f.code, { f with code = true }
          ; "hs1", f.hs && not f.hs1, { f with hs1 = true }
          ]
        in
        List.iter (fun (v, off, feat) -> if off then tport dir (n ("plus" ^ v)) { p0 with feat }) ons;
        (* the base: drive only (no nets: rnet / ck need them) *)
        let base =
          { T.drive = f.drive; od = false; manch = false; ck = false; mon = false; rsy = false; es = false
          ; stamp = false; lanes = false; co = false; rnet = false; code = false; stuff = false; psel = false
          ; hs = false; code_rx = false; hs1 = false; tick = 0; coder = false }
        in
        tport dir (n "base") { p0 with feat = base };
        tport dir (n "base_nets0") { p0 with feat = base; nets = 0 })
      classes)
