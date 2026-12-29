(* Usage: cond_blocks.exe OUT_DIR -- the condition unit (hw/src/cond.ml),
   silicon build (latch config, gated stamps), in the sizes of
   docs/studies/cond-unit.md's table, for hw/barrel_area.sh. *)
open Hardcaml

(* every feature on entries 0-3 (16-bit counters), stamps and filters on
   all; the variants take features away or add them *)
let c =
  { Js_asic.Cond.chip with
    cnt_bits = 16
  ; cnt_entries = 4
  ; stamp_entries = 8
  ; filt_entries = 8
  ; pads = 0
  ; silicon = true
  }
;;

let variants =
  let bare = { c with cnt_bits = 0; cnt_entries = 0; stamp_entries = 0; filt_bits = 0; filt_entries = 0 } in
  [ "cond_e8_bare", bare
  ; "cond_e8_1src_bare", { bare with srcs = 1 }
  ; "cond_e8_filt8", { bare with filt_bits = 3; filt_entries = 8 }
  ; "cond_e8_filt4", { bare with filt_bits = 3; filt_entries = 4 }
  ; "cond_e8_stamp8", { bare with stamp_entries = 8 }
  ; "cond_e8_stamp4", { bare with stamp_entries = 4 }
  ; "cond_e8_cnt16x4", { bare with cnt_bits = 16; cnt_entries = 4 }
  ; "cond_e8_cnt12x4", { bare with cnt_bits = 12; cnt_entries = 4 }
  ; "cond_e8_cnt16x8", { bare with cnt_bits = 16; cnt_entries = 8 }
  ; "cond_e8_pads15", { bare with pads = 15 }
  ; "cond_e8_full", { c with cnt_entries = 8; pads = 15 }
  ; "cond_e8_rec", { c with cnt_bits = 12; cnt_entries = 4; stamp_entries = 4; filt_entries = 4 }
  ; "cond_e8_rec_pads", { c with cnt_bits = 12; cnt_entries = 4; stamp_entries = 4; filt_entries = 4; pads = 15 }
  ; "cond_e4_bare", { bare with entries = 4 }
  ; "cond_e4_full", { c with entries = 4; cnt_entries = 4; stamp_entries = 4; filt_entries = 4; pads = 15 }
  ; "cond_e4_rec", { c with entries = 4; cnt_bits = 12; cnt_entries = 2; stamp_entries = 4; filt_entries = 4 }
    (* the mux packages' unit (hw/pkg/pkg.ml: no stamps), version 4's
       structures one at a time: the cascade (F4), the filters on 2
       entries and the filtered nets (F10) *)
  ; "cond_pkg_v3", { Js_asic.Cond.chip with silicon = true; stamp_entries = 0; filt_entries = 0 }
  ; "cond_pkg_casc", { Js_asic.Cond.chip with silicon = true; stamp_entries = 0; filt_entries = 0; cascade = true }
  ; "cond_pkg_f2", { Js_asic.Cond.chip with silicon = true; stamp_entries = 0; filt_entries = 2 }
  ; "cond_pkg_f2_netf", { Js_asic.Cond.chip with silicon = true; stamp_entries = 0; filt_entries = 2; netf = true }
  ; "cond_pkg_v4", { Js_asic.Cond.chip with silicon = true; stamp_entries = 0; filt_entries = 2; netf = true; cascade = true }
  ]
;;

let () =
  let dir = Sys.argv.(1) in
  List.iter
    (fun (name, p) ->
      let module U = Js_asic.Cond.Make (struct
          let p = p
        end)
      in
      let module C = Circuit.With_interface (U.I) (U.O) in
      Out_channel.with_open_text (Filename.concat dir (name ^ ".v")) (fun oc ->
        Rtl.output ~output_mode:(To_channel oc) Verilog (C.create_exn ~name U.create)))
    variants
;;
