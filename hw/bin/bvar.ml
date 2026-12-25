(* area study: bvar.exe DIR NAME [what...]: the barrel chip (and blocks) of
   the current env params as DIR/NAME.v (what: chip barrel bchan cond rf) *)
open Hardcaml

let write dir name circuit =
  Out_channel.with_open_text (Filename.concat dir (name ^ ".v")) (fun oc ->
    Rtl.output ~output_mode:(To_channel oc) Verilog circuit)

let () =
  let dir = Sys.argv.(1) and nm = Sys.argv.(2) in
  let what = Array.to_list (Array.sub Sys.argv 3 (Array.length Sys.argv - 3)) in
  let what = if what = [] then [ "chip" ] else what in
  Js_asic.Sram.silicon (fun () ->
    List.iter
      (function
        | "chip" ->
          let module C = Circuit.With_interface (Js_asic.Top.I) (Js_asic.Top.O) in
          write dir nm (C.create_exn ~name:nm Js_asic.Bchip.create)
        | "barrel" ->
          let module C = Circuit.With_interface (Js_asic.Barrel.I) (Js_asic.Barrel.O) in
          let n = nm ^ "_barrel" in
          write dir n (C.create_exn ~name:n Js_asic.Barrel.create)
        | "bchan" ->
          let module C = Circuit.With_interface (Js_asic.Bchan.I) (Js_asic.Bchan.O) in
          let n = nm ^ "_bchan" in
          write dir n (C.create_exn ~name:n Js_asic.Bchan.create)
        | "cond" ->
          let module U = Js_asic.Cond.Make (struct let p = Js_asic.Bchip.cond_params () end) in
          let module C = Circuit.With_interface (U.I) (U.O) in
          let n = nm ^ "_cond" in
          write dir n (C.create_exn ~name:n U.create)
        | c when String.length c > 6 && String.sub c 0 6 = "tport_" ->
          let cls = match String.sub c 6 (String.length c - 6) with
            | "ui" -> Js_asic.Bchip.Ui | "uo" -> Uo | "uio" -> Uio | _ -> Lead in
          let module T = Js_asic.Tport.Make (struct let p = Js_asic.Bchip.params ~silicon:true cls end) in
          let module C = Circuit.With_interface (T.I) (T.O) in
          let n = nm ^ "_" ^ c in
          write dir n (C.create_exn ~name:n T.create)
        | "rf" ->
          let open Hardcaml.Signal in
          let i n w = input n w in
          let clock = i "clock" 1 and reset = i "reset" 1 in
          let pq, wq =
            Js_asic.Barrel.regfile ~clock ~reset ~we_lo:(i "we_lo" 1) ~we_hi:(i "we_hi" 1)
              ~wpair:(i "wpair" 5) ~wdata:(i "wdata" 32) ~rpair:(i "rpair" 5) ~rword:(i "rword" 6)
          in
          let n = nm ^ "_rf" in
          write dir n (Circuit.create_exn ~name:n [ output "pq" pq; output "wq" wq ])
        | "dec" ->
          let open Hardcaml.Signal in
          let ctl = Js_asic.Bdecode.decode (input "w" 32) in
          let outs = Js_asic.Bdecode.Ctl.to_list (Js_asic.Bdecode.Ctl.map2 Js_asic.Bdecode.Ctl.port_names ctl ~f:(fun n s -> output ("o_" ^ n) s)) in
          let n = nm ^ "_dec" in
          write dir n (Circuit.create_exn ~name:n outs)
        | w -> failwith w)
      what)
