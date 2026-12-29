(* Usage: CHIP_PKG=C uidmap.exe OUT_DIR -- OUT_DIR/barrel.v (silicon, as
   hw/bin/barrel_blocks.exe) and OUT_DIR/barrel.uid: per signal "uid
   names | frames", the frames its call stack has in hw/src (file:line,
   innermost first; Hardcaml caller ids, Full_trace). area-c.md item 2
   attributes the synthesized cells to these sites. *)
open Hardcaml

let () =
  Caller_id.set_mode Full_trace;
  let dir = Sys.argv.(1) in
  Js_asic.Sram.silicon (fun () ->
    let module C = Circuit.With_interface (Js_asic.Barrel.I) (Js_asic.Barrel.O) in
    let c = C.create_exn ~name:"barrel" Js_asic.Barrel.create in
    Out_channel.with_open_text (Filename.concat dir "barrel.v") (fun oc ->
      Rtl.output ~output_mode:(To_channel oc) Verilog c);
    Out_channel.with_open_text (Filename.concat dir "barrel.uid") (fun oc ->
      let rec atoms (s : Sexplib0.Sexp.t) =
        match s with Atom a -> [ a ] | List l -> List.concat_map atoms l
      in
      Signal_graph.iter (Circuit.signal_graph c) ~f:(fun s -> if not (Signal.is_empty s) then begin
        let frames =
          match Signal.Type.caller_id s with
          | None -> []
          | Some id ->
            List.filter
              (fun a ->
                let n = String.length a in
                n > 0 && (String.length a > 7 && String.sub a 0 7 = "hw/src/" || (try ignore (Str.search_forward (Str.regexp "hw/src/") a 0); true with Not_found -> false)))
              (atoms (Caller_id.sexp_of_t id))
        in
        Printf.fprintf oc "%s %s %s| %s\n"
          (Signal.Uid.to_string (Signal.uid s))
          (if Signal.Type.is_reg s then "reg" else if Signal.Type.is_inst s then "inst" else "-")
          (String.concat " " (Signal.names s))
          (String.concat " " frames) end)))
