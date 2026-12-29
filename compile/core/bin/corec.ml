(* corec [BOARD ...]: dune file *)
open Jscompile
module CB = Jscore_compile.Core_barrel

let sl = function Some k -> string_of_int k | None -> ">8"

let () =
  let only = List.tl (Array.to_list Sys.argv) in
  List.iter
    (fun (name, p) ->
      if only = [] || List.mem name only then
        let ir = Protodsl.Proto.ir p in
        if List.exists (fun (ii : Protodsl.Ir.instance) -> Jscore_boards.Registry.find ii.process.p_name <> None) ir.instances then (
          let old = Barrel.compile_program name ir in
          let core =
            List.map2
              (fun (ii : Protodsl.Ir.instance) (bi : Barrel.inst) ->
                match Jscore_boards.Registry.find ii.process.p_name with
                | None -> bi
                | Some r when not (CB.matches ii (r.make ())) -> bi
                | Some r ->
                    let pr = r.make () in
                    let c = CB.compile ~min_period:r.min_period ~board:name ii pr in
                    Printf.printf "%-12s %-16s core stmts %4d words %4d slots %-3s | today words %4d slots %-3s%s%s\n" name ii.i_name (Jscore_compile.Core_lower.count_stmts pr)
                      c.inst.a_words (sl c.slots) bi.a_words (sl bi.slots_a)
                      (match c.inst.error with Some m -> "  ERROR " ^ m | None -> "")
                      (if c.why = "" then "" else "  (check at 8: " ^ c.why ^ ")");
                    (match c.prog with
                    | Some pg when Sys.getenv_opt "LIST" <> None ->
                        List.iter (fun (r, h) -> Printf.printf "     %s %s\n" r h) pg.homes;
                        Array.iteri (fun i o -> Printf.printf "   %3d  %s\n" i (Js_asic.Bisa.show o)) pg.ops
                    | _ -> ());
                    c.inst)
              ir.instances old
          in
          let fit (b : Barrel_image.built) = if b.problems = [] then Printf.sprintf "ok, %d words, %d slots" b.words b.slots_used else String.concat "; " b.problems in
          Printf.printf "%-12s image: core %s | today %s\n" name
            (fit (Barrel_image.of_program ~board:name ir core)) (fit (Barrel_image.of_program ~board:name ir old))))
    All_boards.all
