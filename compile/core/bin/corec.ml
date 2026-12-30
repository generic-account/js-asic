(* corec [-cert DIR] [BOARD ...]: each board's core instances compiled
   (words, slots vs today's), the image's fit; -cert: each core
   instance's certificate (Core_cert) in DIR *)
open Jscompile
module CB = Jscore_compile.Core_barrel

let sl = function Some k -> string_of_int k | None -> ">8"

let () =
  let rec args cert = function "-cert" :: d :: r -> args (Some d) r | x :: r -> let c, l = args cert r in (c, x :: l) | [] -> (cert, []) in
  let cert, only = args None (List.tl (Array.to_list Sys.argv)) in
  List.iter
    (fun (name, p) ->
      if only = [] || List.mem name only then
        let ir = Protodsl.Proto.ir p in
        if List.exists (fun (ii : Protodsl.Ir.instance) -> Jscore_boards.Registry.find ii.process.p_name <> None) ir.instances then (
          let old = Barrel.compile_program name ir in
          let lookup (ii : Protodsl.Ir.instance) =
            match Jscore_boards.Registry.find ii.process.p_name with
            | Some r -> let pr = r.make () in if CB.matches ii pr then Some (pr, r.min_period) else None
            | None -> None
          in
          let l, bank, rows = CB.compile_program ~lookup ~board:name ir old in
          List.iter2
            (fun (ii : Protodsl.Ir.instance) (((ci : Barrel.inst), c), (bi : Barrel.inst)) ->
              match (c : CB.compiled option) with
              | None -> (match ci.error with Some m when lookup ii <> None -> Printf.printf "%-12s %-16s ERROR %s\n" name ii.i_name m | _ -> ())
              | Some c ->
                  let pr = fst (Option.get (lookup ii)) in
                  Printf.printf "%-12s %-16s core stmts %4d words %4d slots %-3s | today words %4d slots %-3s%s%s\n" name ii.i_name (Jscore_compile.Core_lower.count_stmts pr)
                    c.inst.a_words (sl c.slots) bi.a_words (sl bi.slots_a)
                    (match c.inst.error with Some m -> "  ERROR " ^ m | None -> "")
                    (if c.why = "" then "" else "  (check " ^ c.why ^ ")");
                  (match (cert, c.prog) with
                  | Some dir, Some pg -> ignore (Jscore_compile.Core_cert.write ~dir ~board:name ~instance:ii.i_name ~process:ii.process.p_name ?slots:c.slots pg)
                  | _ -> ());
                  (match c.prog with
                  | Some pg when Sys.getenv_opt "LIST" <> None ->
                      List.iter (fun (r, h) -> Printf.printf "     %s %s\n" r h) pg.homes;
                      Array.iteri (fun i o -> Printf.printf "   %3d  %s\n" i (Js_asic.Bisa.show o)) pg.ops
                  | _ -> ()))
            ir.instances (List.combine l old);
          if bank <> [] then Printf.printf "%-12s bank: %d rows of %d\n" name rows (List.length bank);
          let core = List.map fst l in
          let fit (b : Barrel_image.built) = if b.problems = [] then Printf.sprintf "ok, %d words, %d slots" b.words b.slots_used else String.concat "; " b.problems in
          Printf.printf "%-12s image: core %s | today %s\n" name
            (fit (Barrel_image.of_program ~bank ~board:name ir core)) (fit (Barrel_image.of_program ~board:name ir old))))
    All_boards.all
