(* corec [-cert DIR] [BOARD ...]: each core board (Registry.boards: every
   registered program alone, and the boards of several; the held-out
   protocols' with HELDOUT=1, or named) compiled by the
   core compiler: per instance its statements, words and slots; the
   image's fit. -cert: each instance's certificate (Core_cert) in DIR,
   named by the program's registry name (verif/cert/cc.ml finds the
   program there). LIST=1: the code. *)
open Jscompile
module CB = Jscore_compile.Core_barrel
module Reg = Jscore_boards.Registry

let sl = function Some k -> string_of_int k | None -> ">8"

let () =
  let rec args cert = function "-cert" :: d :: r -> args (Some d) r | x :: r -> let c, l = args cert r in (c, x :: l) | [] -> (cert, []) in
  let cert, only = args None (List.tl (Array.to_list Sys.argv)) in
  List.iter
    (fun (b : Jscore.Board.t) ->
      let name = b.b_name in
      if only = [] || List.mem name only then (
        let l, bank, rows = CB.compile_board ~min_period:Reg.min_period b in
        List.iter2
          (fun (i : Jscore.Board.inst) (_, (c : CB.compiled)) ->
            Printf.printf "%-24s %-16s core stmts %4d words %4d slots %-3s%s%s\n" name i.name (Jscore_compile.Core_lower.count_stmts i.pr) c.inst.a_words (sl c.slots)
              (match c.inst.error with Some m -> "  ERROR " ^ m | None -> "")
              (match c.inst.unchecked with Some w -> "  UNCHECKED (the image runs it at " ^ sl c.inst.alone_a ^ " slots; check " ^ w ^ ")" | None -> if c.why = "" then "" else "  (check " ^ c.why ^ ")");
            (match (cert, c.prog) with
            | Some dir, Some pg -> ignore (Jscore_compile.Core_cert.write ~dir ~board:name ~instance:i.name ~process:i.key ?slots:c.slots ?take:c.take ?abort:c.abort pg)
            | _ -> ());
            match c.prog with
            | Some pg when Sys.getenv_opt "LIST" <> None ->
                List.iter (fun (r, h) -> Printf.printf "     %s %s\n" r h) pg.homes;
                Array.iteri (fun i o -> Printf.printf "   %3d  %s\n" i (Js_asic.Bisa.show o)) pg.ops
            | _ -> ())
          b.insts l;
        if bank <> [] then Printf.printf "%-24s bank: %d rows of %d\n" name rows (List.length bank);
        let built = Barrel_image.build ~bank ~board:name (List.map (fun (m, (c : CB.compiled)) -> (m, c.inst)) l) ~copies:[] in
        Printf.printf "%-24s image: %s\n%!" name
          (if built.problems = [] then Printf.sprintf "ok, %d words, %d slots" built.words built.slots_used else String.concat "; " built.problems)))
    (if only = [] then Reg.boards else Reg.boards_all)
