(* corec [-cert DIR] [BOARD ...]: each core board (Registry.boards: every
   registered program alone, and the boards of several; the held-out
   protocols' with HELDOUT=1, or named) compiled by the
   core compiler: per instance its statements, words and slots; the
   image's fit. -cert: each instance's certificate (Core_cert) in DIR,
   named by the program's registry name (verif/cert/cc.ml finds the
   program there). LIST=1: the code. At the end the two lists (refused
   with witness, tool gap: [print_lists]; with BOARD args only if
   CORE_LISTS=1); WITNESS=1: each refusal's witness and its replay; -lists FILE: the lists of a saved run; -list: the
   boards. *)
open Jscompile
module CB = Jscore_compile.Core_barrel
module Reg = Jscore_boards.Registry

let sl = function Some k -> string_of_int k | None -> ">8"

(* The two lists (W5g, the owner's rule: a refusal only for a real
   reason): the instances the schedule check refused with a witness (a
   miss at 8 slots), and those it could not check (a tool gap: its
   classes). From corec's own lines, so a saved run (-lists FILE) gives
   them too; a line of a run before W5g ("check at 8 slots (the most):
   why") is classed by its reason as Core_time raises it. *)
let gap_words = [ "state budget"; "cannot follow"; "has no bound"; "can be"; "a Config while"; "CALL inside"; "RET outside"; "while a repeating word runs"; "across"; "a repeating word of a run-time"; "while another port's is open"; "with an until end"; "with no read item" ]

let contains s w = let n = String.length w in let rec go i = i + n <= String.length s && (String.sub s i n = w || go (i + 1)) in go 0

let after s w = let n = String.length w in let rec go i = if i + n > String.length s then None else if String.sub s i n = w then Some (String.sub s (i + n) (String.length s - i - n)) else go (i + 1) in go 0

let classify line =
  match after line "UNCHECKED (" with
  | None -> None
  | Some r -> (
      match after r "check tool gap (" with
      | Some g -> Some (`Gap (String.sub g 0 (String.index g ')')))
      | None ->
          if contains r "check refused with witness" then Some `Refused
          else
            match List.find_opt (contains r) gap_words with
            | Some "state budget" -> Some (`Gap "state budget")
            | Some w -> Some (`Gap (if List.mem w [ "cannot follow"; "has no bound"; "can be" ] then "value not followed" else "form not followed"))
            | None -> Some `Refused)

let print_lists lines =
  let ins = List.filter_map (fun l -> match (classify l, String.split_on_char ' ' l |> List.filter (( <> ) "")) with Some c, b :: i :: _ -> Some (b ^ "/" ^ i, c) | _ -> None) lines in
  let refused = List.filter_map (fun (n, c) -> if c = `Refused then Some n else None) ins in
  let gaps = List.filter_map (fun (n, c) -> match c with `Gap g -> Some (n ^ " (" ^ g ^ ")") | _ -> None) ins in
  Printf.printf "--- refused with witness: %d\n" (List.length refused);
  List.iter (Printf.printf "  %s\n") refused;
  Printf.printf "--- tool gap (UNCHECKED): %d\n" (List.length gaps);
  List.iter (Printf.printf "  %s\n") gaps

let () =
  let rec args cert = function "-cert" :: d :: r -> args (Some d) r | x :: r -> let c, l = args cert r in (c, x :: l) | [] -> (cert, []) in
  let cert, only = args None (List.tl (Array.to_list Sys.argv)) in
  (* -list: the boards' names, one a line (a sweep splits them) *)
  if only = [ "-list" ] then (List.iter (fun (b : Jscore.Board.t) -> print_endline b.b_name) Reg.boards; exit 0);
  (match only with [ "-lists"; f ] -> print_lists (In_channel.with_open_text f In_channel.input_lines); exit 0 | _ -> ());
  let lines = ref [] in
  List.iter
    (fun (b : Jscore.Board.t) ->
      let name = b.b_name in
      if only = [] || List.mem name only then (
        let l, bank, rows = CB.compile_board ~min_period:Reg.min_period b in
        List.iter2
          (fun (i : Jscore.Board.inst) (_, (c : CB.compiled)) ->
            let line =
              Printf.sprintf "%-24s %-16s core stmts %4d words %4d slots %-3s%s%s" name i.name (Jscore_compile.Core_lower.count_stmts i.pr) c.inst.a_words (sl c.slots)
                (match c.inst.error with Some m -> "  ERROR " ^ m | None -> "")
                (match c.inst.unchecked with Some w -> "  UNCHECKED (the image runs it at " ^ sl c.inst.alone_a ^ " slots; check " ^ w ^ ")" | None -> if c.why = "" then "" else "  (check " ^ c.why ^ ")")
            in
            print_endline line;
            lines := line :: !lines;
            (* WITNESS=1: a refusal's witness, and its replay alone (Core_time.replay) *)
            (match (c.witness, c.prog) with
            | Some w, Some pg when Sys.getenv_opt "WITNESS" <> None ->
                print_string (Jscore_compile.Core_time.show_witness pg w);
                Printf.printf "  replay: %s\n%!" (match Jscore_compile.Core_time.replay pg w with Ok _ -> "the miss again (REPLAYED)" | Error e -> "NOT REPLAYED: " ^ e)
            | _ -> ());
            (match (cert, c.prog) with
            | Some dir, Some pg -> ignore (Jscore_compile.Core_cert.write ~dir ~board:name ~instance:i.name ~process:i.key ?slots:c.slots ?take:c.take ?abort:c.abort ?inv:(Option.map (Jscore_compile.Core_inv.infer ~pr:i.pr pg) c.slots) pg)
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
    (if only = [] then Reg.boards else Reg.boards_all);
  (* a sweep of one board a process (tools/corec_all.sh) lists once, with -lists *)
  if only = [] || Sys.getenv_opt "CORE_LISTS" = Some "1" then print_lists (List.rev !lines)
