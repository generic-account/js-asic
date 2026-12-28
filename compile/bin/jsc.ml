(* jsc: compile every board of dsl/examples and dsl/fanout for the barrel
   engine's ISA A (or B: compile/barrel.ml) and print, per instance, its
   words, bits, slots and fit, then per multi-process board and per combo
   the program bits against the SRAM sizes.
   jsc [-target barrel-a|barrel-b] [-q] [-v] [-words NAME] [-where]
       [-noopt] [-emit DIR] [-cert DIR] [BOARD ...]
   -target: the ISA (default barrel-a); -words lists an instance's words;
   -where: each program's words by the construct that emitted them;
   -noopt: without the machine-level clean-up and the outliner
   (Barrel_opt, Barrel_outline); -emit DIR (barrel-a): each board's and
   combo's program image (hw/src/bhost.ml) as DIR/<name>.img and the fit
   table (Barrel_image.emit_all); -cert DIR (barrel-a): each instance's
   translation-validation certificate (compile/barrel_cert.ml; checked by
   verif/tv). Exits 1 if an instance does not compile or a word does not
   encode. *)
open Jscompile

let () =
  let verbose = ref false and where = ref false and cert = ref None in
  let emit = ref None in
  let quiet = ref false and words_of = ref [] and boards = ref [] and target = ref "barrel-a" in
  let rec args = function
    | "-q" :: r ->
        quiet := true;
        args r
    | "-words" :: n :: r ->
        words_of := n :: !words_of;
        args r
    | "-v" :: r ->
        verbose := true;
        args r
    | "-where" :: r ->
        where := true;
        args r
    | "-noopt" :: r ->
        Barrel_lower.optimize := false;
        args r
    | "-emit" :: d :: r ->
        emit := Some d;
        args r
    | "-target" :: t :: r ->
        target := t;
        args r
    | "-cert" :: d :: r ->
        cert := Some d;
        args r
    | b :: r ->
        boards := b :: !boards;
        args r
    | [] -> ()
  in
  args (List.tl (Array.to_list Sys.argv));
  let selected = List.filter (fun (n, _) -> !boards = [] || List.mem n !boards) All_boards.all in
  match !target with
  | ("barrel-a" | "barrel-b") as t ->
      let isa = if t = "barrel-a" then Barrel.A else Barrel.B in
      if !cert <> None then Barrel_cert.enabled := true;
      let progs = List.map (fun (name, p) -> (name, Protodsl.Proto.ir p)) selected in
      let compiled = List.map (fun (name, ir) -> (name, ir, Barrel.compile_program name ir)) progs in
      let insts = List.concat_map (fun (_, _, l) -> l) compiled in
      Option.iter
        (fun dir ->
          List.iter
            (fun (name, (ir : Protodsl.Ir.program), l) ->
              List.iter
                (fun (ii : Protodsl.Ir.instance) ->
                  List.iter (fun (i : Barrel.inst) -> if i.board = name && i.name = ii.i_name then Barrel_cert.write ~dir ii i) l)
                ir.instances)
            compiled)
        !cert;
      Barrel.report ~words_of:!words_of ~verbose:(not !quiet && !verbose) ~where:!where isa insts;
      Option.iter (fun dir -> if isa = Barrel.A then Barrel_image.emit_all ~dir compiled) !emit;
      if List.exists (fun (i : Barrel.inst) -> i.error <> None || i.roundtrip <> []) insts then exit 1
  | t ->
      prerr_endline ("jsc: unknown target " ^ t ^ " (barrel-a, barrel-b)");
      exit 2
