(* jsc: compile every board of dsl/examples and dsl/fanout for the barrel
   engine's ISA A (compile/barrel.ml) and print, per instance, its
   words, bits, slots and fit, then per multi-process board and per combo
   the program bits against the SRAM sizes.
   jsc [-target barrel-a] [-q] [-v] [-words NAME] [-where]
       [-noopt] [-emit DIR] [-caps LIST] [-cert DIR] [BOARD ...]
   -target: barrel-a, the only one (ISA B was deleted in round 4); -words lists an instance's words;
   -where: each program's words by the construct that emitted them;
   -noopt: without the machine-level clean-up and the outliner
   (Barrel_opt, Barrel_outline); -emit DIR: each board's and
   combo's program image (hw/src/bhost.ml) as DIR/<name>.img and the fit
   table (Barrel_image.emit_all); -caps LIST: with -emit, the images
   with capabilities added to the chip's (Barrel_caps: copy, rewind,
   bytes, thresh, all; default the chip's own, its package's tokens); -cert DIR: each instance's
   translation-validation certificate (compile/barrel_cert.ml; checked by
   verif/tv). Exits 1 if an instance does not compile or a word does not
   encode. *)
open Jscompile

let () =
  let verbose = ref false and where = ref false and cert = ref None in
  let emit = ref None and caps = ref Barrel_caps.chip in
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
    | "-caps" :: s :: r ->
        caps := Barrel_caps.(union chip (of_string s));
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
  | "barrel-a" | "barrel" ->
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
      Barrel.report ~words_of:!words_of ~verbose:(not !quiet && !verbose) ~where:!where insts;
      Option.iter (fun dir -> Barrel_image.emit_all ~caps:!caps ~dir compiled) !emit;
      if List.exists (fun (i : Barrel.inst) -> i.error <> None || i.roundtrip <> []) insts then exit 1
  | t ->
      prerr_endline ("jsc: unknown target " ^ t ^ " (barrel-a)");
      exit 2
