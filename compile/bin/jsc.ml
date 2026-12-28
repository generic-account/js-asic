(* jsc: compile every board of dsl/examples and dsl/fanout; print each
   instance's engine class, program words, configuration table sizes,
   per-step cycles, the cycle check and the real counts against the
   checker's estimates. An instance is not compiled if its real counts do
   not fit the class it is placed on (the reason is printed); then, or on
   a cycle difference or a verifier finding, jsc exits 1.
   jsc [-q] [-words NAME] [-image NAME] [-target T] [BOARD ...]
   -q: no per-step cycles; -words: list an instance's words; -image: its
   host image (address byte).
   -target engine (default): the engine microcode above; barrel-a /
   barrel-b: the barrel engine's ISA A or B (compile/barrel.ml): per
   instance its words, bits, slots and fit, then per multi-process board
   and per combo the program bits against the SRAM sizes; -words lists
   an instance's words; -where: each program's words by the construct
   that emitted them; -noopt: without the machine-level clean-up and the
   outliner (Barrel_opt, Barrel_outline); -emit DIR (barrel-a): each
   board's and combo's program image (hw/src/bhost.ml) as DIR/<name>.img
   and the fit table (Barrel_image.emit_all); -cert DIR (barrel-a): each
   instance's translation-validation certificate (compile/barrel_cert.ml;
   checked by verif/tv). Exits 1 if an instance does not compile or a
   word does not encode. *)
open Jscompile
module I = Js_asic.Isa
module C = Code

let pr = Printf.printf

let kind_name = function C.Run_step -> "step" | C.Setup -> "setup" | C.Frame_work -> "frame" | C.Timed_len -> "length"

let () =
  let verbose = ref false and where = ref false and cert = ref None in
  let emit = ref None in
  let quiet = ref false and words_of = ref [] and image_of = ref [] and boards = ref [] and target = ref "engine" in
  let rec args = function
    | "-q" :: r ->
        quiet := true;
        args r
    | "-words" :: n :: r ->
        words_of := n :: !words_of;
        args r
    | "-image" :: n :: r ->
        image_of := n :: !image_of;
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
  let selected = if !boards = [] then All_boards.all else List.filter (fun (n, _) -> List.mem n !boards) All_boards.by_name in
  (match !target with
  | "engine" -> ()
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
      if List.exists (fun (i : Barrel.inst) -> i.error <> None || i.roundtrip <> []) insts then exit 1;
      exit 0
  | t ->
      prerr_endline ("jsc: unknown target " ^ t ^ " (engine, barrel-a, barrel-b)");
      exit 2);
  let totals = ref [] in
  List.iter
    (fun (name, p) ->
      let ir = Protodsl.Proto.ir p in
      let summary = Protodsl.Proto.summary p in
      pr "=== %s\n" name;
      List.iter
        (fun (r : Compile.result) ->
          let est k = Option.value (List.assoc_opt k r.needs) ~default:(-1) in
          match r.out with
          | Error m ->
              pr "%s (%s): NOT COMPILED: %s\n" r.inst.i_name r.cls m;
              totals := (name, r.inst.i_name, None, est "program_words") :: !totals
          | Ok c ->
              let nw = List.length c.words in
              let pieces, saved = c.shared in
              totals := (name, r.inst.i_name, Some (nw, List.length c.mismatches, List.length c.violations), est "program_words") :: !totals;
              pr "%s (%s): %d words (estimate %d)%s; contexts %d (%d); on_entries %d (%d); sets %d (%d with the empty one); rf_words %d (%d); flags %d (%d); temps used %d/2 words, %d/2 flags\n"
                r.inst.i_name r.cls nw (est "program_words")
                (if pieces > 0 then Printf.sprintf ", %d called pieces saving %d" pieces saved else "")
                (List.length c.contexts) (est "contexts") (List.length c.ons) (est "on_entries") (List.length c.sets) (est "on_sets") c.env.rf_used
                (est "rf_words") c.env.flags_used (est "flags") (fst c.temps_used) (snd c.temps_used);
              pr "  tables:";
              List.iter
                (fun (t : Tables.table) ->
                  let used =
                    match t.name with
                    | "line slots" -> List.length c.env.lines
                    | "channels" -> List.length c.env.chans
                    | "contexts" -> List.length c.contexts
                    | "pins" -> Array.length c.env.pins
                    | "crc" -> List.length c.env.crcs
                    | "slots" -> List.length c.env.slots
                    | "stables" -> List.length c.env.stables
                    | "~on" -> List.length c.ons
                    | "sets" -> List.length c.sets
                    | "copies" -> List.fold_left (fun s (x : Protodsl.Ir.expr) -> s + Target.chunks x.width) 0 c.env.copies
                    | "entries" -> List.length c.entries
                    | _ -> 0
                  in
                  pr " %s %d/%d x%dB" t.name used (List.length t.entries) t.entry_bytes)
                c.image.tables;
              pr "\n  host image: %d byte writes (PROG %d, config %d)\n" (List.length c.image.writes) (8 * nw) (List.length c.image.writes - (8 * nw));
              let checked = List.filter (fun (r : C.record) -> r.words <> [] || r.checker <> 0) c.records in
              pr "  cycle check: %d records, %d differ from the checker\n" (List.length checked) (List.length c.mismatches);
              List.iter (fun (m : Compile.mismatch) -> pr "    DIFF %s (%s): checker %d, words %d\n" m.m_what (kind_name m.m_kind) m.checker m.words) c.mismatches;
              List.iter (fun v -> pr "    VERIFY %s\n" v) c.violations;
              List.iter (fun i -> pr "    ISSUE %s\n" i) c.lower.issues;
              if not !quiet then (
                (* per-step cycles, by transaction *)
                let by = Hashtbl.create 8 and order = ref [] in
                List.iter
                  (fun (r : C.record) ->
                    if r.words <> [] || r.checker <> 0 then
                      let tr, what = match String.index_opt r.what ':' with Some i -> (String.sub r.what 0 i, String.sub r.what (i + 2) (String.length r.what - i - 2)) | None -> ("", r.what) in
                      if not (Hashtbl.mem by tr) then order := !order @ [ tr ];
                      Hashtbl.replace by tr (Option.value (Hashtbl.find_opt by tr) ~default:[] @ [ Printf.sprintf "%s=%d" what (if r.kind = C.Timed_len then r.checker else r.expect) ]))
                  c.records;
                List.iter (fun tr -> pr "  %s: %s\n" tr (String.concat ", " (Hashtbl.find by tr))) !order);
              if List.mem r.inst.i_name !words_of then (
                List.iteri (fun i w -> pr "    %3d %016Lx %s\n" i (List.nth c.encoded i) (I.show w)) c.words;
                List.iteri
                  (fun i (_, inp, t) ->
                    pr "    stable%d := stable (%s) %s\n" i (I.show_cond inp)
                      (match t with Protodsl.Ir.Cycles k -> string_of_int k | Cycles_of _ -> "run-time"))
                  c.env.stables);
              if List.mem r.inst.i_name !image_of then List.iter (fun (a, b) -> pr "    %05x %02x\n" a b) c.image.writes)
        (Compile.program ~summary ir))
    selected;
  pr "=== real program words against the checker's estimate\n";
  List.iter
    (fun (b, i, r, e) ->
      match r with
      | Some (w, m, v) -> pr "%-14s %-18s %4d %4d%s%s\n" b i w e (if m > 0 then Printf.sprintf "  %d cycle diffs" m else "") (if v > 0 then Printf.sprintf "  %d verifier" v else "")
      | None -> pr "%-14s %-18s    - %4d  not compiled\n" b i e)
    (List.rev !totals);
  (* an instance that does not compile (or fit its class), or whose cycles
     or words break a rule, fails the run *)
  if List.exists (fun (_, _, r, _) -> match r with None -> true | Some (_, m, v) -> m > 0 || v > 0) !totals then exit 1
