(* Running one program on both sides; shrinking a mismatch. *)
module EI = E2e.Interp
module B = Hardcaml.Bits

type outcome =
  | Refused_checker of string
  | Refused_compile of string
  | Unsupported of string
  | Pass
  | Mismatch of string
  | Crash of string

let one_line s = String.map (fun c -> if c = '\n' then ' ' else c) s
let short s = let s = one_line s in if String.length s > 300 then String.sub s 0 300 ^ "..." else s

(* the bench: uo0 -> ui0, uo1 -> ui1, uo2 -> ui2 (loopbacks), uio0 alone (pull-up) *)
let nets = [ [ 8; 0 ]; [ 9; 1 ]; [ 10; 2 ]; [ 16 ] ]
let cap = 40_000
let tail = 400

let uses_reg (_ : Ast.prog) (pc : Ast.proc) n =
  let body = Show.steps 1 pc.body in
  let re = Str.regexp ("\\b" ^ n ^ "\\b") in
  try ignore (Str.search_forward re body 0); true with Not_found -> false

(* the checker and the compiler only (no simulation): Pass if both accept *)
let dry name (p : Ast.prog) =
  match Build.program name p with
  | exception Invalid_argument m -> Refused_checker m
  | exception Failure m -> Refused_checker m
  | ir -> (
      try
        let insts = Jscompile.Barrel.compile_program ir.prog_name ir in
        let b = Jscompile.Barrel_image.of_program ~board:ir.prog_name ir insts in
        if b.problems = [] then Pass else Refused_compile ("image: " ^ String.concat "; " b.problems)
      with e -> Refused_compile ("compile: " ^ Printexc.to_string e))

let run ?(trace_dir : string option) name (p : Ast.prog) =
  match Build.program name p with
  | exception Invalid_argument m -> Refused_checker m
  | exception Failure m -> Refused_checker m
  | exception e -> Crash ("checker: " ^ Printexc.to_string e)
  | ir -> (
      EI.begin_test name;
      let cleanup () =
        EI.chips := [];
        Hashtbl.reset EI.images
      in
      let c = EI.create ir in
      match c.EI.rtl with
      | None ->
          let n = c.EI.note in
          cleanup ();
          Refused_compile n
      | Some _ -> (
          try
            List.iter
              (fun (pc : Ast.proc) ->
                List.iter (fun (n, v) -> if uses_reg p pc n then EI.write c pc.pname n (B.of_int ~width:(Ast.reg_width n) v)) p.host.writes;
                List.iter
                  (fun (ch, vs) -> if uses_reg p pc ch then List.iter (fun v -> ignore (EI.push c pc.pname ch (B.of_int ~width:8 v))) vs)
                  p.host.pushes)
              p.procs;
            List.iter (fun (pc : Ast.proc) -> EI.start c pc.pname (pc.pname ^ "_t0")) p.procs;
            let step () =
              let outs = EI.outputs c in
              let lv = Array.map (fun o -> EI.resolve [ o ]) outs in
              List.iter (fun ends -> let v = EI.resolve (List.map (fun i -> outs.(i)) ends) in List.iter (fun i -> lv.(i) <- v) ends) nets;
              ignore (EI.step c lv)
            in
            let busy () = List.exists (fun (pc : Ast.proc) -> EI.status c pc.pname = EI.Busy) p.procs in
            let n = ref 0 in
            while busy () && !n < cap do step (); incr n done;
            for _ = 1 to tail do step () done;
            List.iter
              (fun (pc : Ast.proc) ->
                List.iter (fun r -> if uses_reg p pc r then ignore (EI.read c pc.pname r)) [ "r"; "rr" ];
                List.iter
                  (fun ch ->
                    if uses_reg p pc ch then
                      let rec drain () = match EI.pop c pc.pname ch with Some _ -> drain () | None -> () in
                      (* r4-fuzz3 (s12_186): a channel named only in
                         steps the build dropped (an unreachable state)
                         has no FIFO on either side *)
                      try drain () with Invalid_argument m when String.starts_with ~prefix:"no FIFO" m -> ())
                  [ "out"; "rout"; "rin" ])
              p.procs;
            let v, d = EI.result c in
            (match (trace_dir, c.EI.rtl) with
            | Some dir, Some r ->
                let f s t = Out_channel.with_open_text (Filename.concat dir (name ^ "." ^ s ^ ".trace")) (fun oc -> output_string oc (Protodsl.Trace.to_string t)) in
                f "interp" c.EI.itrace;
                f "rtl" r.E2e.Rtl.trace
            | _ -> ());
            cleanup ();
            match v with
            | "PASS" -> Pass
            | "SKIP" -> Refused_compile d
            | _ -> Mismatch d
          with
          | EI.Unsupported m -> cleanup (); Unsupported m
          | e -> cleanup (); Crash (Printexc.to_string e)))

(* the divergence's place: the pin or host call ("uo0", "pop pb rout", "fault", "RTL host") *)
let where d =
  match String.index_opt d '#' with
  | Some i -> String.trim (String.sub d 0 i)
  | None -> if String.length d >= 8 && String.sub d 0 8 = "RTL host" then "RTL host" else (try String.sub d 0 (String.index d ':') with Not_found -> d)

(* the divergence's kind: a change too many or too few, a level, or a
   time (a shrink keeps it: an end-of-transaction drive's 0-cycle pulse,
   which the reference never shows, is another finding on the same pin) *)
let kind d =
  let has s = try ignore (Str.search_forward (Str.regexp_string s) d 0); true with Not_found -> false in
  if has "no more changes" then "count" else if has "interval" || has "first change" || has "latency" then "time" else "other"

let shrink ~seed ~idx (p : Ast.prog) d0 =
  let w0 = (where d0, kind d0) in
  let where d = (where d, kind d) in
  let tries = ref 0 and budget = try int_of_string (Sys.getenv "FUZZ_SHRINK") with _ -> 150 in
  let still q =
    incr tries;
    match run (Printf.sprintf "s%d_%d_k%d" seed idx !tries) q with Mismatch d when where d = w0 -> Some d | _ -> None
  in
  let rec go p d =
    if !tries >= budget then (p, d)
    else
      let rec first = function
        | [] -> None
        | q :: rest -> if !tries >= budget then None else (match still q with Some d -> Some (q, d) | None -> first rest)
      in
      match first (Shrink.program p) with Some (q, d) -> go q d | None -> (p, d)
  in
  let p, d = go p d0 in
  (p, d, !tries)

