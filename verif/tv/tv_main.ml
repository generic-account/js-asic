(* tv: translation validation (layer 2, docs/verification.md).
     tv [-v] CERT_DIR [INSTANCE ...]
   Checks every certificate in CERT_DIR (jsc -target barrel-a -cert
   CERT_DIR) against its board's IR, rebuilt here from the DSL sources;
   INSTANCE filters by "<board>.<instance>" prefix. Exits 1 on a refuted or
   unknown obligation. *)
module R = Jsverif.Report

let boards = All_boards.all @ Verif_boards.all

(* tv -gen DIR [BOARD ...]: certificates for boards jsc does not list (the
   verif boards), by the same code jsc -cert runs *)
let gen dir names =
  Jscompile.Barrel_cert.enabled := true;
  List.iter
    (fun (name, prog) ->
      if names = [] || List.mem name names then
        let ir = Protodsl.Proto.ir prog in
        let insts = Jscompile.Barrel.compile_program name ir in
        List.iter (fun (ii : Protodsl.Ir.instance) -> List.iter (fun (i : Jscompile.Barrel.inst) -> if i.name = ii.i_name then (match i.error with Some m -> Printf.printf "%s/%s: NOT COMPILED: %s\n" name i.name m | None -> Jscompile.Barrel_cert.write ~dir ii i)) insts) ir.instances)
    boards

(* tv -mutants CERT: teeth. Each op the checker should see a change in
   (an immediate, a register, a bit count, a condition, a pin level, an
   error code) is changed in turn; each mutant must be refuted. Prints the
   survivors (a survivor is a gap in the obligations, or an equivalent
   mutant). *)
let mutants file =
  let module B = Js_asic.Bisa in
  let cert = Cert.read file in
  let prog = List.assoc cert.board boards in
  let ir = Protodsl.Proto.ir prog in
  let inst = List.find (fun (i : Protodsl.Ir.instance) -> i.i_name = cert.instance) ir.instances in
  let mutate (o : B.op) : B.op option =
    match o with
    | Ldi r -> Some (Ldi { r with imm = r.imm lxor 1 })
    | Alu ({ f = EXT | INS | BREV | SET | PAR; _ } as r) -> Some (Alu { r with aux = r.aux lxor 1 })
    | Alu ({ b = I i; _ } as r) -> Some (Alu { r with b = I (i lxor 1) })
    | Alu ({ b = R x; _ } as r) -> Some (Alu { r with b = R ((x + 1) mod 8) })
    | Bi r -> Some (Bi { r with imm = r.imm lxor 1 })
    | B ({ cc = Z; _ } as r) -> Some (B { r with cc = NZ })
    | B ({ cc = NZ; _ } as r) -> Some (B { r with cc = Z })
    | B ({ cc = P; _ } as r) -> Some (B { r with cc = NP })
    | Out ({ f; _ } as r) when f.seg && f.tx -> Some (Out { r with f = { f with keep = not f.keep } }) (* a segment's level *)
    | Out ({ n = N k; _ } as r) when k > 1 -> Some (Out { r with n = N (k - 1) })
    | Out r -> Some (Out { r with r = (r.r + 1) mod 8 })
    | In ({ n = N k; _ } as r) when k > 1 -> Some (In { r with n = N (k - 1) })
    | Drv r -> Some (Drv { r with level = (r.level + 1) mod 3 })
    | Fail r -> Some (Fail { e = r.e + 1 })
    | Push r -> Some (Push { r with rd = (r.rd + 1) mod 8 })
    | _ -> None
  in
  let solver = Jsverif.Smt.Solver.create () in
  let total = ref 0 and killed = ref 0 in
  Array.iteri
    (fun a o ->
      match mutate o with
      | _ when (match Sys.getenv_opt "TV_MUT_AT" with Some x -> not (List.mem (string_of_int a) (String.split_on_char (Char.chr 44) x)) | None -> false) -> ()
      | None -> ()
      | Some o' ->
          incr total;
          let ops = Array.copy cert.ops in
          ops.(a) <- o';
          let rs = try Tv.run_instance solver { cert with ops } inst with e -> Printf.printf "  (mutant @%d: %s)\n" a (Printexc.to_string e); [] in
          if Sys.getenv_opt "TV_MUT_AT" <> None then List.iter (R.print stdout) rs;
          let dead = List.exists (fun (r : R.t) -> match r.status with R.Refuted _ -> true | _ -> false) rs in
          if dead then incr killed else Printf.printf "survivor @%d: %s -> %s\n%!" a (Js_asic.Bisa.show o) (Js_asic.Bisa.show o'))
    cert.ops;
  Jsverif.Smt.Solver.close solver;
  Printf.printf "%s/%s: %d of %d mutants refuted\n" cert.board cert.instance !killed !total

let () =
  (match List.tl (Array.to_list Sys.argv) with
  | "-gen" :: dir :: names -> gen dir names; exit 0
  | [ "-mutants"; file ] -> mutants file; exit 0
  | [ "-dis"; file ] ->
      let c = Cert.read file in
      Array.iteri (fun a o -> Printf.printf "%4d %s\n" a (Js_asic.Bisa.show o)) c.ops;
      exit 0
  | _ -> ());
  let args = List.tl (Array.to_list Sys.argv) in
  let verbose = List.mem "-v" args in
  let args = List.filter (( <> ) "-v") args in
  let dir, only = match args with d :: o -> (d, o) | [] -> prerr_endline "tv [-v] CERT_DIR [INSTANCE ...]"; exit 2 in
  let rs = ref [] in
  let add r = R.print stdout r; flush stdout; rs := !rs @ [ r ] in
  (* the ISA semantics against barrel_check's interpreter *)
  let (bad, dt) = R.time Isa_sem.selftest in
  add { R.layer = "tv"; subject = "isa_sem"; claim = "symbolic ALU = barrel_check interpreter (random)"; bound = Printf.sprintf "%d ops x 400" (List.length Js_asic.Bisa.alu_ops); status = (if bad = [] then R.Proved else R.Refuted (String.concat "\n" (List.filteri (fun i _ -> i < 5) bad))); time = dt };
  let files = Sys.readdir dir |> Array.to_list |> List.filter (fun f -> Filename.check_suffix f ".cert") |> List.sort compare in
  let files = List.filter (fun f -> only = [] || List.exists (fun o -> String.starts_with ~prefix:o f) only) files in
  let solver = Jsverif.Smt.Solver.create () in
  List.iter
    (fun f ->
      let cert = Cert.read (Filename.concat dir f) in
      match List.assoc_opt cert.board boards with
      | None -> add { R.layer = "tv"; subject = cert.board ^ "/" ^ cert.instance; claim = "board known"; bound = ""; status = R.Refuted "no such board"; time = 0. }
      | Some prog -> (
          let ir = Protodsl.Proto.ir prog in
          match List.find_opt (fun (i : Protodsl.Ir.instance) -> i.i_name = cert.instance) ir.instances with
          | None -> add { R.layer = "tv"; subject = cert.board ^ "/" ^ cert.instance; claim = "instance known"; bound = ""; status = R.Refuted "no such instance"; time = 0. }
          | Some inst ->
              let log s = if verbose then prerr_endline s in
              (match Tv.run_instance ~log solver cert inst with
              | l -> List.iter add l
              | exception e -> add { R.layer = "tv"; subject = cert.board ^ "/" ^ cert.instance; claim = "checker ran"; bound = ""; status = R.Unknown (Printexc.to_string e); time = 0. })))
    files;
  Jsverif.Smt.Solver.close solver;
  R.summary stdout !rs;
  (* TV_XFAIL="board/instance ...": refutations already known (a compiler
     bug listed in docs/verification.md): reported, not failing the run *)
  let xfail = String.split_on_char ' ' (Option.value ~default:"" (Sys.getenv_opt "TV_XFAIL")) |> List.filter (( <> ) "") in
  let known r = List.mem r.R.subject xfail && match r.R.status with R.Refuted _ -> true | _ -> false in
  List.iter (fun r -> if known r then Printf.printf "XFAIL %s (a known bug, TV_XFAIL)\n" r.R.subject) !rs;
  List.iter (fun x -> if List.exists (fun r -> r.R.subject = x && r.R.claim <> "paths cut by the exploration bound" && r.R.status = R.Proved) !rs then Printf.printf "XPASS %s: proved now, drop it from TV_XFAIL\n" x) xfail;
  exit (if R.failed (List.filter (fun r -> not (known r)) !rs) then 1 else 0)
