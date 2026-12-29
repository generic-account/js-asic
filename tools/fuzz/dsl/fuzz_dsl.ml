(* DSL-level differential fuzzer: random programs (gen.ml), each through
   the checker (Proto, the barrel model), the compiler and image
   (compile/barrel*.ml, through e2e/), then both the reference
   interpreter and the barrel chip's RTL (e2e/interp.ml, e2e/rtl.ml) on a
   loopback bench; traces compared (dsl/src/trace.ml). A mismatch is
   shrunk (shrink.ml) to a smaller program that fails on the same pin or
   host call.

   fuzz_dsl.exe SEED N [-from I] [-only I] [-no-shrink] [-show] [-dry] [-engine]
   (-dry: the checker and compiler only; -from: programs I .. I+N-1; -only: program I; -show: print each
   program; -engine: check for the engine target, not the barrel's)
   Program i of seed s is Random.State.make [| s; i |]: deterministic per
   (seed, index). FUZZ_OUT=dir (default _build/fuzz-dsl): per mismatch
   s<seed>_<i>.orig.ml, .min.ml, .div (and both traces of the minimal
   program); summary.txt. Run with BARREL_VARIANT=C (make fuzz-dsl). *)
open Fuzz_dsl_lib
module EI = E2e.Interp
open Runner

let bench_note = "uo0 -> ui0, uo1 -> ui1 and uo2 -> ui2 looped back, uio0 on a pull-up; run until every instance ends (at most 40000 cycles) + 400; then read r / rr, drain out / rout"

let () =
  let args = Array.to_list Sys.argv |> List.tl in
  let flag f = List.mem f args in
  let rec opt k = function x :: v :: _ when x = k -> Some v | _ :: r -> opt k r | [] -> None in
  let pos = List.filter (fun a -> a.[0] <> '-' && not (List.exists (fun k -> opt k args = Some a) [ "-only"; "-from" ])) args in
  let seed, n = match pos with s :: n :: _ -> (int_of_string s, int_of_string n) | [ s ] -> (int_of_string s, 100) | [] -> (1, 100) in
  let only = Option.map int_of_string (opt "-only" args) in
  if not (flag "-engine") then Protodsl.Proto.target := Protodsl.Proto.Barrel { sram_words = Protodsl.Proto.default_sram_words };
  let out = Option.value (Sys.getenv_opt "FUZZ_OUT") ~default:"_build/fuzz-dsl" in
  ignore (Sys.command ("mkdir -p " ^ Filename.quote out));
  let summary = open_out_gen [ Open_append; Open_creat ] 0o644 (Filename.concat out "summary.txt") in
  let log fmt = Printf.ksprintf (fun s -> print_string s; output_string summary s; flush stdout; flush summary) fmt in
  let counts = Hashtbl.create 8 in
  let bump k = Hashtbl.replace counts k (1 + Option.value ~default:0 (Hashtbl.find_opt counts k)) in
  let from = Option.fold ~none:0 ~some:int_of_string (opt "-from" args) in
  let idxs = match only with Some i -> [ i ] | None -> List.init n (fun k -> from + k) in
  List.iter
    (fun i ->
      let rs = Random.State.make [| seed; i |] in
      let p = Gen.program rs in
      let name = Printf.sprintf "s%d_%d" seed i in
      if flag "-show" then print_string (Show.program ~bench:bench_note p);
      let kind = if List.length p.procs = 2 then "pair" else "single" in
      let t0 = Unix.gettimeofday () in
      let o = if flag "-dry" then dry name p else run name p in
      let dt = Unix.gettimeofday () -. t0 in
      let file ext s = Out_channel.with_open_text (Filename.concat out (name ^ ext)) (fun oc -> output_string oc s) in
      match o with
      | Refused_checker m -> bump "refused_checker"; log "%s %s refused-checker %.1fs %s\n" name kind dt (short m)
      | Refused_compile m -> bump "refused_compile"; log "%s %s refused-compile %.1fs %s\n" name kind dt (short m)
      | Unsupported m -> bump "unsupported"; log "%s %s unsupported %s\n" name kind (short m)
      | Crash m -> bump "crash"; log "%s %s CRASH %s\n" name kind (short m); file ".crash.ml" (Show.program ~bench:bench_note p)
      | Pass -> bump "pass"; log "%s %s pass %.1fs (%d steps)\n" name kind dt (Ast.count_steps (List.concat_map (fun (q : Ast.proc) -> q.body) p.procs))
      | Mismatch d ->
          bump "mismatch";
          log "%s %s MISMATCH %.1fs %s\n" name kind dt (short d);
          file ".orig.ml" (Show.program ~bench:bench_note p);
          file ".div" (d ^ "\n");
          if not (flag "-no-shrink") then (
            let q, d', tries = shrink ~seed ~idx:i p d in
            file ".min.ml" (Show.program ~bench:bench_note q);
            file ".min.div" (d' ^ "\n");
            ignore (run ~trace_dir:out (name ^ "_min") q);
            log "%s shrunk in %d runs to %d steps: %s\n" name tries
              (Ast.count_steps (List.concat_map (fun (q : Ast.proc) -> q.body) q.procs))
              (short d')))
    idxs;
  let get k = Option.value ~default:0 (Hashtbl.find_opt counts k) in
  log "== seed %d: %d programs: %d pass, %d mismatch, %d refused by the checker, %d refused by the compiler/image, %d unsupported, %d crash\n" seed
    (List.length idxs) (get "pass") (get "mismatch") (get "refused_checker") (get "refused_compile") (get "unsupported") (get "crash");
  close_out summary;
  (* the e2e harness's at_exit report: nothing left to report *)
  EI.chips := []
