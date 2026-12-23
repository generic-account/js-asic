(* The compiler's tests: golden words for one small program per isa.ml
   section 9 row (cases.ml), each with a clean cycle check and verifier;
   then every board of dsl/examples and dsl/fanout: compiled, its cycles
   as the checker's, the verifier clean.
   test_compile [-print]: -print writes the goldens of the current words. *)
open Jscompile
module I = Js_asic.Isa

let compile prog =
  match Compile.program prog with
  | [ { out = Ok c; _ } ] -> c
  | [ { out = Error m; _ } ] -> failwith m
  | _ -> failwith "one instance"

let failures = ref 0

let fail fmt =
  Printf.ksprintf
    (fun s ->
      incr failures;
      print_endline ("FAIL " ^ s))
    fmt

(* The checker's estimate is an upper bound of the real count. *)
let bound what (c : Compile.compiled) (p : Protodsl.Ir.process) =
  let est = Protodsl.Proto.Cost.program_words p in
  if List.length c.words > est then fail "%s: %d words, more than the checker's estimate %d" what (List.length c.words) est

let () =
  let print = Array.exists (( = ) "-print") Sys.argv in
  let show_est = Array.exists (( = ) "-est") Sys.argv in
  if print then print_endline "let goldens = [";
  List.iter
    (fun (name, row, steps) ->
      let prog = Cases.program steps in
      match compile prog with
      | exception (Failure m | Target.Unsupported m) -> fail "%s (%s): not compiled: %s" name row m
      | c ->
          let proc = (List.hd prog.instances).process in
          bound name c proc;
          if show_est then Printf.printf "%-12s real %3d est %3d\n" name (List.length c.words) (Protodsl.Proto.Cost.program_words proc);
          let ws = List.map I.show c.words in
          if print then (
            Printf.printf "  (%S, [\n" name;
            List.iter (fun w -> Printf.printf "    %S;\n" w) ws;
            print_endline "  ]);")
          else (
            (match List.assoc_opt name Golden.goldens with
            | None -> fail "%s: no golden" name
            | Some g ->
                if g <> ws then (
                  fail "%s (%s): words differ" name row;
                  List.iteri (fun i w -> Printf.printf "  %2d %s %s\n" i (if List.nth_opt g i = Some w then " " else "*") w) ws;
                  List.iteri (fun i w -> if i >= List.length ws then Printf.printf "  %2d - %s\n" i w) g));
            List.iter (fun (m : Compile.mismatch) -> fail "%s: %s: checker %d, words %d" name m.m_what m.checker m.words) c.mismatches;
            List.iter (fun v -> fail "%s: verifier: %s" name v) c.violations))
    Cases.cases;
  if print then print_endline "]"
  else (
    (* an instance that does not fit its class: not compiled, with the reason *)
    (let body = [ Protodsl.Ir.Assign (Cases.y, Cases.( +: ) Cases.p Cases.q); Assign (Cases.x, Cases.mux Cases.s [ Cases.a; Cases.b; Cases.a; Cases.b ]) ] in
     let prog = { (Cases.program body) with placed = [ ("t", "tiny") ] } in
     let tiny = List.find (fun (c : Protodsl.Chip.engine_class) -> c.name = "tiny") Protodsl.Chip.classes in
     let prog = { prog with engines = [ { tiny with rf_words = 10 } ] } in
     match Compile.program prog with
     | [ { out = Error m; _ } ] when String.length m > 0 -> if Array.exists (( = ) "-est") Sys.argv then print_endline ("misfit: " ^ m)
     | _ -> fail "an instance over its class's rf_words: compiled");
    (* every board: compiled, cycles as the checker's, verifier clean *)
    let n = ref 0 in
    List.iter
      (fun (board, p) ->
        List.iter
          (fun (r : Compile.result) ->
            incr n;
            match r.out with
            | Error m -> fail "%s %s: not compiled: %s" board r.inst.i_name m
            | Ok c ->
                bound (board ^ " " ^ r.inst.i_name) c r.inst.process;
                List.iter (fun (m : Compile.mismatch) -> fail "%s %s: %s: checker %d, words %d" board r.inst.i_name m.m_what m.checker m.words) c.mismatches;
                List.iter (fun v -> fail "%s %s: verifier: %s" board r.inst.i_name v) c.violations)
          (Compile.program (Protodsl.Proto.ir p)))
      All_boards.all;
    Printf.printf "%d cases, %d instances: %s\n" (List.length Cases.cases) !n (if !failures = 0 then "ok" else Printf.sprintf "%d failures" !failures);
    if !failures > 0 then exit 1)
