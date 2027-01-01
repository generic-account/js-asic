(* oracle.exe: the OCaml side of the independent-oracle checks.

     oracle.exe capture DIR [TEST..]      the board tests (the kept scenarios, e2e/scenarios), a trace each
     oracle.exe gen DIR SCEN N SEED       N randomised cases of scenario SCEN
     oracle.exe gencase DIR SCEN K SEED   case K alone
     oracle.exe serve PROGRAM             the cosim server (Serve), stdin/stdout
     oracle.exe list                      the board tests, scenarios and serve programs *)

(* the board tests: the kept scenarios (ORACLE_SCENARIOS: their directory,
   default e2e/scenarios) *)
let () = Option.iter (fun d -> Capture.dir := d) (Sys.getenv_opt "ORACLE_SCENARIOS")
let board_tests () =
  Sys.readdir !Capture.dir |> Array.to_list |> List.filter (fun f -> Filename.check_suffix f ".scn") |> List.map Filename.chop_extension |> List.sort compare
  |> List.map (fun n -> (n, fun () -> Capture.run n))
let () = ignore (module Scens : Scens.E)

let quiet f =
  (* the board tests print their checks; keep stdout for our summary *)
  let saved = Unix.dup Unix.stdout in
  let null = Unix.openfile "/dev/null" [ Unix.O_WRONLY ] 0 in
  flush stdout;
  Unix.dup2 null Unix.stdout;
  Fun.protect f ~finally:(fun () ->
      flush stdout;
      Unix.dup2 saved Unix.stdout;
      Unix.close null;
      Unix.close saved)

let () =
  match Array.to_list Sys.argv |> List.tl with
  | "capture" :: dir :: only ->
      List.iter
        (fun (n, f) ->
          if only = [] || List.mem n only then begin
            let status, fails = quiet (fun () -> Tap.run ~dir ~test:n f) in
            Printf.printf "%s %s %d\n%!" n (if status = "ok" then "ok" else "exception") fails
          end)
        (board_tests ())
  | [ "gen"; dir; name; n; seed ] -> (
      match List.assoc_opt name !Scen.all with
      | None -> prerr_endline ("no scenario " ^ name); exit 2
      | Some g ->
          for case = 1 to int_of_string n do
            let st = Random.State.make [| int_of_string seed; case; Hashtbl.hash name |] in
            let status, fails = quiet (fun () -> Tap.run ~dir ~test:name ~case (fun () -> g st)) in
            if status <> "ok" then Printf.printf "%s case %d: %s\n%!" name case status;
            ignore fails
          done)
  | [ "gencase"; dir; name; case; seed ] -> (
      (* case k alone (as gen's k-th: the same random state), for parallel runs (traces.sh) *)
      match List.assoc_opt name !Scen.all with
      | None -> prerr_endline ("no scenario " ^ name); exit 2
      | Some g ->
          let case = int_of_string case in
          let st = Random.State.make [| int_of_string seed; case; Hashtbl.hash name |] in
          let status, _ = quiet (fun () -> Tap.run ~dir ~test:name ~case (fun () -> g st)) in
          if status <> "ok" then Printf.printf "%s case %d: %s\n%!" name case status)
  | [ "serve"; prog ] -> Serve.main prog
  | [ "list" ] ->
      List.iter (fun (n, _) -> Printf.printf "test %s\n" n) (board_tests ());
      List.iter (fun (n, _) -> Printf.printf "scen %s\n" n) !Scen.all;
      List.iter (fun (n, _) -> Printf.printf "serve %s\n" n) !Serve.programs
  | _ ->
      prerr_endline "usage: oracle.exe capture DIR [TEST..] | gen DIR SCEN N SEED | serve PROGRAM | list";
      exit 2
