(* xcheck over the lang-ext benches' programs (dune). The benches first
   (their own checks are dsl/interp/test_ext's), then each program once. *)
let () =
  Test_ext.run ();
  let seen = Hashtbl.create 64 in
  let boards = List.filter (fun (n, _) -> if Hashtbl.mem seen n then false else (Hashtbl.add seen n (); true)) (List.rev !Harness.programs) in
  print_endline "\n=== xcheck over the lang-ext programs";
  Xcore.check_all boards
