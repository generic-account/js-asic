(* xcheck over the lang-ext benches' programs (dune). The benches first
   (their own checks are dsl/interp/test_ext's), and the held-out
   protocols' programs (dsl/heldout: built, their benches not run), then
   each program once. *)
let () =
  Test_ext.run ();
  List.iter (fun build -> ignore (build ())) Heldout.programs;
  let seen = Hashtbl.create 64 in
  let boards = List.filter (fun (n, _) -> if Hashtbl.mem seen n then false else (Hashtbl.add seen n (); true)) (List.rev !Harness.programs) in
  print_endline "\n=== xcheck over the lang-ext programs";
  Xcore.check_all boards
