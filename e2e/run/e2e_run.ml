(* e2e_run ARG ...: each ARG a kept scenario (a .scn file: Play) or
   gen:<registry name> (the program's generated bench: Gen); "gen" alone:
   every registered program's; "list": the generated cells' names;
   wit:<registry name>: the schedule check's witness replayed (Gen, W5g) *)
let () =
  List.iter
    (fun a ->
      if a = "list" then List.iter (fun k -> print_endline ("gen:" ^ k)) (E2e.Gen.keys ())
      else if a = "gen" then List.iter E2e.Gen.run (E2e.Gen.keys ())
      else if String.length a > 4 && String.sub a 0 4 = "gen:" then E2e.Gen.run (String.sub a 4 (String.length a - 4))
      else if String.length a > 4 && String.sub a 0 4 = "wit:" then E2e.Gen.run ~witness:true (String.sub a 4 (String.length a - 4))
      else E2e.Play.play a)
    (List.tl (Array.to_list Sys.argv))
