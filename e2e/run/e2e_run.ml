(* e2e_run ARG ...: each ARG a kept scenario (a .scn file: Play) or
   gen:<registry name> (the program's generated bench: Gen); "gen" alone:
   every registered program's; "list": the generated cells' names;
   wit:<registry name>: the schedule check's witness replayed (Gen, W5g);
   cwit:<file>: the validator's witness (cc CC_WIT's <board>.<inst>.cwit)
   replayed (Gen, W11) *)
let () =
  List.iter
    (fun a ->
      if a = "list" then List.iter (fun k -> print_endline ("gen:" ^ k)) (E2e.Gen.keys ())
      else if a = "gen" then List.iter E2e.Gen.run (E2e.Gen.keys ())
      else if String.length a > 4 && String.sub a 0 4 = "gen:" then E2e.Gen.run (String.sub a 4 (String.length a - 4))
      else if String.length a > 4 && String.sub a 0 4 = "wit:" then E2e.Gen.run ~witness:true (String.sub a 4 (String.length a - 4))
      else if String.length a > 5 && String.sub a 0 5 = "cwit:" then (
        let f = String.sub a 5 (String.length a - 5) in
        (* the program's registry key: the file's key line (cc writes the
           certificate's process) *)
        let key = In_channel.with_open_text f (fun ic -> match In_channel.input_line ic with Some l when String.length l > 4 && String.sub l 0 4 = "key " -> String.sub l 4 (String.length l - 4) | _ -> failwith ("cwit: no key line in " ^ f)) in
        E2e.Gen.run ~cwit:f key)
      else E2e.Play.play a)
    (List.tl (Array.to_list Sys.argv))
