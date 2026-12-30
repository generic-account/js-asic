let () = List.iter (fun f -> E2e.Play.play f) (List.tl (Array.to_list Sys.argv))
