(* Building the programs runs every check; print what each one uses
   (every board: dsl/boards/all_boards.ml). *)
let () = List.iter (fun (_, p) -> print_string (Protodsl.Proto.summary p)) All_boards.all
