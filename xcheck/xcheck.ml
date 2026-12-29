(* The checker against the compiler over every board (xcore.ml). *)
let () = Xcore.check_all (List.map (fun (b, p) -> (b, Protodsl.Proto.ir p)) All_boards.all)
