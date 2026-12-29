(* What the lang-ext neg files share with neg.ml. *)
let failures = ref 0

let expect_error name f =
  match f () with
  | _ ->
      incr failures;
      Printf.printf "%-36s NOT CAUGHT\n" name
  | exception Invalid_argument m -> Printf.printf "%-36s %s\n" name m
  | exception e -> Printf.printf "%-36s %s\n" name (Printexc.to_string e)

(* The near-identical case: it must build. *)
let builds name f =
  match f () with
  | _ -> Printf.printf "%-36s builds\n" name
  | exception Invalid_argument m ->
      incr failures;
      Printf.printf "%-36s SHOULD BUILD: %s\n" name m

let proc name steps = Protodsl.Proto.Declare.process name [ Protodsl.Proto.Declare.transaction "t" steps ]
