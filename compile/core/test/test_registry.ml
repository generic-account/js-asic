(* W5f item 7: the held-out protocols are registered (found by name) but
   listed in the default corec run and e2e grid only with HELDOUT=1 *)
module Reg = Jscore_boards.Registry

let () =
  let ho = List.map (fun (e : Reg.entry) -> e.key) Reg.heldout in
  let listed = List.map (fun (e : Reg.entry) -> e.key) Reg.listed in
  let boards = List.map (fun (b : Jscore.Board.t) -> b.b_name) Reg.boards in
  let fail m = print_endline ("FAIL " ^ m); exit 1 in
  if ho = [] then fail "no held-out programs registered";
  List.iter (fun k -> if Reg.find k = None then fail ("held-out " ^ k ^ " not found by name")) ho;
  let shown = List.filter (fun k -> List.mem k listed || List.mem k boards) ho in
  if Reg.with_heldout then (if List.length shown <> List.length ho then fail "HELDOUT=1: a held-out program not listed")
  else if shown <> [] then fail ("held-out listed by default: " ^ String.concat " " shown);
  Printf.printf "ok   %d held-out programs registered, %s by default (%d listed)\n" (List.length ho) (if Reg.with_heldout then "listed (HELDOUT=1)" else "not listed") (List.length listed)
