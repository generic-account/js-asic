(* What the barrel checker (Proto.Barrel, Barrel_model) says of each
   held-out process: its needs, or its problems (an unlowered lang-ext
   construct is one, naming it). *)
open Protodsl

let () =
  Proto.target := Proto.Barrel { sram_words = Proto.default_sram_words };
  List.iter
    (fun (name, p) ->
      Printf.printf "== %s\n" name;
      match Proto.Barrel.needs p with
      | n ->
          print_endline (Proto.Barrel.show_needs n);
          List.iter (fun s -> Printf.printf "  problem: %s\n" s) n.problems
      | exception e -> Printf.printf "  raised %s\n" (Printexc.to_string e))
    Heldout.processes
