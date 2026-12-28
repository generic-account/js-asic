(* The held-out protocols' benches on the interpreter; name tests to run
   only those. JS_ASIC_JITTER=seed:extra runs them with jittered run costs. *)
open Harness

let () =
  let only = Array.to_list Sys.argv |> List.tl in
  List.iter
    (fun (n, f) ->
      if only = [] || List.mem n only then
        try f () with ex ->
          incr failures;
          Printf.printf "  FAIL %s raised %s\n" n (Printexc.to_string ex))
    Heldout.tests;
  if !failures > 0 then (Printf.printf "%d failure(s)\n" !failures; exit 1) else print_endline "all ok"
