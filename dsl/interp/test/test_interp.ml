(* The board tests' main (the tests: t_basic.ml): run them all, or those
   named on the command line, on Dut. *)
open Dut
open Harness

let () =
  let tests = T_basic.tests in
  let only = Array.to_list Sys.argv |> List.tl in
  List.iter
    (fun (n, f) ->
      if only = [] || List.mem n only then
        try begin_test n; f () with ex ->
          incr failures;
          Printf.printf "  FAIL %s raised %s\n" n (Printexc.to_string ex))
    tests;
  if !failures > 0 then (Printf.printf "%d failure(s)\n" !failures; exit 1) else print_endline "all ok"
