(* The lang-ext tests; name tests to run only those. JS_ASIC_JITTER=seed:extra
   runs every bench with jittered run costs (Interp.create ~jitter). *)
open Harness

let () =
  let tests = T_ext_timing.tests @ T_ext_alpha.tests @ T_ext_data.tests @ T_ext_clock.tests in
  let only = Array.to_list Sys.argv |> List.tl in
  List.iter
    (fun (n, f) ->
      if only = [] || List.mem n only then
        try Dut.begin_test n; f () with ex ->
          incr failures;
          Printf.printf "  FAIL %s raised %s\n" n (Printexc.to_string ex))
    tests;
  if !failures > 0 then (Printf.printf "%d failure(s)\n" !failures; exit 1) else print_endline "all ok"
