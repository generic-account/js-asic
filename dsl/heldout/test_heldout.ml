(* The held-out protocols' benches on the interpreter; name tests to run
   only those, or -quick for those of MDB, DHT22, KNX and pt2262_fast.
   JS_ASIC_JITTER=seed:extra runs them with jittered run costs. *)
open Harness

let quick n = List.exists (fun p -> String.starts_with ~prefix:p n) [ "mdb_"; "dht22_"; "knx_"; "pt2262_fast" ]

let () =
  let only = Array.to_list Sys.argv |> List.tl in
  let run n = if only = [ "-quick" ] then quick n else only = [] || List.mem n only in
  List.iter
    (fun (n, f) ->
      if run n then
        try Dut.begin_test n; f () with ex ->
          incr failures;
          Printf.printf "  FAIL %s raised %s\n" n (Printexc.to_string ex))
    Heldout.tests;
  if !failures > 0 then (Printf.printf "%d failure(s)\n" !failures; exit 1) else print_endline "all ok"
