(* appended after "module P = <Proto>" by run.sh *)
let () =
  let barrel = match Sys.getenv_opt "JS_ASIC_TARGET" with Some s -> String.length s >= 6 && String.sub s 0 6 = "barrel" | None -> false in
  List.iter
    (fun (n, p) ->
      Printf.printf "##### program %s\n" n;
      print_string (Protodsl.Proto.summary p);
      if barrel then (
        print_string "----- Barrel.report\n";
        print_string (Protodsl.Proto.Barrel.report p)))
    P.programs;
  if barrel then (
    print_string "----- jsc -target barrel-a -v\n";
    let insts = List.concat_map (fun (name, p) -> Barrel.compile_program name (Protodsl.Proto.ir p)) P.programs in
    Barrel.report ~verbose:true Barrel.A insts)
