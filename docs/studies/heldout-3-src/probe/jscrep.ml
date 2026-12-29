(* jsc -target barrel-a -v for a probe's programs (compile/bin/jsc.ml's
   barrel-a path without the boards list). *)
open Jscompile
let report programs =
  List.iter (fun (n, p) -> Printf.printf "##### program %s\n%s" n (Protodsl.Proto.summary p)) programs;
  let insts = List.concat_map (fun (name, p) -> Barrel.compile_program name (Protodsl.Proto.ir p)) programs in
  print_string "----- jsc -target barrel-a -v\n";
  Barrel.report ~verbose:true Barrel.A insts;
  List.iter (fun (i : Barrel.inst) -> match i.error with Some e -> Printf.printf "COMPILE ERROR %s/%s: %s\n" i.board i.name e | None -> ()) insts
