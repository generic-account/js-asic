(* jsc -target barrel-a -v for a probe's programs (compile/bin/jsc.ml's
   barrel-a path without the boards list), then the image build for the
   process's package (CHIP_PKG; run with CHIP_PKG=C): "image: fits" or its
   problems (pin mux, threads, slot entries, ~on, SRAM), as e2e sees them. *)
open Jscompile
let report programs =
  List.iter (fun (n, p) -> Printf.printf "##### program %s\n%s" n (Protodsl.Proto.summary p)) programs;
  let per = List.map (fun (name, p) -> let ir = Protodsl.Proto.ir p in (name, ir, Barrel.compile_program name ir)) programs in
  let insts = List.concat_map (fun (_, _, i) -> i) per in
  print_string "----- jsc -target barrel-a -v\n";
  Barrel.report ~verbose:true insts;
  List.iter (fun (i : Barrel.inst) -> match i.error with Some e -> Printf.printf "COMPILE ERROR %s/%s: %s\n" i.board i.name e | None -> ()) insts;
  Printf.printf "----- image, package %s\n" Chip_pkg.Pkg.current.name;
  List.iter
    (fun (name, ir, insts) ->
      match Barrel_image.of_program ~board:name ir insts with
      | b ->
          Printf.printf "image %s: %s (words %d, data words %d, slots used %d)\n" name
            (if b.problems = [] then "fits" else "REFUSED: " ^ String.concat "; " b.problems)
            b.words b.data_words b.slots_used
      | exception e -> Printf.printf "image %s: EXCEPTION %s\n" name (Printexc.to_string e))
    per
