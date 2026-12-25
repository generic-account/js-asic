(* spec: layer (3), each DSL program against independent monitors of its
   protocol's standard (docs/verification.md).
     spec [lines] [frames] [-only NAME]
   lines: the line-timing lemmas (cycle level, adversarial waveform);
   frames: the programs' IR against the frame monitors (event level).
   Exits 1 if any obligation is refuted or unknown. *)
open Jsverif

let () =
  let args = List.tl (Array.to_list Sys.argv) in
  (match args with [ "-dump"; n ] -> Frame_kit.dump (Frames.subject n); exit 0 | _ -> ());
  let want k = args = [] || List.mem k args in
  let rs = ref [] in
  let add l = List.iter (fun r -> Report.print stdout r; flush stdout) l; rs := !rs @ l in
  if want "frames" then add (Frames.all ());
  if want "lines" then add (Lines.all ());
  Report.summary stdout !rs;
  exit (if Report.failed !rs then 1 else 0)
