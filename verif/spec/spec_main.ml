(* spec: layer (3), each DSL program against independent monitors of its
   protocol's standard (docs/verification.md).
     spec [lines] [frames] [core]
   lines: the line-timing lemmas (cycle level, adversarial waveform);
   frames: the programs' IR against the frame monitors (event level);
   core: the core programs against the same monitors (core_frames.ml;
   core_frames.exe runs some of them, or dumps one's paths).
   Exits 1 if any obligation is refuted or unknown. *)
open Jsverif

let () =
  let args = List.tl (Array.to_list Sys.argv) in
  (match args with [ "-dump"; n ] -> Frame_kit.dump (Frames_old.subject n); exit 0 | _ -> ());
  let want k = args = [] || List.mem k args in
  let rs = ref [] in
  let add l = List.iter (fun r -> Report.print stdout r; flush stdout) l; rs := !rs @ l in
  if want "frames" then add (Frames_old.all ());
  if want "core" then add (Core_frames.all ~only:[] ());
  if want "lines" then add (Lines.all ());
  Report.summary stdout !rs;
  exit (if Report.failed !rs then 1 else 0)
