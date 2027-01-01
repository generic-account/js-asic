(* spec: layer (3), the core programs against independent monitors of
   their protocols' standards (docs/verification.md).
     spec [lines] [core]
   lines: the line-timing lemmas (cycle level, adversarial waveform);
   core: the core programs against the frame monitors (core_frames.ml;
   core_frames_main.exe runs some of them, or dumps one's paths).
   Exits 1 if any obligation is refuted or unknown. *)
open Jsverif

let () =
  let args = List.tl (Array.to_list Sys.argv) in
  let want k = args = [] || List.mem k args in
  let rs = ref [] in
  let add l = List.iter (fun r -> Report.print stdout r; flush stdout) l; rs := !rs @ l in
  if want "core" then add (Core_frames.all ~only:[] ());
  if want "lines" then add (Lines.all ());
  Report.summary stdout !rs;
  exit (if Report.failed !rs then 1 else 0)
