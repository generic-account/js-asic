(* core_frames: layer 3a on the core (docs/verification.md "The chain on
   the core"): the frame monitors over core programs, with their teeth.
     core_frames [-dump NAME] [NAME ...] *)
let () =
  match List.tl (Array.to_list Sys.argv) with
  | [ "-dump"; n ] -> Core_frames.dump (Core_frames.find n)
  | [ "-failing"; n ] -> let _, _, m = List.find (fun (x, _, _) -> x = n) Core_frames.Wire.monitors in Core_frames.Wire.failing (Core_frames.Wire.find n) m
  | [ "-wire"; n; v ] -> Core_frames.Wire.dump (Core_frames.Wire.find n) (int_of_string v)
  | only ->
      let rs = Core_frames.all ~only () in
      List.iter (Jsverif.Report.print stdout) rs;
      Jsverif.Report.summary stdout rs;
      exit (if Jsverif.Report.failed rs then 1 else 0)
