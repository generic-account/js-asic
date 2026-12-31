(* core_frames: layer 3a on the core (docs/verification.md "The chain on
   the core"): the frame monitors over core programs, with their teeth.
     core_frames [-dump NAME] [NAME ...] *)
let () =
  match List.tl (Array.to_list Sys.argv) with
  | [ "-dump"; n ] -> Core_frames.dump (Core_frames.find n)
  | only ->
      let rs = Core_frames.all ~only () in
      List.iter (Jsverif.Report.print stdout) rs;
      Jsverif.Report.summary stdout rs;
      exit (if Jsverif.Report.failed rs then 1 else 0)
