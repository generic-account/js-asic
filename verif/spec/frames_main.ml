(* frames: the frame layer alone (spec frames runs the same).
     frames [-dump NAME] [NAME ...] *)
let () =
  match List.tl (Array.to_list Sys.argv) with
  | [ "-dump"; n ] -> Frame_kit.dump (Frames_old.subject n)
  | only ->
      let rs = Frames_old.all ~only () in
      List.iter (Jsverif.Report.print stdout) rs;
      Jsverif.Report.summary stdout rs;
      exit (if Jsverif.Report.failed rs then 1 else 0)
