(* Linked first (NAME.files) so that the declarations build for the barrel
   target, for benches of programs that fit no engine class. *)
let () = Protodsl.Proto.target := Protodsl.Proto.Barrel { sram_words = 1024 }
