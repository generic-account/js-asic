(* The prototype's numbers: per instance, program words and the fewest
   slots (ctime.ml), against today's jsc (compile/bin/jsc.exe, default
   package), side by side. *)
open Dslcore

let today = [ ("transmitter", (17, Some 1)); ("receiver", (28, Some 1)); ("spi_target", (40, Some 1)); ("spi_controller", (0, None)); ("i2c_node", (325, None)); ("usb_device", (1167, None)) ]

let show (p : Core.process) =
  match Lower.lower p with
  | exception Lower.Unsupported s -> Printf.printf "%-16s unsupported: %s\n" p.pr_name s
  | pg ->
      let slots, r = Ctime.slots pg in
      let tw, ts = match List.assoc_opt p.pr_name today with Some x -> x | None -> (0, None) in
      let sl = function Some k -> string_of_int k | None -> ">8" in
      Printf.printf "%-16s core stmts %4d  words %4d  slots %-3s | today words %4s slots %-3s %s\n" p.pr_name (Core.count_stmts p) (Array.length pg.ops) (sl slots)
        (if tw = 0 then "-" else string_of_int tw) (if tw = 0 then "-" else sl ts)
        (if r.ok then Printf.sprintf "(%d states)" r.states else "(at 8: " ^ r.why ^ ")");
      if Sys.getenv_opt "LIST" <> None then
        Array.iteri (fun i o -> Printf.printf "   %3d  %s\n" i (Js_asic.Bisa.show o)) pg.ops

let () =
  List.iter (fun p -> match Sys.getenv_opt "ONLY" with Some o when o <> p.Core.pr_name -> () | _ -> show p) [ P_uart.transmitter (); P_uart.receiver (); P_spi.target (); P_spi.controller (); P_i2c.node (); P_usb.device () ]
