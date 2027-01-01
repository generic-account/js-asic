(* repro.exe BOARD INST TRANSACTION PARAM=V ... -- EDGES
   Replays a counterexample's input waveform on one chip of BOARD (a core
   board: Registry.multi "uart" / "spi_pair", or "spi_tgt": spi.spi_target
   alone) through E2e.Chip: the RTL chip (e2e/rtl.ml) runs the board's
   corec image beside the core interpreter, and at exit their traces are
   compared (the e2e verdict). EDGES: pin:cycle:level ... (the chip pin
   index: ui k = k, uo k = 8 + k, uio k = 16 + k), cycle 0 = the board's
   cycle 0. Prints every word the interpreter pushes to the host (drained
   each cycle). *)
module C = Jscore.Core_interp
module Reg = Jscore_boards.Registry
module Chip = E2e.Chip
module Bits = Hardcaml.Bits

let board = function
  | "spi_tgt" -> Reg.solo (Reg.get "spi.spi_target")
  | b -> ( match List.find_opt (fun (x : Jscore.Board.t) -> x.b_name = b) Reg.multi with Some x -> x | None -> failwith ("board " ^ b))

let () =
  let args = List.tl (Array.to_list Sys.argv) in
  let rec split acc = function "--" :: r -> (List.rev acc, r) | x :: r -> split (x :: acc) r | [] -> (List.rev acc, []) in
  let head, edges = split [] args in
  match head with
  | bname :: inst :: tr :: params ->
      let b = board bname in
      let chip = Chip.create ~test:("repro_" ^ bname) b in
      let c = C.create_board b in
      List.iter
        (fun p ->
          match String.split_on_char '=' p with
          | [ n; v ] when String.length n > 5 && String.sub n 0 5 = "push:" ->
              let ch = String.sub n 5 (String.length n - 5) and v = int_of_string v in
              ignore (C.push c inst ch (Bits.of_int ~width:16 v));
              Chip.push chip inst ch v
          | [ n; v ] ->
              C.write c inst n (Bits.of_int ~width:16 (int_of_string v));
              Chip.write chip inst n (Bits.of_int ~width:16 (int_of_string v))
          | _ -> ())
        params;
      C.start c inst tr;
      Chip.start chip inst tr;
      let ev = List.map (fun e -> match String.split_on_char ':' e with [ p; t; v ] -> (int_of_string p, int_of_string t, v = "1") | _ -> failwith e) edges in
      let last = List.fold_left (fun m (_, t, _) -> max m t) 0 ev + 400 in
      let levels = Array.make C.pins true in
      let fifos = match bname with "uart" -> [ "rx_data" ] | _ -> [ "writes" ] in
      for t = 0 to last do
        List.iter (fun (p, t', v) -> if t = t' then levels.(p) <- v) ev;
        Chip.step chip (Array.copy levels);
        ignore (C.step c (Array.copy levels));
        List.iter
          (fun f ->
            match (try C.pop c inst f with _ -> None) with
            | Some w -> Printf.printf "interp %d: %s %x\n" t f (Bits.to_int w); Chip.pop chip inst f
            | None -> ())
          fifos
      done;
      Chip.report ()
  | _ -> prerr_endline "usage: repro.exe BOARD INST TRANSACTION [PARAM=V ...] -- pin:cycle:level ..."
