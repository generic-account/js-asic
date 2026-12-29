(* repro.exe BOARD INST TRANSACTION PARAM=V ... -- EDGES
   Replays a counterexample's input waveform on one chip of BOARD through
   E2e.Interp: the reference interpreter drives, the RTL chip (e2e/rtl.ml)
   runs the same board image, and at exit their traces are compared (the
   e2e verdict). EDGES: pin:cycle:level ... (pin = the IR's pin index,
   ui k = k, uio k = 16 + k), cycle 0 = the board's cycle 0. Prints every
   word the interpreter pushes to the host (drained each cycle). *)
module I = E2e.Interp
open Protodsl
module Bits = Hardcaml.Bits

let () =
  let args = List.tl (Array.to_list Sys.argv) in
  let rec split acc = function "--" :: r -> (List.rev acc, r) | x :: r -> split (x :: acc) r | [] -> (List.rev acc, []) in
  let head, edges = split [] args in
  match head with
  | board :: inst :: tr :: params ->
      let prog = match board with "uart" -> Proto.ir Boards.uart | "spi_pair" -> Proto.ir Boards.spi_pair
        | "spi_tgt" -> Proto.ir (Proto.Declare.program "spi_tgt" (Proto.chip [ Proto.place Spi.spi_target Proto.[ Spi.sck => ui 0; Spi.mosi => ui 1; Spi.cs_n => ui 2; Spi.miso => uio 0 ] ])) | b -> failwith ("board " ^ b) in
      I.begin_test ("repro_" ^ board);
      let c = I.create prog in
      List.iter
        (fun p ->
          match String.split_on_char '=' p with
          | [ n; v ] when String.length n > 5 && String.sub n 0 5 = "push:" -> ignore (I.push c inst (String.sub n 5 (String.length n - 5)) (Bits.of_int ~width:8 (int_of_string v)))
          | [ n; v ] -> I.write c inst n (Bits.of_int ~width:16 (int_of_string v))
          | _ -> ())
        params;
      I.start c inst tr;
      let ev = List.map (fun e -> match String.split_on_char ':' e with [ p; t; v ] -> (int_of_string p, int_of_string t, v = "1") | _ -> failwith e) edges in
      let last = List.fold_left (fun m (_, t, _) -> max m t) 0 ev + 400 in
      let levels = Array.make 24 true in
      let fifos = match board with "uart" -> [ "rx_data" ] | _ -> [ "writes" ] in
      ignore fifos;
      for t = 0 to last do
        List.iter (fun (p, t', v) -> if t = t' then levels.(p) <- v) ev;
        ignore (I.step c (Array.copy levels));
        List.iter (fun f -> match (try I.pop c inst f with _ -> None) with Some w -> Printf.printf "interp %d: %s %s\n" t f (Printf.sprintf "%x" (Bits.to_int w)) | None -> ()) fifos
      done
  | _ -> prerr_endline "usage: repro.exe BOARD INST TRANSACTION [PARAM=V ...] -- pin:cycle:level ..."
