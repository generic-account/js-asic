open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and ui = Proto.ui

let () =
  let bn = bench [ Proto.ir Spdif.spdif_board ] [ ("line", [ (0, uo 0); (0, ui 0) ]) ] in
  let c = chip bn 0 in
  List.iter (fun w -> ignore (I.push c "spdif_tx" "tx_subframes" (bits 28 w))) [ (1 lsl 27) lor 0x123456; 0xABCDEF; 0x000001; 0x800000 ];
  I.start c "spdif_rx" "receive_audio";
  I.start c "spdif_tx" "transmit";
  let last = ref [] in
  for _ = 1 to 2600 do
    step bn;
    let v = List.map (fun n -> int (I.read c "spdif_rx" n)) [ "pol"; "h"; "raw"; "rel" ] in
    if v <> !last then (
      last := v;
      Printf.printf "cycle %d: pol h raw rel = %s\n" bn.now (show_hexes v))
  done;
  print_endline (show_edges (edges bn "line"))
