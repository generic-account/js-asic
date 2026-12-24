(* DCC: station rail A (and its inverted copy, rail B) into the decoder. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and ui = Proto.ui

let run_rail name rail =
  Printf.printf "dcc: station %s into the decoder\n" name;
  let bn = bench [ Proto.ir Dcc.dcc_board ] [ ("a", [ (0, uo 0) ] @ if rail = 0 then [ (0, ui 0) ] else []); ("b", [ (0, uo 1) ] @ if rail = 1 then [ (0, ui 0) ] else []) ] in
  let c = chip bn 0 in
  ignore (I.push c "station" "packet_lengths" (bits 3 3));
  List.iter (fun v -> ignore (I.push c "station" "packet_bytes" (bits 8 v))) [ 0x03; 0x3F; 0x90 ];
  I.start c "decoder" "decode";
  I.start c "station" "command_station";
  run bn 1_200_000;
  (* rails complementary at every cycle after the first drive *)
  let ea = edges bn "a" and eb = edges bn "b" in
  check "rails complementary" (List.length ea = List.length eb && List.for_all2 (fun (c1, v1) (c2, v2) -> c1 = c2 && v1 <> v2) ea eb);
  let bytes = drain c "decoder" "rx_bytes" and pk = drain c "decoder" "rx_packets" in
  print_endline ("  bytes " ^ show_hexes bytes ^ "  packets " ^ show_hexes pk);
  (* first packet: 03 3F 90, error byte 03^3F^90 = AC; then idle packets FF 00 FF *)
  check_eq "first packet" show_hexes [ 0x03; 0x3F; 0x90; 0xAC ] (List.filteri (fun i _ -> i < 4) bytes);
  check_eq "statuses" show_hexes [ 0xC; 0xB ] (List.filteri (fun i _ -> i < 2) pk);
  (* bit widths on the wire: halves of 58 us (3480) and 100 us (6000) *)
  let rec widths = function (c1, _) :: ((c2, _) :: _ as r) -> (c2 - c1) :: widths r | _ -> [] in
  let w = List.sort_uniq compare (widths ea) in
  print_endline ("  half periods " ^ show_ints w)

let () =
  run_rail "rail A" 0;
  run_rail "rail B (inverted)" 1;
  exit (if !failures = 0 then 0 else 1)
