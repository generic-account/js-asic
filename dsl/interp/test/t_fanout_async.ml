(* Board tests: fanout boards on period and Manchester lines (can_fd, cec,
   dali, dmx512, dshot, ir_nec, lin, modbus), each against a partner: a
   second chip, a loopback or a behavioural model written here. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let ui = Proto.ui and uo = Proto.uo and uio = Proto.uio

(* ---------------- DMX512 ---------------- *)

let dmx512 () =
  print_endline "dmx512: transmitter looped to receiver";
  let bn = bench [ Proto.ir Dmx512.dmx512_board ] [ ("dmx", [ (0, uo 0); (0, ui 0) ]); ("de", [ (0, uo 1) ]) ] in
  let c = chip bn 0 in
  I.write c "transmitter" "break_extra" (bits 16 0);
  I.write c "transmitter" "mab_extra" (bits 16 0);
  I.write c "receiver" "first_slot" (bits 16 2);
  I.write c "receiver" "footprint" (bits 16 3);
  I.write c "receiver" "start_code" (bits 8 0);
  List.iter
    (fun _ ->
      ignore (I.push c "transmitter" "tx_lengths" (bits 16 5));
      List.iter (fun v -> ignore (I.push c "transmitter" "tx_slots" (bits 8 v))) [ 0; 10; 20; 30; 40; 50 ])
    [ 1; 2 ];
  I.start c "transmitter" "transmit";
  I.start c "receiver" "receive_packets";
  let t0 = Sys.time () in
  run bn 1_000_000;
  Printf.printf "  (1M cycles in %.2f s)\n" (Sys.time () -. t0);
  print_endline (show_edges (edges bn "dmx"));
  check_eq "slots" show_hexes [ 20; 30; 40; 20; 30; 40 ] (drain c "receiver" "rx_slots");
  check_eq "status" show_hexes [ 5 ] (drain c "receiver" "rx_status")

let tests = [ ("dmx512", dmx512) ]
