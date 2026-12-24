(* KNX TP1: two devices on one wired-AND bus (uio 0 and uio 1 on one net). *)
open Protodsl
open Protointerp
open Harness
module I = Interp
module B = Hardcaml.Bits

let uio = Proto.uio
let d1 = "knx_device#1" and d2 = "knx_device#2"

let msg octets =
  let pad = List.init (22 - List.length octets) (fun _ -> B.of_int ~width:8 0) in
  B.concat_msb ((B.of_int ~width:5 (List.length octets) :: pad) @ List.rev_map (B.of_int ~width:8) octets)

let check_octet l = 0xFF lxor List.fold_left ( lxor ) 0 l

let setup () =
  let bn = bench [ Proto.ir Knx.knx_board ] [ ("bus", [ (0, uio 0); (0, uio 1) ]) ] in
  let c = chip bn 0 in
  I.write c d1 "my_ia" (bits 16 0x1101);
  I.write c d2 "my_ia" (bits 16 0x1102);
  List.iter (fun d -> List.iter (fun g -> I.write c d g (bits 16 0x7FFF)) [ "group0"; "group1"; "group2"; "group3" ]) [ d1; d2 ];
  I.write c d2 "group0" (bits 16 0x0801);
  I.start c d1 "device";
  I.start c d2 "device";
  (bn, c)

let low_widths bn from =
  let rec go = function (c1, false) :: (c2, true) :: r -> (c2 - c1) :: go r | _ :: r -> go r | [] -> [] in
  List.sort_uniq compare (go (edges_from bn "bus" from))

let group_write () =
  print_endline "knx: device 1 -> group 0x0801 (device 2 has it): GroupValueWrite 1";
  let bn, c = setup () in
  run bn 400_000 (* > 50 bits idle *);
  let f = [ 0xBC; 0x11; 0x01; 0x08; 0x01; 0xE1; 0x00; 0x81 ] in
  ignore (I.push c d1 "tx_msg" (msg f));
  (try run_until ~limit:3_000_000 bn (fun () -> I.level c d1 "tx_status" > 0)
   with Failure m ->
     print_endline m;
     Printf.printf "  st %s %s\n  edges %s\n  d2 rx %s st %s\n" (show_status (I.status c d1)) (show_status (I.status c d2))
       (show_edges (List.filter (fun (c, _) -> c > 1_050_000 && c < 1_400_000) (edges bn "bus"))) (show_hexes (drain c d2 "rx_bytes")) (show_ints (drain c d2 "rx_status")));
  let t1 = drain c d1 "tx_status" in
  check_eq "sender status (ACK)" show_ints [ 0 ] t1;
  check_eq "receiver octets" show_hexes (f @ [ check_octet f ]) (drain c d2 "rx_bytes");
  check_eq "receiver status (for us, no errors)" show_ints [ 8 ] (drain c d2 "rx_status");
  check_eq "sender hears its own frame? (no)" show_ints [] (drain c d1 "rx_status");
  print_endline ("  active-pulse widths " ^ show_ints (low_widths bn 0))

let collision () =
  print_endline "knx: both send at once; device 2 (priority high) wins in ctrl, device 1 receives, then repeats";
  let bn, c = setup () in
  run bn 400_000;
  let f1 = [ 0xBC; 0x11; 0x01; 0x11; 0x02; 0x61; 0x00; 0x80 ] and f2 = [ 0xB4; 0x11; 0x02; 0x11; 0x01; 0x62; 0x03; 0xD5; 0x55 ] in
  ignore (I.push c d1 "tx_msg" (msg f1));
  ignore (I.push c d2 "tx_msg" (msg f2));
  run_until ~limit:6_000_000 bn (fun () -> I.level c d1 "tx_status" > 0 && I.level c d2 "tx_status" > 0);
  check_eq "device 2 status" show_ints [ 0 ] (drain c d2 "tx_status");
  check_eq "device 1 status" show_ints [ 0 ] (drain c d1 "tx_status");
  check_eq "device 1 received device 2's frame" show_hexes (f2 @ [ check_octet f2 ]) (drain c d1 "rx_bytes");
  check_eq "device 1 rx status" show_ints [ 8 ] (drain c d1 "rx_status");
  check_eq "device 2 received device 1's frame" show_hexes (f1 @ [ check_octet f1 ]) (drain c d2 "rx_bytes");
  print_endline ("  active-pulse widths " ^ show_ints (low_widths bn 0))

let source_arbitration () =
  print_endline "knx: same priority; device 2 (source 0x1102: a 0 where 0x1101 has a 1) wins in octet 2";
  let bn, c = setup () in
  run bn 400_000;
  let f1 = [ 0xBC; 0x11; 0x01; 0x11; 0x02; 0x61; 0x00; 0x80 ] and f2 = [ 0xBC; 0x11; 0x02; 0x11; 0x01; 0x61; 0x00; 0x81 ] in
  ignore (I.push c d1 "tx_msg" (msg f1));
  ignore (I.push c d2 "tx_msg" (msg f2));
  run_until ~limit:6_000_000 bn (fun () -> I.level c d1 "tx_status" > 0 && I.level c d2 "tx_status" > 0);
  check_eq "statuses" show_ints [ 0; 0 ] (drain c d1 "tx_status" @ drain c d2 "tx_status");
  check_eq "device 1 received device 2's frame (octets 0-1 replayed)" show_hexes (f2 @ [ check_octet f2 ]) (drain c d1 "rx_bytes");
  check_eq "device 2 received device 1's frame" show_hexes (f1 @ [ check_octet f1 ]) (drain c d2 "rx_bytes")

let no_ack () =
  print_endline "knx: device 1 -> absent 0x1105: 1 + 3 repetitions (r = 0), then no ACK";
  let bn, c = setup () in
  run bn 400_000;
  let f = [ 0xBC; 0x11; 0x01; 0x11; 0x05; 0x61; 0x00; 0x80 ] in
  ignore (I.push c d1 "tx_msg" (msg f));
  run_until ~limit:12_000_000 bn (fun () -> I.level c d1 "tx_status" > 0);
  check_eq "sender status (no ACK)" show_ints [ 3 ] (drain c d1 "tx_status");
  let got = drain c d2 "rx_bytes" in
  let ctrls = List.filteri (fun i _ -> i mod 9 = 0) got in
  check_eq "ctrl of the 4 sends (repeat bit cleared)" show_hexes [ 0xBC; 0x9C; 0x9C; 0x9C ] ctrls;
  check_eq "device 2 rx status (not for us)" show_ints [ 0; 0; 0; 0 ] (drain c d2 "rx_status")

let () =
  group_write ();
  collision ();
  source_arbitration ();
  no_ack ();
  exit (if !failures = 0 then 0 else 1)
