open Protodsl
open Protointerp
open Harness
module I = Interp

let uio = Proto.uio
let ctl = "smbus_controller"

let () =
  let bn = bench [ Proto.ir Smbus_ctl.smbus_ctl_board; Proto.ir (Smbus.targets_chip ()) ] [ ("sda", [ (0, uio 0); (1, uio 0) ]); ("scl", [ (0, uio 1); (1, uio 1) ]) ] in
  let c = chip bn 0 and t = chip bn 1 in
  I.write t "arp_agent#1" "udid" (Hardcaml.Bits.of_string "128'h0102030405060708090A0B0C0D0E0F10");
  I.write t "arp_agent#2" "udid" (Hardcaml.Bits.of_string "128'h0102030405060708090A0B0C0D0E0F01");
  I.start t "arp_agent#1" "arp_serve";
  I.start t "arp_agent#2" "arp_serve";
  run bn 5000;
  List.iter (fun (n, w, v) -> I.write c ctl n (bits w v)) [ ("proto", 3, 6); ("addr", 7, 0x61); ("cmd", 8, 0x03); ("use_pec", 1, 1) ];
  I.start c ctl "message";
  let from = bn.now in
  let last = ref [] in
  for _ = 1 to 40_000 do
    step bn;
    let v = List.map (fun n -> int (I.read t "arp_agent#2" n)) [ "c"; "amsg"; "i"; "x"; "won"; "back"; "aa" ] in
    if v <> !last then (last := v; Printf.printf "%d: c amsg i x won back aa %s\n" bn.now (show_hexes v))
  done;
  Printf.printf "%s rdata %x\n" (show_status (I.status c ctl)) (int (I.read c ctl "rdata"));
  print_endline ("sda " ^ show_edges (edges_from bn "sda" from));
  print_endline ("scl " ^ show_edges (edges_from bn "scl" from))
