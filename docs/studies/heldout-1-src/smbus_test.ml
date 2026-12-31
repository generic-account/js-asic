(* SMBus: the controller (chip 0) against a register device at 0x20 and two
   ARP agents (chip 1), one open-drain bus. *)
open Protodsl
open Dut
open Harness
module I = Interp

let uio = Proto.uio
let ctl = "smbus_controller" and dev = "smbus_device"

let crc8 l =
  List.fold_left
    (fun c b ->
      let c = ref (c lxor b) in
      for _ = 1 to 8 do
        c := if !c land 0x80 <> 0 then ((!c lsl 1) lxor 0x07) land 0xFF else (!c lsl 1) land 0xFF
      done;
      !c)
    0 l

let udid1 = "0x0102030405060708090A0B0C0D0E0F10" and udid2 = "0x0102030405060708090A0B0C0D0E0F01"
let hexbytes s = List.init 16 (fun i -> int_of_string ("0x" ^ String.sub s (2 + (2 * i)) 2))

(* [targets], [sda], [scl]: the targets chip and its pins on the bus
   (smbus_core_test.ml: each target on its own pins, tied) *)
let run_with ?targets ?(sda = [ (1, uio 0) ]) ?(scl = [ (1, uio 1) ]) () =
  print_endline "smbus: controller <-> device 0x20 + 2 ARP agents";
  let targets = match targets with Some p -> p | None -> Smbus.targets_chip () in
  let bn = bench [ Proto.ir Smbus_ctl.smbus_ctl_board; Proto.ir targets ] [ ("sda", (0, uio 0) :: sda); ("scl", (0, uio 1) :: scl) ] in
  let c = chip bn 0 and t = chip bn 1 in
  I.write t dev "my_addr" (bits 7 0x20);
  I.write t dev "pec_en" (bits 1 1);
  I.write t "arp_agent#1" "udid" (Hardcaml.Bits.of_string ("128'h" ^ String.sub udid1 2 32));
  I.write t "arp_agent#1" "default_addr" (bits 7 0x50);
  I.write t "arp_agent#2" "udid" (Hardcaml.Bits.of_string ("128'h" ^ String.sub udid2 2 32));
  I.write t "arp_agent#2" "default_addr" (bits 7 0x51);
  I.start t dev "serve";
  I.start t "arp_agent#1" "arp_serve";
  I.start t "arp_agent#2" "arp_serve";
  run bn 5000;
  let msg ?(between = fun () -> ()) name params =
    List.iter (fun (n, w, v) -> I.write c ctl n (bits w v)) params;
    I.start c ctl "message";
    run bn 1;
    between ();
    run_until ~limit:6_000_000 bn (fun () -> I.status c ctl <> I.Busy);
    Printf.printf "  %s: %s at cycle %d\n" name (show_status (I.status c ctl)) bn.now;
    run bn 2000;
    I.status c ctl
  in
  let p ?(rw = 0) ?(cmd = 0) ?(data = 0) ?(wide = 0) ?(pec = 1) ?(count = 0) proto addr =
    [ ("proto", 3, proto); ("addr", 7, addr); ("rw", 1, rw); ("cmd", 8, cmd); ("data", 16, data); ("wide", 1, wide); ("use_pec", 1, pec); ("count", 8, count) ]
  in
  (* Write Word + PEC *)
  check_eq "write word" show_status I.Done (msg "write word" (p 3 0x20 ~cmd:0x10 ~data:0xBEEF ~wide:1));
  let pec = crc8 [ 0x40; 0x10; 0xEF; 0xBE ] in
  check_eq "device got cmd, data, PEC, then PEC good" show_hexes [ 0x10; 0xEF; 0xBE; pec; 0x101 ] (drain t dev "written");
  (* Read Byte + PEC, data ready *)
  ignore (I.push t dev "read_data" (bits 8 0x5A));
  check_eq "read byte" show_status I.Done (msg "read byte" (p 4 0x20 ~cmd:0x22));
  check_eq "read byte value" show_hex 0x5A (int (I.read c ctl "rdata"));
  ignore (drain t dev "written");
  (* Read Word, the device stretches SCL until the host has the data *)
  let t0 = ref 0 in
  let st =
    msg "read word (stretched)" (p 4 0x20 ~cmd:0x23 ~wide:1) ~between:(fun () ->
        run bn 300_000 (* 5 ms *);
        t0 := bn.now;
        ignore (I.push t dev "read_data" (bits 8 0x34));
        ignore (I.push t dev "read_data" (bits 8 0x12)))
  in
  check_eq "read word" show_status I.Done st;
  check_eq "read word value" show_hex 0x1234 (int (I.read c ctl "rdata"));
  let rec long_low = function
    | (c1, false) :: ((c2, true) :: _ as r) -> c2 - c1 > 250_000 || long_low r
    | _ :: r -> long_low r
    | [] -> false
  in
  check "SCL held low > 4 ms by the device (stretch)" (long_low (edges bn "scl"));
  ignore (drain t dev "written");
  (* Block Write, 3 bytes + PEC *)
  List.iter (fun v -> ignore (I.push c ctl "tx_block" (bits 8 v))) [ 1; 2; 3 ];
  check_eq "block write" show_status I.Done (msg "block write" (p 5 0x20 ~cmd:0x30 ~count:3));
  check_eq "device got block + PEC good" show_hexes [ 0x30; 3; 1; 2; 3; crc8 [ 0x40; 0x30; 3; 1; 2; 3 ]; 0x101 ] (drain t dev "written");
  (* Quick, NACK *)
  check_eq "quick" show_status I.Done (msg "quick" (p 0 0x20));
  check_eq "nobody at 0x33" show_status (I.Failed 2) (msg "nack" (p 1 0x33 ~data:0));
  ignore (drain t dev "written");
  (* ARP: Prepare to ARP, Get UDID: the lower UDID (agent 2) wins *)
  check_eq "prepare to ARP" show_status I.Done (msg "prepare to ARP" (p 1 0x61 ~data:0x01));
  check_eq "get UDID" show_status I.Done (msg "get UDID" (p 6 0x61 ~cmd:0x03));
  check_eq "UDID read: agent 2's" show_hexes ((hexbytes udid2) @ [ (0x51 lsl 1) lor 1 ]) (drain c ctl "rx_block");
  (* Assign Address 0x30 to agent 2 *)
  List.iter (fun v -> ignore (I.push c ctl "tx_block" (bits 8 v))) (hexbytes udid2 @ [ 0x30 lsl 1 ]);
  check_eq "assign address" show_status I.Done (msg "assign address" (p 5 0x61 ~cmd:0x04 ~count:17));
  check_eq "agent 2 assigned" show_hex 0x30 (int (I.read t "arp_agent#2" "assigned"));
  check_eq "agent 2 resolved" show_int 1 (int (I.read t "arp_agent#2" "resolved"));
  check_eq "agent 1 not" show_int 0 (int (I.read t "arp_agent#1" "resolved"));
  (* the next Get UDID: agent 1, the only one left *)
  check_eq "get UDID 2" show_status I.Done (msg "get UDID again" (p 6 0x61 ~cmd:0x03));
  check_eq "UDID read: agent 1's" show_hexes ((hexbytes udid1) @ [ (0x50 lsl 1) lor 1 ]) (drain c ctl "rx_block");
  (* a device that stretches for ever: t_timeout *)
  check_eq "clock timeout" show_status (I.Failed 3) (msg "read, no data: timeout" (p 4 0x20 ~cmd:0x22));
  ()

let run = run_with
