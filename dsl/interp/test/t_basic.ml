(* The board tests, all of them ([tests]; the main is test_interp.ml):
   loopback pairs, each checked against values worked out by hand from
   proto.mli (the derivations are in the comments). Cycle conventions:
   what an engine issues in cycle n is on the wire in n + 1, and it sees
   the wire of n - 2 in n. *)
open Protodsl
open Dut
open Harness
module I = Interp

let ( => ) = Proto.( => )
let place = Proto.place
let ui = Proto.ui and uo = Proto.uo and uio = Proto.uio

(* ---------------- UART 8E1 ---------------- *)

(* Divisor 20: a bit is 20 cycles, read 10 in. The transmitter pops (1
   cycle, cycle 0) and sends: S = 1, the start bit issued at 1, on the wire
   at 2; bit k on the wire from 2 + 20k (start, 8 data LSB first, parity,
   stop). Its stop bit is read (its read point, not seen: nobody reads it)
   at 201 + 10 = 211; the run after: goto 212, pop 213; the send continues
   the grid: the next start bit at 2 + 220 = 222, the third at 442.

   The receiver sees the fall at 4 (wire 2, seen 2 later) and reads bit k
   at 4 + 20k + 10, the stop bit at 214; then branch rx_ok (1, cycle 215),
   push (1 per 16 bits + 1 piece = 2: 216, 217): the word is there after
   cycle 217, the next ones 220 cycles later. Character 3 (0x01: parity 1)
   has its parity bit (wire 622..641) pulled low from outside: a parity
   error, so ok = 0 and the receiver pushes 1 @: 0x01. *)
let uart () =
  print_endline "uart: tx -> rx, 8E1, divisor 20";
  let a = program "uart_tx" [ place Uart.transmitter [ Uart.tx => uo 0 ] ] in
  let b = program "uart_rx" [ place Uart.receiver [ Uart.rx => ui 0 ] ] in
  let vcd = Filename.concat (Filename.get_temp_dir_name ()) "interp_uart.vcd" in
  let bn = bench ~vcd [ a; b ] [ ("tx", [ (0, uo 0); (1, ui 0) ]) ] in
  let ca = chip bn 0 and cb = chip bn 1 in
  I.write ca "transmitter" "baud_divisor" (bits 16 20);
  I.write cb "receiver" "baud_divisor" (bits 16 20);
  List.iter (fun v -> ignore (I.push ca "transmitter" "tx_data" (bits 8 v))) [ 0x5A; 0xA3; 0x01 ];
  drive bn "tx" (fun c -> if c >= 622 && c < 642 then Some { I.value = false; enable = true } else None);
  I.start ca "transmitter" "send_bytes";
  I.start cb "receiver" "receive_bytes";
  run bn 217;
  check_eq "no word before cycle 217" show_int 0 (I.level cb "receiver" "rx_data");
  run bn 1;
  check_eq "first word after cycle 217" show_int 1 (I.level cb "receiver" "rx_data");
  run bn (437 - 218);
  check_eq "second word not yet before 437" show_int 1 (I.level cb "receiver" "rx_data");
  run bn 1000;
  finish bn;
  check_eq "words received" show_hexes [ 0x05A; 0x0A3; 0x101 ] (drain cb "receiver" "rx_data");
  (* 0x5A = 0,1,0,1,1,0,1,0 LSB first, parity 0; 0xA3 = 1,1,0,0,0,1,0,1, parity 0;
     0x01 = 1,0,..,0, parity 1 (pulled low) *)
  check_eq "tx edges" show_edges
    [ (2, false); (42, true); (62, false); (82, true); (122, false); (142, true); (162, false); (202, true);
      (222, false); (242, true); (282, false); (342, true); (362, false); (382, true); (402, false); (422, true);
      (442, false); (462, true); (482, false); (642, true) ]
    (edges bn "tx");
  check_eq "transmitter still serving" show_status I.Busy (I.status ca "transmitter");
  check "vcd written" (Sys.file_exists vcd && In_channel.with_open_bin vcd In_channel.length > 100L)

(* ---------------- SPI ---------------- *)

(* Controller (mode 0, t_low = t_high = 6): drive cs_n low (cycle 0), hold
   10 (S = 1: cs_n on the wire at 2; E = 10); the send's S = 11, bit k's
   first phase at f = 11 + 12k: SCK low and MOSI issued at f (wire f + 1),
   SCK high at f + 6 (wire f + 7), MISO read at f + 9. The last bit's next
   first edge, 299, releases SCK (low) and MOSI (idle high): wire 300. Hold
   10 waits for it: S = 299, E = 308; drive cs_n high (309), hold: S = 310,
   cs_n high on the wire at 311; E = 319; the end at 320.

   Target (spi.ml): its machine's ~on (cs_n high) is true as it starts:
   cut at 0, Command at 1; wait (falls cs_n): seen at 4, acts at 5; receive
   from 6: bit k read where SCK's rise is seen, 20 + 12k. *)
let spi_bench () =
  let a = program "spi_ctl" [ place Protos.Spi_controller.spi_controller Protos.Spi_controller.[ sck => uo 0; mosi => uo 1; miso => ui 0; cs_n => uio 0 ] ] in
  let b = program "spi_tgt" [ place Spi.spi_target Spi.[ sck => ui 0; mosi => ui 1; cs_n => ui 2; miso => uio 0 ] ] in
  let bn =
    bench [ a; b ]
      [ ("sck", [ (0, uo 0); (1, ui 0) ]); ("mosi", [ (0, uo 1); (1, ui 1) ]); ("miso", [ (0, ui 0); (1, uio 0) ]);
        ("cs_n", [ (0, uio 0); (1, ui 2) ]) ]
  in
  (* the target answers the controller's clock as each side drives it
     (Harness.twin) *)
  twin bn 0 1;
  (bn, chip bn 0, chip bn 1)

let spi_write () =
  print_endline "spi: write 0x12 <- 0x34, 0x56";
  let bn, ca, cb = spi_bench () in
  List.iter2 (fun n v -> I.write ca "spi_controller" n (bits 8 v)) [ "b0"; "b1"; "b2" ] [ 0x12; 0x34; 0x56 ];
  I.start ca "spi_controller" "transfer";
  I.start cb "spi_target" "serve";
  (* the target's Write: cmd's last bit read at 104; branch (2: 105, 106),
     goto (107), receive continues the grid: data read at 116 .. 200; push
     (16 bits + 2 pieces = 3: 201..203) *)
  run bn 203;
  check_eq "no write before cycle 203" show_int 0 (I.level cb "spi_target" "writes");
  run bn 1;
  check_eq "write after cycle 203" show_int 1 (I.level cb "spi_target" "writes");
  run bn (320 - 204);
  check_eq "controller busy at 320" show_status I.Busy (I.status ca "spi_controller");
  run bn 1;
  check_eq "controller done after 320" show_status I.Done (I.status ca "spi_controller");
  run bn 100;
  check_eq "writes" show_hexes [ 0x1234; 0x1256 ] (drain cb "spi_target" "writes");
  check_eq "read back (miso released: pulled up)" show_hexes [ 0xFF; 0xFF; 0xFF ]
    (List.map (fun n -> int (I.read ca "spi_controller" n)) [ "r0"; "r1"; "r2" ]);
  let sck = List.concat (List.init 24 (fun k -> (if k > 0 then [ (12 + (12 * k), false) ] else []) @ [ (18 + (12 * k), true) ])) in
  check_eq "sck edges" show_edges (sck @ [ (300, false) ]) (edges bn "sck");
  (* 0x12 0x34 0x56 MSB first; bit k on the wire at 12 + 12k *)
  check_eq "mosi edges" show_edges
    [ (12, false); (48, true); (60, false); (84, true); (96, false); (132, true); (156, false); (168, true); (180, false);
      (216, true); (228, false); (240, true); (252, false); (264, true); (288, false); (300, true) ]
    (edges bn "mosi");
  check_eq "cs_n edges" show_edges [ (2, false); (311, true) ] (edges bn "cs_n")

(* A read: the target sends read_data from bit 8, each bit issued where it
   sees SCK fall (14 + 12k), on the wire at 15 + 12k. After two bytes the
   next send finds no word: it sends 0s (underrun), from the fall seen at
   302, until cs_n high (wire 311, seen 313) fires the ~on at 314: the cut
   releases MISO at 315 (wire 316). *)
let spi_read () =
  print_endline "spi: read 0x05 -> 0xC3, 0x3C";
  let bn, ca, cb = spi_bench () in
  List.iter2 (fun n v -> I.write ca "spi_controller" n (bits 8 v)) [ "b0"; "b1"; "b2" ] [ 0x85; 0; 0 ];
  List.iter (fun v -> ignore (I.push cb "spi_target" "read_data" (bits 8 v))) [ 0xC3; 0x3C ];
  I.start ca "spi_controller" "transfer";
  I.start cb "spi_target" "serve";
  run bn 500;
  check_eq "controller" show_status I.Done (I.status ca "spi_controller");
  check_eq "read" show_hexes [ 0xFF; 0xC3; 0x3C ] (List.map (fun n -> int (I.read ca "spi_controller" n)) [ "r0"; "r1"; "r2" ]);
  check_eq "read_data taken" show_int 0 (I.level cb "spi_target" "read_data");
  check_eq "underrun flag" (fun (o, u) -> Printf.sprintf "ovf %b unf %b" o u) (false, true) (I.fifo_flags cb "spi_target" "read_data");
  check_eq "miso edges" show_edges [ (135, false); (183, true); (207, false); (231, true); (279, false); (316, true) ] (edges bn "miso")

(* ---------------- I2C ---------------- *)

(* Controller (i2c.ml read_register): the bus is stable high for t_buf (78
   cycles) at 77 (counted from reset), the wait acts at 78; drive sda low
   (79), hold t_hd_sta (36: S = 80, SDA low on the wire at 81); drive scl
   low (116), addr := device (117), rw := 0 (118); the send's S = 119: SCL
   low on the wire at 120, released at 119 + t_low (78) = 197 (wire 198),
   seen high at 200: the high phase starts there and lasts t_high (72), so
   the next fall is issued at 272 (wire 273).

   A stretching target: from the 18th SCL fall (the register byte's ACK
   bit) at wire F, SCL is held low until F + 300. The controller's release
   comes at F + 77 (wire F + 78), but the clock reads high only from F +
   300 (seen F + 302): the next fall is issued at F + 374, on the wire at
   F + 375. *)
let i2c () =
  print_endline "i2c: read register 0x07 of device 0x50 (a stretching target)";
  let a = program "i2c_a" [ place I2c.i2c_node I2c.[ sda => uio 0; scl => uio 1 ] ] in
  let b = program "i2c_b" [ place I2c.i2c_node I2c.[ sda => uio 0; scl => uio 1 ] ] in
  let bn = bench [ a; b ] [ ("sda", [ (0, uio 0); (1, uio 0) ]); ("scl", [ (0, uio 1); (1, uio 1) ]) ] in
  let ca = chip bn 0 and cb = chip bn 1 in
  I.write ca "i2c_node" "device" (bits 7 0x50);
  I.write ca "i2c_node" "register" (bits 8 0x07);
  I.write cb "i2c_node" "my_addr" (bits 7 0x50);
  ignore (I.push cb "i2c_node" "read_data" (bits 8 0xA5));
  let falls = ref 0 and stretch_from = ref (-1) and prev = ref true in
  drive bn "scl" (fun c ->
      (* the net's level of the cycle before *)
      let lv = match List.rev (edges bn "scl") with (_, v) :: _ -> v | [] -> true in
      if !prev && not lv then (
        incr falls;
        if !falls = 18 then stretch_from := c - 1);
      prev := lv;
      if !stretch_from >= 0 && c < !stretch_from + 300 then Some { I.value = false; enable = true } else None);
  I.start ca "i2c_node" "read_register";
  I.start cb "i2c_node" "target";
  run_until ~limit:200_000 bn (fun () -> I.status ca "i2c_node" <> I.Busy);
  run bn 2000;
  check_eq "controller" show_status I.Done (I.status ca "i2c_node");
  check_eq "value" show_hex 0xA5 (int (I.read ca "i2c_node" "value"));
  check_eq "target's register" show_hex 0x07 (int (I.read cb "i2c_node" "reg"));
  check_eq "target took read_data" show_int 0 (I.level cb "i2c_node" "read_data");
  check_eq "target writes" show_hexes [] (drain cb "i2c_node" "writes");
  check_eq "start condition" show_edges [ (81, false) ] (List.filteri (fun i _ -> i = 0) (edges bn "sda"));
  check_eq "first SCL edges" show_edges [ (120, false); (198, true); (273, false) ] (List.filteri (fun i _ -> i < 3) (edges bn "scl"));
  let scl = edges bn "scl" in
  let f = List.nth (List.filter (fun (_, v) -> not v) scl) 17 in
  let fc = fst f in
  check_eq "stretched: SCL high at F + 300, next fall at F + 375" show_edges
    [ (fc, false); (fc + 300, true); (fc + 375, false) ]
    (List.filter (fun (c, _) -> c >= fc && c <= fc + 375) scl);
  check_eq "target still serving" show_status I.Busy (I.status cb "i2c_node")

(* Two controllers read registers of device 0x50 at once (both start in
   the same cycle; a third chip is the target). A sends register 0x06, B
   0x05 (MSB first): the address bytes are the same, the register bytes
   differ first at bit 6 (SCL rise 16 of the transaction), where A sends 1
   and B 0: A loses (UM10204 3.1.8) and must switch its SDA output off at
   once. At bit 7 A's 0 against B's 1: a controller that kept driving
   (i2c.ml before, a [monitored] byte) would pull SDA low there and the
   target would read 0x04. A clocks out the rest of the byte, releases SCL
   and fails with Arbitration_lost (2); B reads the register's value. *)
let i2c_register_arbitration () =
  print_endline "i2c: two controllers, the register byte decides (the loser releases SDA)";
  let node n = program n [ place I2c.i2c_node I2c.[ sda => uio 0; scl => uio 1 ] ] in
  let bn =
    bench [ node "i2c_a"; node "i2c_b"; node "i2c_t" ]
      [ ("sda", [ (0, uio 0); (1, uio 0); (2, uio 0) ]); ("scl", [ (0, uio 1); (1, uio 1); (2, uio 1) ]) ]
  in
  let ca = chip bn 0 and cb = chip bn 1 and ct = chip bn 2 in
  List.iter (fun (c, r) -> I.write c "i2c_node" "device" (bits 7 0x50); I.write c "i2c_node" "register" (bits 8 r)) [ (ca, 0x06); (cb, 0x05) ];
  I.write ct "i2c_node" "my_addr" (bits 7 0x50);
  ignore (I.push ct "i2c_node" "read_data" (bits 8 0x3C));
  (* the cycles A drives SDA low *)
  let a_low = ref [] in
  drive bn "sda" (fun c ->
      let o = (I.outputs ca).(I.index (uio 0)) in
      if o.enable && not o.value then a_low := c :: !a_low;
      None);
  I.start ca "i2c_node" "read_register";
  I.start cb "i2c_node" "read_register";
  I.start ct "i2c_node" "target";
  run_until ~limit:400_000 bn (fun () -> I.status cb "i2c_node" <> I.Busy);
  run bn 2000;
  check_eq "B" show_status I.Done (I.status cb "i2c_node");
  check_eq "B's value" show_hex 0x3C (int (I.read cb "i2c_node" "value"));
  check_eq "A" show_status (I.Failed 2) (I.status ca "i2c_node");
  check_eq "the target's register: B's" show_hex 0x05 (int (I.read ct "i2c_node" "reg"));
  let rises = List.filter_map (fun (c, v) -> if v then Some c else None) (edges bn "scl") in
  let r16 = List.nth rises 15 in
  check_eq "A drives SDA low after its lost bit (rise 16)" show_ints [] (List.filter (fun c -> c > r16) !a_low);
  check "A drove SDA (START, address)" (!a_low <> [])

(* ---------------- CAN ---------------- *)

(* A reference encoder (ISO 11898-1), independent of the interpreter: SOF
   to the CRC, stuffed; standard frame, RTR 0. *)
let can_wire_bits ~id ~dlc ~data =
  let bits v n = List.init n (fun i -> (v lsr (n - 1 - i)) land 1 = 1) in
  let pre = (false :: bits id 11) @ [ false; false; false ] @ bits dlc 4 @ List.concat_map (fun b -> bits b 8) data in
  let crc = List.fold_left (fun r b -> let f = b <> ((r lsr 14) land 1 = 1) in ((r lsl 1) lxor if f then 0x4599 else 0) land 0x7fff) 0 pre in
  let rec stuff run last = function
    | [] -> []
    | b :: rest ->
        let run = if Some b = last then run + 1 else 1 in
        if run = 5 then b :: (not b) :: stuff 1 (Some (not b)) rest else b :: stuff run (Some b) rest
  in
  stuff 0 None (pre @ bits crc 15)

(* Both nodes: wait bus_idle (11 bits = 1320 cycles: stable at 1319, acts at
   1320), goto Idle (1321); A's wait finds a word at once (S = E = 1322);
   branch (1323), branch ~:pending (1324), pop 99 bits (7: 1325..1331),
   pending := 1 (1332), packed := queued (10 register words: 1333..1342),
   bit12 := mux2 (2: 1343, 1344), crc_ok := 1 (1345), goto (1346): the
   send's S = 1347, SOF on the wire at 1348; bit n from 1348 + 120n.

   B sees SOF at 1350, its wait acts at 1351; branch (1352), goto (1353),
   the receive's grid from 1354, 4 cycles late; the next recessive-to-
   dominant edge shortens a bit by 4 (at most sjw = 6). In the ACK slot B
   drives dominant from its change: 3 cycles after the slot starts on the
   wire, until its next change, 3 after the delimiter starts. *)
let can () =
  print_endline "can: node A sends id 0x123, 2 bytes, to node B";
  let a = program "can_a" [ place Can.can_node Can.[ can_tx => uo 1; can_rx => ui 0 ] ] in
  let b = program "can_b" [ place Can.can_node Can.[ can_tx => uo 1; can_rx => ui 0 ] ] in
  let bn = bench [ a; b ] [ ("bus", [ (0, uo 1); (0, ui 0); (1, uo 1); (1, ui 0) ]) ] in
  let ca = chip bn 0 and cb = chip bn 1 in
  let module B = Hardcaml.Bits in
  let word ~ide ~id ~id_ext ~rtr ~dlc ~data =
    B.concat_msb [ bits 1 ide; bits 11 id; bits 18 id_ext; bits 1 rtr; bits 4 dlc; B.of_int64 ~width:64 data ]
  in
  let data = 0xBEEF000000000000L in
  ignore (I.push ca "can_node" "tx_queue" (word ~ide:0 ~id:0x123 ~id_ext:0 ~rtr:0 ~dlc:2 ~data));
  I.start ca "can_node" "node";
  I.start cb "can_node" "node";
  run bn 30_000;
  (match I.pop cb "can_node" "rx_frames" with
  | Some w -> check_eq "frame received" B.to_string (word ~ide:0 ~id:0x123 ~id_ext:0 ~rtr:0 ~dlc:2 ~data) w
  | None -> check "frame received" false);
  check_eq "A: not pending" show_int 0 (int (I.read ca "can_node" "pending"));
  check_eq "A: tx_errors" show_int 0 (int (I.read ca "can_node" "tx_errors"));
  check_eq "B: rx_errors" show_int 0 (int (I.read cb "can_node" "rx_errors"));
  check_eq "A: transmitted" show_int 1 (int (I.read ca "can_node" "transmitted"));
  let n_ack = List.length (can_wire_bits ~id:0x123 ~dlc:2 ~data:[ 0xBE; 0xEF ]) + 1 in
  let sof = 1348 in
  let bus = edges bn "bus" in
  check_eq "SOF" show_edges [ (sof, false) ] (List.filteri (fun i _ -> i = 0) bus);
  let ack = sof + (120 * n_ack) + 3 in
  check_eq "ACK slot" show_edges [ (ack, false); (ack + 120, true) ] (List.filter (fun (c, _) -> c >= ack - 3 && c <= ack + 120) bus);
  (* the frame's other edges: the reference's bits, on A's grid *)
  let wire = can_wire_bits ~id:0x123 ~dlc:2 ~data:[ 0xBE; 0xEF ] @ [ true ] in
  let _, _, want =
    List.fold_left (fun (i, prev, acc) b -> (i + 1, b, if b <> prev then (sof + (120 * i), b) :: acc else acc)) (0, true, []) wire
  in
  let want = List.rev want in
  check_eq "frame edges, SOF to CRC delimiter" show_edges want (List.filter (fun (c, _) -> c < ack - 3) bus)

(* Both nodes have a frame: both start SOF at 1348 (the same steps). At
   ID bit 5 (wire bit 6) A sends 1 (0x123) and B 0 (0x100): A has lost;
   from that bit its frame is a receive. It reads B's frame (the vars hold
   the winner's), ACKs it as a receiver does, delivers it, and sends its own
   once the bus is free again, which B receives. *)
let can_arbitration () =
  print_endline "can: A (0x123) and B (0x100) start together; B wins arbitration";
  let a = program "can_a" [ place Can.can_node Can.[ can_tx => uo 1; can_rx => ui 0 ] ] in
  let b = program "can_b" [ place Can.can_node Can.[ can_tx => uo 1; can_rx => ui 0 ] ] in
  let bn = bench [ a; b ] [ ("bus", [ (0, uo 1); (0, ui 0); (1, uo 1); (1, ui 0) ]) ] in
  let ca = chip bn 0 and cb = chip bn 1 in
  let module B = Hardcaml.Bits in
  let word ~id ~dlc ~data = B.concat_msb [ bits 1 0; bits 11 id; bits 18 0; bits 1 0; bits 4 dlc; B.of_int64 ~width:64 data ] in
  let wa = word ~id:0x123 ~dlc:1 ~data:0x5A00000000000000L and wb = word ~id:0x100 ~dlc:2 ~data:0x1234000000000000L in
  ignore (I.push ca "can_node" "tx_queue" wa);
  ignore (I.push cb "can_node" "tx_queue" wb);
  I.start ca "can_node" "node";
  I.start cb "can_node" "node";
  run bn 60_000;
  let frames c = List.map B.to_string (List.of_seq (Seq.unfold (fun () -> Option.map (fun w -> (w, ())) (I.pop c "can_node" "rx_frames")) ())) in
  check_eq "A received B's frame" (String.concat ",") [ B.to_string wb ] (frames ca);
  check_eq "B received A's frame" (String.concat ",") [ B.to_string wa ] (frames cb);
  List.iter
    (fun (n, c) ->
      check_eq (n ^ ": pending") show_int 0 (int (I.read c "can_node" "pending"));
      check_eq (n ^ ": tx_errors") show_int 0 (int (I.read c "can_node" "tx_errors"));
      check_eq (n ^ ": rx_errors") show_int 0 (int (I.read c "can_node" "rx_errors")))
    [ ("A", ca); ("B", cb) ];
  check_eq "SOF" show_edges [ (1348, false) ] (List.filteri (fun i _ -> i = 0) (edges bn "bus"))

(* ---------------- 1-Wire ---------------- *)

(* Master (onewire.ml command): branch (0), branch fast (1), drive dq low
   (2), hold 480 us (S = 3: low on the wire at 4; E = 28802), drive
   released (28803), hold 70 us (S = 28804: high at 28805; E = 33003),
   present := (33004), hold 410 us (33005 .. 57604), branch (57605),
   branch (57606), on_bus's branch (57607), the send's setup: rom_byte, a
   4-way mux on a 2-bit param (3 + 1 = 4: 57608 .. 57611); S = 57612: slot
   k issued at 57612 + 4200k (wire + 1); a 0 is low 3600 cycles, a 1 360.

   Device: low seen from 6: stable 24000 at 24005, acts 24006; wait (is dq
   high): seen at 28807, acts at 28808; hold 15 us (28809 .. 29708); drive
   low (29709), hold 120 us (S = 29710: low on the wire at 29711), drive
   released (36910); the receive's S = 36911: high at 36912. *)
let onewire () =
  print_endline "1-wire: skip ROM, write 0xBE, read 2 bytes";
  let a = program "ow_master" [ place Onewire.onewire_master Onewire.[ dq => uio 0; spu => uo 0 ] ] in
  let b = program "ow_device" [ place Protos.Onewire_device.onewire_device Protos.Onewire_device.[ dq => uio 0 ] ] in
  let bn = bench [ a; b ] [ ("dq", [ (0, uio 0); (1, uio 0) ]) ] in
  let ca = chip bn 0 and cb = chip bn 1 in
  let m = "onewire_master" and d = "onewire_device" in
  I.write ca m "rom_command" (bits 2 0);
  I.write ca m "writes" (bits 8 1);
  I.write ca m "reads" (bits 8 2);
  ignore (I.push ca m "tx_bytes" (bits 8 0xBE));
  I.write cb d "d0" (bits 8 0x3C);
  I.write cb d "d1" (bits 8 0xA5);
  I.start ca m "command";
  I.start cb d "serve";
  run_until ~limit:1_000_000 bn (fun () -> I.status ca m <> I.Busy);
  check_eq "master" show_status I.Done (I.status ca m);
  check_eq "bytes read" show_hexes [ 0x3C; 0xA5 ] (drain ca m "rx_bytes");
  check_eq "device: ROM command" show_hex 0xCC (int (I.read cb d "cmd"));
  check_eq "device: function" show_hex 0xBE (int (I.read cb d "func"));
  (* the core (boards/onewire.ml): the reset low from idle at 3 for 480 us,
     the presence low 15 us (900) after dq reads high (+ the read latency), the first slot 12
     cycles after J's end (from the reset's stamp), a slot every 4200;
     the old model's as above *)
  check_either "reset, presence, first 3 slots" show_edges
    ~core:[ (3, false); (28803, true); (29709, false); (36909, true); (57615, false); (61215, true); (61815, false); (65415, true); (66015, false); (66375, true) ]
    ~old:[ (4, false); (28805, true); (29711, false); (36912, true); (57613, false); (61213, true); (61813, false); (65413, true);
      (66013, false); (66373, true) ]
    (List.filteri (fun i _ -> i < 10) (edges bn "dq"))

(* ---------------- Two ~ons cutting a wait ---------------- *)

(* Idle waits for c (timeout 3000). An input that changes on the wire at w
   is seen at w + 2; an ~on (or the wait's end) acts at w + 3; a cut there
   ends the step, and the target starts at w + 4: its push acts at w + 4,
   drive o (w + 5), hold: S = w + 6, o on the wire at w + 7.
   - 100: a and c rise together: the ~on beats the wait's own end: A
     (push 2 at 104; o high at 107, low at 158 after the 50-cycle hold).
   - 400: b rises: B (push 3 at 404).
   - 700: a rises again (it fell at 600): A (o high at 707); 730: b rises
     again (it fell at 720) during A's hold: B cuts it at 733, pushes 3 at
     734 and drives o low: on the wire at 737.
   - 900: a and b rise together (both fell at 800): the first listed, A
     (o high 907, low 958); B's pending entry drops.
   - 1100: c alone: the wait ends at 1103 (push 1 at 1104).
   - a host stop before cycle 1300: the wait is cut there, the end at
     1301 (o rests low). *)
let ons () =
  print_endline "machine: two ~ons cutting a wait";
  let p = program "watch" [ place Protos.Watcher.watcher Protos.Watcher.[ a => ui 0; b => ui 1; c => ui 2; o => uo 0 ] ] in
  let bn = bench [ p ] [ ("a", [ (0, ui 0) ]); ("b", [ (0, ui 1) ]); ("c", [ (0, ui 2) ]); ("o", [ (0, uo 0) ]) ] in
  let c0 = chip bn 0 and w = "watcher" in
  let level f = fun cy -> Some { I.value = f cy; enable = true } in
  drive bn "a" (level (fun c -> (c >= 100 && c < 600) || (c >= 700 && c < 800) || c >= 900));
  drive bn "b" (level (fun c -> (c >= 400 && c < 720) || (c >= 730 && c < 800) || c >= 900));
  drive bn "c" (level (fun c -> (c >= 100 && c < 110) || (c >= 1100 && c < 1110)));
  I.start c0 w "watch";
  let log = ref [] in
  for _ = 0 to 1299 do
    let before = I.level c0 w "log" in
    step bn;
    if I.level c0 w "log" > before then log := (bn.now - 1, List.nth (List.rev (drain c0 w "log")) 0) :: !log
  done;
  check_eq "log (cycle, entry)" (fun l -> String.concat " " (List.map (fun (c, v) -> Printf.sprintf "%d:%d" c v) l))
    [ (104, 2); (404, 3); (704, 2); (734, 3); (904, 2); (1104, 1) ]
    (List.rev !log);
  check_eq "o edges" show_edges [ (107, true); (158, false); (707, true); (737, false); (907, true); (958, false) ] (edges bn "o");
  I.stop c0 w;
  run bn 1;
  check_eq "stop: still ending at 1300" show_status I.Busy (I.status c0 w);
  run bn 1;
  check_eq "stopped after 1301" show_status I.Stopped (I.status c0 w)

(* ---------------- Copies ---------------- *)

(* boards.ml uart_proxy: uo 0 copies ui 0 (as seen: 3 cycles late) where
   the glitcher's inout does not drive it. ui 0 falls at 100 and rises at
   200: uo 0 at 103 and 203. Glitch (delay 300, length 50): hold 300 (S =
   0, E = 299), drive low (300), hold 50 (S = 301: low on uo 0 at 302; E =
   350), drive released (351); the end at 352 rests the pin (released):
   the copy shows again at 353. *)
let copies () =
  print_endline "copy: uo 0 copies ui 0; the glitcher overrides it";
  let bn = bench [ Proto.ir Boards.uart_proxy ] [ ("in", [ (0, ui 0) ]); ("out", [ (0, uo 0) ]) ] in
  let c0 = chip bn 0 in
  drive bn "in" (fun c -> Some { I.value = c < 100 || c >= 200; enable = true });
  I.write c0 "glitcher" "delay" (bits 16 300);
  I.write c0 "glitcher" "length" (bits 16 50);
  I.start c0 "glitcher" "pulse";
  run bn 500;
  check_eq "glitcher" show_status I.Done (I.status c0 "glitcher");
  (* the core version (dsl/core/boards/glitch.ml: the port's idle follows
     ui 0; the pulse two idle Configs at deadlines): each edge within 2 *)
  let want = [ (103, false); (203, true); (302, false); (353, true) ] and got = edges bn "out" in
  check ("uo 0 edges (within 2): want " ^ show_edges want ^ ", got " ^ show_edges got)
    (List.length want = List.length got && List.for_all2 (fun (a, x) (b, y) -> x = y && abs (a - b) <= 2) want got)

let tests =
  [ ("uart", uart); ("spi_write", spi_write); ("spi_read", spi_read); ("i2c", i2c); ("i2c_register_arbitration", i2c_register_arbitration); ("can", can);
    ("can_arbitration", can_arbitration); ("onewire", onewire); ("ons", ons); ("copies", copies) ]
  @ T_paths.tests @ T_examples.tests @ T_fanout_sync.tests @ T_fanout_async.tests @ T_fanout_misc.tests
  @ T_fanout_bus.tests @ T_fanout_pulse.tests @ T_fanout_lanes.tests @ T_lower.tests @ T_fuzz.tests
