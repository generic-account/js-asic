(* Board tests: the programs of dsl/examples/boards.ml, each against a
   partner (a second chip, a loopback, or a behavioural model written
   here), checked against cycles worked out from proto.mli and against the
   protocols' standards. As in test_interp.ml: an engine's issue in cycle n
   is on the wire in n + 1, and it sees the wire of n - 2 in n. *)
open Protodsl
open Dut
open Harness
module I = Interp

let ui = Proto.ui and uo = Proto.uo and uio = Proto.uio

(* ---------------- Helpers ---------------- *)

let lsb_bits n v = List.init n (fun i -> (v lsr i) land 1 = 1)
let msb_bits n v = List.init n (fun i -> (v lsr (n - 1 - i)) land 1 = 1)
let of_lsb_bits l = List.fold_left (fun (acc, i) b -> ((if b then acc lor (1 lsl i) else acc), i + 1)) (0, 0) l |> fst
let of_msb_bits l = List.fold_left (fun acc b -> (acc lsl 1) lor if b then 1 else 0) 0 l

(* A waveform an outside driver plays: one level per cycle, kept after the end. *)
let wave n init = Array.make n init

let set w c v =
  for i = max 0 c to Array.length w - 1 do
    w.(i) <- v
  done

let play w c = Some { I.value = w.(min c (Array.length w - 1)); enable = true }

(* A net's level in cycle [c], from its edges. *)
let level_at bn name ~init c = List.fold_left (fun l (t, v) -> if t <= c then v else l) init (edges bn name)

(* The edges a list of levels, one per [period] cycles from cycle [at], makes
   on a line that idles at [idle] before and after. *)
let edges_of ~idle ~at ~period levels =
  let _, acc, last =
    List.fold_left
      (fun (k, acc, prev) l -> (k + 1, (if l <> prev then (at + (period * k), l) :: acc else acc), l))
      (0, [], idle) levels
  in
  let n = List.length levels in
  List.rev (if last <> idle then (at + (period * n), idle) :: acc else acc)

(* A UART character, 8E1 (uart.ml), as levels: start, 8 bits LSB first,
   even parity, stop. *)
let uart_char b =
  let d = lsb_bits 8 b in
  (false :: d) @ [ List.fold_left ( <> ) false d; true ]

let show_bools l = String.concat "" (List.map (fun b -> if b then "1" else "0") l)

(* ---------------- uart: full duplex ---------------- *)

(* Two chips with the [uart] board, A.tx -> B.rx and B.tx -> A.rx, both
   directions at once at different rates (each process has its own
   baud_divisor): A -> B at 20 cycles a bit, B -> A at 32. Each
   transmitter pops in cycle 0 and its send starts at S = 1: the first
   start bit is on the wire at 2, and the characters follow back to back
   (the grid continues through the run: goto, pop), so the wire is the
   8E1 characters of the bytes, bit after bit, from cycle 2, each bit the
   divisor long: 3 bytes are 3 x 11 bits. *)
let uart_duplex () =
  print_endline "uart (board): full duplex between two chips, 20 and 32 cycles a bit";
  let p = Proto.ir Boards.uart in
  let bn = bench [ p; p ] [ ("ab", [ (0, uo 0); (1, ui 0) ]); ("ba", [ (1, uo 0); (0, ui 0) ]) ] in
  let ca = chip bn 0 and cb = chip bn 1 in
  I.write ca "transmitter" "baud_divisor" (bits 16 20);
  I.write cb "receiver" "baud_divisor" (bits 16 20);
  I.write cb "transmitter" "baud_divisor" (bits 16 32);
  I.write ca "receiver" "baud_divisor" (bits 16 32);
  let a_bytes = [ 0x55; 0xA5; 0x00 ] and b_bytes = [ 0xFF; 0x3C ] in
  List.iter (fun v -> ignore (I.push ca "transmitter" "tx_data" (bits 8 v))) a_bytes;
  List.iter (fun v -> ignore (I.push cb "transmitter" "tx_data" (bits 8 v))) b_bytes;
  List.iter (fun c -> I.start c "transmitter" "send_bytes"; I.start c "receiver" "receive_bytes") [ ca; cb ];
  run bn 1500;
  check_eq "B received A's bytes (0 @: byte)" show_hexes a_bytes (drain cb "receiver" "rx_data");
  check_eq "A received B's bytes" show_hexes b_bytes (drain ca "receiver" "rx_data");
  check_eq "A -> B wire: 8E1 at 20 cycles a bit from cycle 2" show_edges
    (edges_of ~idle:true ~at:2 ~period:20 (List.concat_map uart_char a_bytes))
    (edges bn "ab");
  check_eq "B -> A wire: 8E1 at 32 cycles a bit from cycle 2" show_edges
    (edges_of ~idle:true ~at:2 ~period:32 (List.concat_map uart_char b_bytes))
    (edges bn "ba")

(* ---------------- uart: a character right after a framing error ---------------- *)

(* r4-chip2 (verif/e2e_hw finding 1): at 16 cycles a bit (the shortest),
   a character with its stop bit low from 100, the line high 8 cycles
   after that stop bit (uart.ml: the next start bit may fall half a stop
   bit after its read), then a good character. The receiver delivers
   1 @: 2 (framing) and then the byte: its ~else_ path must have the
   receive ready as soon as the ok path has (the barrel's port item stays
   armed; an abort and a new item there missed this start bit). *)
let uart_after_framing () =
  print_endline "uart (board): a character 8 cycles after a framing error, 16 cycles a bit";
  let bn = bench [ Proto.ir Boards.uart ] [ ("rx", [ (0, ui 0) ]) ] in
  let c0 = chip bn 0 in
  let w = wave 1200 true in
  let bad = List.filteri (fun i _ -> i < 10) (uart_char 0x00) @ [ false ] in
  List.iteri (fun k b -> set w (100 + (16 * k)) b) (bad @ [ true ]);
  List.iteri (fun k b -> set w (100 + (16 * 11) + 8 + (16 * k)) b) (uart_char 0x5A);
  drive bn "rx" (play w);
  I.write c0 "receiver" "baud_divisor" (bits 16 16);
  I.start c0 "receiver" "receive_bytes";
  run bn 1000;
  check_eq "receiver delivered" show_hexes [ 0x102; 0x05A ] (drain c0 "receiver" "rx_data")

(* ---------------- uart_proxy: the receiver taps the copied line ---------------- *)

(* The line from device A (ui 0) carries two 8E1 characters at 20 cycles
   a bit from cycle 100, then one with a bad stop bit from 700 (its stop
   bit low; the line high again after it). The receiver delivers 0 @: byte
   for each good one and 1 @: 2 (framing) for the bad one; uo 0 copies the
   line 3 cycles late throughout (the glitcher is not started). *)
let uart_proxy () =
  print_endline "uart_proxy (board): the receiver sees what passes through";
  let bn = bench [ Proto.ir Boards.uart_proxy ] [ ("in", [ (0, ui 0) ]); ("out", [ (0, uo 0) ]) ] in
  let c0 = chip bn 0 in
  let w = wave 2000 true in
  List.iteri (fun k b -> set w (100 + (20 * k)) b) (List.concat_map uart_char [ 0x5A; 0xC3 ]);
  let bad = List.filteri (fun i _ -> i < 10) (uart_char 0x11) @ [ false; false ] in
  List.iteri (fun k b -> set w (700 + (20 * k)) b) (bad @ [ true ]);
  drive bn "in" (play w);
  I.write c0 "receiver" "baud_divisor" (bits 16 20);
  I.start c0 "receiver" "receive_bytes";
  run bn 1500;
  check_eq "receiver delivered" show_hexes [ 0x05A; 0x0C3; 0x102 ] (drain c0 "receiver" "rx_data");
  check_eq "uo 0 is ui 0, 3 cycles late" show_edges
    (List.map (fun (c, v) -> (c + 3, v)) (edges bn "in"))
    (edges bn "out")

(* ---------------- spi_pair: two targets, one MISO ---------------- *)

(* A controller model, SPI mode 0, half period [half] (8 cycles: 3.75
   MHz; spi.ml's targets take a period of 10 or more): CS low at [at]; bit
   k's MOSI set at at + half + 2 half k with SCK low, SCK rises half later
   and falls half after that; CS high half after the last fall. It samples
   MISO at each rise (the wire level in that cycle). *)
type spi_model = { sck : bool array; mosi : bool array; cs : bool array array }

let spi_xfer m ~half ~at ~cs bytes =
  List.iter (fun i -> set m.cs.(i) at false) cs;
  let bs = List.concat_map (msb_bits 8) bytes in
  List.iteri
    (fun k b ->
      let f = at + half + (2 * half * k) in
      set m.mosi f b;
      set m.sck (f + half) true;
      set m.sck (f + (2 * half)) false)
    bs;
  let e = at + half + (2 * half * List.length bs) in
  List.iter (fun i -> set m.cs.(i) (e + half) true) cs;
  List.init (List.length bs) (fun k -> at + (2 * half) + (2 * half * k))

let spi_bytes bn rises =
  let rec go acc = function
    | [] -> List.rev acc
    | l ->
        let byte = List.filteri (fun i _ -> i < 8) l and rest = List.filteri (fun i _ -> i >= 8) l in
        go (of_msb_bits (List.map (level_at bn "miso" ~init:true) byte) :: acc) rest
  in
  go [] rises

(* T1 (from 20): target 1 (CS on ui 2) writes 0x11, 0x22 to register 3.
   T2 (from 500): target 2 (ui 3) reads (0x85): its bytes 0xC3, 0x3C; target
   1 stays off MISO, so no conflict. MISO changes 3 cycles after the SCK
   fall on the wire (seen 2 late, issued 1 before the wire): spi.ml's
   change edge. MISO is a pin each (uio 0, uio 1: a chip pin has one
   driver) tied on the board (the net miso); MOSI too (ui 1, ui 4: a
   chip pin is one port). T3 (from 1000): both
   selected, both read: both drive the tied net, a contention outside
   the chip; the bench's net resolves low first (0xF0 and 0x0F: 0x00).
   The pads' conflict flag is not checked: the core reference sets it
   for a pad driving against its net, the old one for two drivers of a
   chip pin, which the board no longer has. *)
let spi_pair () =
  print_endline "spi_pair (board): two targets on one MISO";
  let n = 1600 and half = 8 in
  let m = { sck = wave n false; mosi = wave n false; cs = [| wave n true; wave n true |] } in
  let r1 = spi_xfer m ~half ~at:20 ~cs:[ 0 ] [ 0x03; 0x11; 0x22 ] in
  let r2 = spi_xfer m ~half ~at:500 ~cs:[ 1 ] [ 0x85; 0; 0 ] in
  let r3 = spi_xfer m ~half ~at:1000 ~cs:[ 0; 1 ] [ 0x80; 0 ] in
  let bn =
    bench [ Proto.ir Boards.spi_pair ]
      [ ("sck", [ (0, ui 0) ]); ("mosi", [ (0, ui 1); (0, ui 4) ]); ("cs1", [ (0, ui 2) ]); ("cs2", [ (0, ui 3) ]); ("miso", [ (0, uio 0); (0, uio 1) ]) ]
  in
  drive bn "sck" (play m.sck);
  drive bn "mosi" (play m.mosi);
  drive bn "cs1" (play m.cs.(0));
  drive bn "cs2" (play m.cs.(1));
  let c0 = chip bn 0 and t1 = "spi_target#1" and t2 = "spi_target#2" in
  List.iter (fun v -> ignore (I.push c0 t2 "read_data" (bits 8 v))) [ 0xC3; 0x3C ];
  I.start c0 t1 "serve";
  I.start c0 t2 "serve";
  run bn 900;
  check_eq "T1: MISO released (pulled up)" show_hexes [ 0xFF; 0xFF; 0xFF ] (spi_bytes bn r1);
  check_eq "T2: read" show_hexes [ 0xFF; 0xC3; 0x3C ] (spi_bytes bn r2);
  check_eq "target 1 writes" show_hexes [ 0x0311; 0x0322 ] (drain c0 t1 "writes");
  check_eq "target 2 writes" show_hexes [] (drain c0 t2 "writes");
  check "no conflict yet" (not (I.conflict c0 (uio 0)));
  (* every MISO edge of the read's data bytes is 3 cycles after an SCK fall *)
  let falls = List.filter_map (fun (c, v) -> if v then None else Some c) (edges bn "sck") in
  let data_from = List.nth r2 8 - half and data_to = List.nth r2 23 in
  let miso = List.filter (fun (c, _) -> c >= data_from && c <= data_to) (edges bn "miso") in
  check "MISO data edges at an SCK fall + 3" (miso <> [] && List.for_all (fun (c, _) -> List.mem (c - 3) falls) miso);
  check_eq "T2 data edges" show_edges
    (edges_of ~idle:true ~at:(List.nth r2 8 - half + 3) ~period:(2 * half) (List.concat_map (msb_bits 8) [ 0xC3; 0x3C ])
    |> List.filter (fun (c, _) -> c <= data_to))
    miso;
  List.iter (fun v -> ignore (I.push c0 t1 "read_data" (bits 8 v))) [ 0xF0 ];
  List.iter (fun v -> ignore (I.push c0 t2 "read_data" (bits 8 v))) [ 0x0F ];
  run bn (n - 900);
  check_eq "T3: both drive the tied net; low wins" show_hexes [ 0xFF; 0x00 ] (spi_bytes bn r3);
  List.iter (fun t -> check_eq (t ^ " still serving") show_status I.Busy (I.status c0 t)) [ t1; t2 ]

(* ---------------- i2c_pair: controller and target on one chip ---------------- *)

(* The nodes on pins of their own (node 1 uio 0 / uio 1, node 2 uio 2 /
   uio 3: a chip pin has one driver), tied on the board (the nets sda and
   scl: the wired AND outside the chip). Node 1 reads register 0x07 of device 0x50; node 2 is that target. The
   bus's timing against UM10204 Table 10, Fast-mode (in cycles of 16.7
   ns): t_HD;STA >= 0.6 us (36), t_LOW >= 1.3 us (78), t_HIGH >= 0.6 us
   (36), f_SCL <= 400 kHz (period >= 150), t_SU;STA >= 36, t_SU;STO >= 36,
   t_SU;DAT >= 100 ns (6); SDA changes while SCL is high only for START,
   the repeated START and STOP. *)
let i2c_pair () =
  print_endline "i2c_pair (board): node 1 reads node 2's register";
  let bn = bench [ Proto.ir Boards.i2c_pair ] [ ("sda", [ (0, uio 0); (0, uio 2) ]); ("scl", [ (0, uio 1); (0, uio 3) ]) ] in
  let c0 = chip bn 0 and a = "i2c_node#1" and b = "i2c_node#2" in
  I.write c0 a "device" (bits 7 0x50);
  I.write c0 a "register" (bits 8 0x07);
  I.write c0 b "my_addr" (bits 7 0x50);
  ignore (I.push c0 b "read_data" (bits 8 0xA5));
  I.start c0 a "read_register";
  I.start c0 b "target";
  run_until ~limit:200_000 bn (fun () -> I.status c0 a <> I.Busy);
  run bn 500;
  check_eq "controller" show_status I.Done (I.status c0 a);
  check_eq "value" show_hex 0xA5 (int (I.read c0 a "value"));
  check_eq "target's register" show_hex 0x07 (int (I.read c0 b "reg"));
  check_eq "target took read_data" show_int 0 (I.level c0 b "read_data");
  let scl = edges bn "scl" and sda = edges bn "sda" in
  let scl_at c = level_at bn "scl" ~init:true c in
  (* SDA edges while SCL is high: START, Sr, STOP *)
  let special = List.filter (fun (c, _) -> scl_at c && scl_at (c - 1)) sda in
  check_eq "SDA moves with SCL high: START, Sr, STOP" show_bools [ false; false; true ] (List.map snd special);
  let pairs l = List.combine (List.filteri (fun i _ -> i < List.length l - 1) l) (List.tl l) in
  let lows = List.filter_map (fun ((c, v), (d, _)) -> if not v then Some (d - c) else None) (pairs scl) in
  let highs = List.filter_map (fun ((c, v), (d, _)) -> if v then Some (d - c) else None) (pairs scl) in
  let rises = List.filter_map (fun (c, v) -> if v then Some c else None) scl in
  let periods = List.map (fun (a, b) -> b - a) (pairs rises) in
  let mn l = List.fold_left min max_int l in
  Printf.printf "  (SCL low min %d, high min %d, period min %d cycles)\n" (mn lows) (mn highs) (mn periods);
  check "t_LOW >= 78" (mn lows >= 78);
  check "t_HIGH >= 36" (mn highs >= 36);
  check "SCL period >= 150 (400 kHz)" (mn periods >= 150);
  (match special with
  | [ (s, _); (sr, _); (p, _) ] ->
      let next_scl_fall t = List.find (fun (c, v) -> c > t && not v) scl |> fst in
      let last_scl_rise t = List.fold_left (fun acc (c, v) -> if v && c < t then c else acc) 0 scl in
      check "t_HD;STA >= 36 (START)" (next_scl_fall s - s >= 36);
      check "t_HD;STA >= 36 (Sr)" (next_scl_fall sr - sr >= 36);
      check "t_SU;STA >= 36" (sr - last_scl_rise sr >= 36);
      check "t_SU;STO >= 36" (p - last_scl_rise p >= 36)
  | _ -> check "START, Sr, STOP found" false);
  (* data set up before the next rise *)
  let data = List.filter (fun (c, _) -> not (scl_at c)) sda in
  let setup = List.filter_map (fun (c, _) -> List.find_opt (fun r -> r > c) rises |> Option.map (fun r -> r - c)) data in
  check "t_SU;DAT >= 6" (setup <> [] && mn setup >= 6)

(* ---------------- probe_and_can: SWD and CAN side by side ---------------- *)

(* An SWD target model (ADIv5.2 B4), on SWCLK rises (the wire level in the
   rise's cycle). A request starts with a 1 at a rise: Start APnDP RnW A2
   A3 Par Stop Park (rises 1..8), turnaround (9), ACK (10..12, ours, LSB
   first: OK = 1,0,0). A read with OK: RDATA (13..44) and its even parity
   (45), ours, then turnaround (46). A write with OK: turnaround (13),
   WDATA (14..45), parity (46), the host's 8 idle bits (47..54). WAIT and
   FAULT: turnaround (13), the end. Our bits change the cycle after the
   rise before theirs, as a target that changes on the rising edge. *)
type swd_resp = Ok_read of int | Ok_write | Wait | Bad_parity of int

type swd_model = {
  mutable n : int; (* rise in the frame; 0: between frames *)
  mutable req : bool list;
  mutable resp : swd_resp list;
  mutable cur : swd_resp;
  mutable out : bool option; (* what we drive *)
  mutable sent : bool list; (* our bits still to drive after the next rise *)
  mutable wbits : bool list;
  mutable requests : (int * int * int * bool) list; (* apndp, rnw, a[3:2], parity good *)
  mutable writes : (int * bool) list; (* wdata, parity good *)
  mutable len : int;
  mutable prev_clk : bool;
  mutable clash : bool;
}

let swd_model resp =
  { n = 0; req = []; resp; cur = Wait; out = None; sent = []; wbits = []; requests = []; writes = []; len = 0; prev_clk = false; clash = false }

let parity l = List.fold_left ( <> ) false l

let swd_step m (o : I.out array) =
  let clk = o.(I.index (uo 0)).value in
  let host = o.(I.index (uio 0)) in
  if host.enable && m.out <> None then m.clash <- true;
  if clk && not m.prev_clk then (
    let b = if host.enable then host.value else true in
    if m.n = 0 then (if b then (m.n <- 1; m.req <- [ true ]))
    else (
      m.n <- m.n + 1;
      if m.n <= 8 then m.req <- m.req @ [ b ];
      if m.n >= 14 && m.n <= 46 && m.cur = Ok_write then m.wbits <- m.wbits @ [ b ]);
    (match m.n with
    | 8 -> (
        match m.req with
        | [ _; ap; rnw; a2; a3; par; _; _ ] ->
            let bit x = if x then 1 else 0 in
            m.requests <- m.requests @ [ (bit ap, bit rnw, bit a2 + (2 * bit a3), par = parity [ ap; rnw; a2; a3 ]) ];
            (match m.resp with r :: rest -> m.cur <- r; m.resp <- rest | [] -> m.cur <- Wait);
            let ack = match m.cur with Wait -> [ false; true; false ] | _ -> [ true; false; false ] in
            let data =
              match m.cur with
              | Ok_read d -> lsb_bits 32 d @ [ parity (lsb_bits 32 d) ]
              | Bad_parity d -> lsb_bits 32 d @ [ not (parity (lsb_bits 32 d)) ]
              | _ -> []
            in
            m.sent <- ack @ data;
            m.len <- (match m.cur with Ok_read _ | Bad_parity _ -> 46 | Ok_write -> 54 | Wait -> 13)
        | _ -> ())
    | _ -> ());
    (* after rise 9 .. : our next bit, or release *)
    if m.n >= 9 then (
      match m.sent with
      | b :: rest when m.n >= 9 ->
          m.out <- Some b;
          m.sent <- rest
      | _ -> m.out <- None);
    if m.n = 46 && m.cur = Ok_write then m.writes <- m.writes @ [ (of_lsb_bits (List.filteri (fun i _ -> i < 32) m.wbits), List.nth m.wbits 32 = parity (List.filteri (fun i _ -> i < 32) m.wbits)) ];
    if m.n >= 8 && m.n = m.len then (m.n <- 0; m.wbits <- []; m.out <- None));
  m.prev_clk <- clk

(* The model drives from the cycle after the rise: it decides in cycle c
   (from the chip's drive in c) what it drives in c + 1. A peer
   (Harness.peer: a copy per side in the e2e). *)
let swd_target resp (w : world) =
  let m = swd_model resp in
  let swdio = w.pin "swdio" and pending = ref None in
  ( m,
    fun () ->
      swdio := !pending;
      swd_step m (w.outs ());
      pending := m.out )

(* A reference CAN encoder (ISO 11898-1), as in test_interp.ml: SOF to
   the CRC, stuffed; a standard data frame. *)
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

(* Chip A runs the SWD host against the model while its CAN node sends a
   frame to chip B's (both chips are the probe_and_can board; B's SWD host
   is not started). SWD (swd.ml): SWCLK = 60 MHz / 15 (t_low 7, t_high 8),
   so rises are 15 cycles apart within a frame; the host changes SWDIO
   t_hold (1) into the low phase: 1 cycle after SWCLK's fall on the wire.
   1. read DP 0: WAIT, then OK 0x2BA01477: two requests, rdata.
   2. write AP 1 (A[3:2] = 1) 0xDEADBEEF, OK.
   3. read with a bad data parity: Parity_error (index 3).
   CAN: as test_interp.ml's [can]: SOF at 1348, frame edges as the
   reference encoder's, on a 120-cycle grid. *)
let probe_and_can () =
  print_endline "probe_and_can (board): SWD host vs a target model, CAN node vs a second one";
  let p = Proto.ir Boards.probe_and_can in
  let bn =
    bench [ p; p ] [ ("swclk", [ (0, uo 0) ]); ("swdio", [ (0, uio 0) ]); ("bus", [ (0, uo 1); (0, ui 0); (1, uo 1); (1, ui 0) ]) ]
  in
  let ca = chip bn 0 and cb = chip bn 1 in
  let target = peer ~auto:true bn (swd_target [ Wait; Ok_read 0x2BA01477; Ok_write; Bad_parity 0x12345678 ]) in
  let m = target.mine in
  let module B = Hardcaml.Bits in
  let word = B.concat_msb [ bits 1 0; bits 11 0x123; bits 18 0; bits 1 0; bits 4 2; B.of_int64 ~width:64 0xBEEF000000000000L ] in
  ignore (I.push ca "can_node" "tx_queue" word);
  I.start ca "can_node" "node";
  I.start cb "can_node" "node";
  let swd tr =
    I.start ca "swd_host" tr;
    run_until ~limit:100_000 bn (fun () -> I.status ca "swd_host" <> I.Busy && I.status ca "swd_host" <> I.Idle)
  in
  I.write ca "swd_host" "ap" (bits 1 0);
  I.write ca "swd_host" "addr" (bits 2 0);
  let t_read = bn.now in
  swd "read";
  check_eq "SWD read" show_status I.Done (I.status ca "swd_host");
  check_eq "rdata" show_hex 0x2BA01477 (int (I.read ca "swd_host" "rdata"));
  check_eq "requests: read DP 0, twice (WAIT retried), parity good" (fun l ->
      String.concat " " (List.map (fun (a, r, ad, ok) -> Printf.sprintf "ap%d/r%d/a%d/%b" a r ad ok) l))
    [ (0, 1, 0, true); (0, 1, 0, true) ] m.requests;
  let rises = List.filter_map (fun (c, v) -> if v && c >= t_read then Some c else None) (edges bn "swclk") in
  let first = List.filteri (fun i _ -> i < 13) rises in
  check_eq "SWCLK rises 15 apart in the WAIT frame" show_ints (List.init 12 (fun _ -> 15))
    (List.map2 ( - ) (List.tl first) (List.filteri (fun i _ -> i < 12) first));
  let falls = List.filter_map (fun (c, v) -> if v then None else Some c) (edges bn "swclk") in
  let req_end = List.nth rises 7 in
  let host_edges = List.filter (fun (c, _) -> c >= t_read && c <= req_end) (edges bn "swdio") in
  check "host's request edges 1 cycle after an SWCLK fall"
    (host_edges <> [] && List.for_all (fun (c, _) -> List.mem (c - 1) falls) host_edges);
  each target (fun m -> m.requests <- []);
  I.write ca "swd_host" "ap" (bits 1 1);
  I.write ca "swd_host" "addr" (bits 2 1);
  I.write ca "swd_host" "wdata" (bits 32 0xDEADBEEF);
  swd "write";
  check_eq "SWD write" show_status I.Done (I.status ca "swd_host");
  check_eq "target got wdata, parity good" (fun l -> String.concat " " (List.map (fun (d, ok) -> Printf.sprintf "0x%x/%b" d ok) l))
    [ (0xDEADBEEF, true) ] m.writes;
  check_eq "write request: AP, A[3:2] = 1" (fun l ->
      String.concat " " (List.map (fun (a, r, ad, ok) -> Printf.sprintf "ap%d/r%d/a%d/%b" a r ad ok) l))
    [ (1, 0, 1, true) ] m.requests;
  I.write ca "swd_host" "ap" (bits 1 0);
  I.write ca "swd_host" "addr" (bits 2 0);
  swd "read";
  check_eq "SWD read, bad parity" show_status (I.Failed 3) (I.status ca "swd_host");
  check "no SWDIO clash (host and target never drive together)" (not m.clash);
  run_until ~limit:100_000 bn (fun () -> I.level cb "can_node" "rx_frames" > 0);
  run bn 2000;
  (match I.pop cb "can_node" "rx_frames" with
  | Some w -> check_eq "CAN frame received" B.to_string word w
  | None -> check "CAN frame received" false);
  check_eq "A: transmitted" show_int 1 (int (I.read ca "can_node" "transmitted"));
  let sof = 1348 in
  let wire = can_wire_bits ~id:0x123 ~dlc:2 ~data:[ 0xBE; 0xEF ] @ [ true ] in
  let bus = edges bn "bus" in
  let want = edges_of ~idle:true ~at:sof ~period:120 wire |> List.filter (fun (c, _) -> c < sof + (120 * (List.length wire - 1))) in
  check_eq "CAN frame edges, SOF to CRC delimiter" show_edges want
    (List.filter (fun (c, _) -> c < sof + (120 * (List.length wire - 1))) bus)

(* ---------------- ethernet: 10BASE-T, Manchester ---------------- *)

(* IEEE 802.3 CRC-32 (3.2.9), the usual reflected form: the FCS bytes are
   its value little-endian, each sent bit 0 first, so the x^31 term goes
   first. *)
let crc32 bytes =
  let c =
    List.fold_left
      (fun c b ->
        let c = ref (c lxor b) in
        for _ = 1 to 8 do
          c := if !c land 1 = 1 then (!c lsr 1) lxor 0xEDB88320 else !c lsr 1
        done;
        !c)
      0xFFFFFFFF bytes
  in
  c lxor 0xFFFFFFFF

let fcs_bytes bytes = let c = crc32 bytes in List.init 4 (fun i -> (c lsr (8 * i)) land 0xFF)

(* A twisted pair: what the far end's comparator shows. The driver
   disabled is idle, read as low; enabled, the pair carries td. *)
let pair bn k _ =
  let o = I.outputs (chip bn k) in
  let td = o.(I.index (uo 0)) and en = o.(I.index (uo 1)) in
  Some { I.value = en.value && td.value; enable = true }

let eth_bench () =
  let p = Proto.ir Boards.ethernet in
  let bn =
    bench [ p; p ]
      [ ("a_td", [ (0, uo 0) ]); ("a_en", [ (0, uo 1) ]); ("b_td", [ (1, uo 0) ]); ("b_en", [ (1, uo 1) ]);
        ("a_rd", [ (0, ui 0) ]); ("b_rd", [ (1, ui 0) ]) ]
  in
  drive bn "b_rd" (pair bn 0);
  drive bn "a_rd" (pair bn 1);
  bn

let frame_bytes seed n =
  let dst = [ 0x02; 0x00; 0x00; 0x00; 0x00; 0x02 ] and src = [ 0x02; 0x00; 0x00; 0x00; 0x00; 0x01 ] in
  dst @ src @ [ 0x88; 0xB5 ] @ List.init (n - 14) (fun i -> (seed + (7 * i)) land 0xFF)

let queue_frame c bytes =
  List.iter (fun v -> ignore (I.push c "eth_tx" "tx_bytes" (bits 8 v))) bytes;
  ignore (I.push c "eth_tx" "tx_length" (bits 16 (List.length bytes)))

(* A sends one 60-byte frame to B. 100 ns bits = 6 cycles, Manchester
   (802.3 7.3.1.1: a 1 is low then high): each bit is two 3-cycle halves,
   (not b, b). The wire of A's td from the preamble's first half (t0, td
   falling from idle high) is the halves of preamble (7 x 55), SFD (D5),
   the 60 bytes and the FCS, each byte bit 0 first, and then td idles high
   from t0 + 6 N (the release at the change of the bit that would
   follow). TP_IDL (14.3.1.2.1): td high at least 250 ns (15 cycles)
   before td_en drops. B's receiver hunts D555, takes 64 whole bytes
   (frame and FCS) until the carrier is lost, the CRC residue matches:
   status Ok (0) @: 64. *)
let ethernet () =
  print_endline "ethernet (board): A sends a 60-byte frame to B";
  let bn = eth_bench () in
  let ca = chip bn 0 and cb = chip bn 1 in
  I.write ca "eth_tx" "seed" (bits 16 0x1234);
  I.write cb "eth_tx" "seed" (bits 16 0xACE1);
  let bytes = frame_bytes 0x30 60 in
  queue_frame ca bytes;
  List.iter (fun c -> I.start c "eth_tx" "transmit"; I.start c "eth_rx" "receive_frames") [ ca; cb ];
  (* rx_bytes is a 16-word flop FIFO: the host drains it as bytes come *)
  let got = ref [] in
  run_until ~limit:20_000 bn (fun () ->
      got := !got @ drain cb "eth_rx" "rx_bytes";
      I.level cb "eth_rx" "rx_status" > 0);
  run bn 1000;
  let got = !got @ drain cb "eth_rx" "rx_bytes" in
  check_eq "B: no overflow" (fun (o, _) -> string_of_bool o) (false, false) (I.fifo_flags cb "eth_rx" "rx_bytes");
  let fcs = fcs_bytes bytes in
  check_eq "B: bytes and FCS" show_hexes (bytes @ fcs) got;
  check_eq "B: rx_status (Ok @: 64)" show_hexes [ 64 ] (drain cb "eth_rx" "rx_status");
  check_eq "A: tx_bytes and tx_length taken" show_ints [ 0; 0 ] [ I.level ca "eth_tx" "tx_bytes"; I.level ca "eth_tx" "tx_length" ];
  check_eq "A: nothing heard" show_ints [] (drain ca "eth_rx" "rx_status");
  let td = edges bn "a_td" in
  match List.find_opt (fun (_, v) -> not v) td with
  | None -> check "A: td moves" false
  | Some (t0, _) ->
      let wire = List.concat_map (lsb_bits 8) ([ 0x55; 0x55; 0x55; 0x55; 0x55; 0x55; 0x55; 0xD5 ] @ bytes @ fcs) in
      let n = List.length wire in
      let halves = List.concat_map (fun b -> [ not b; b ]) wire in
      Printf.printf "  (t0 = %d, %d bits)\n" t0 n;
      check_eq "A: td, Manchester halves from t0, then idle high" show_edges
        (edges_of ~idle:true ~at:t0 ~period:3 halves)
        (List.filter (fun (c, _) -> c >= t0 && c <= t0 + (6 * n)) td);
      let en = edges bn "a_en" in
      (match en with
      | [ (r, true); (f, false) ] ->
          check "td_en rises with the first bit" (r <= t0);
          Printf.printf "  (td_en %d .. %d; td idle from %d)\n" r f (t0 + (6 * n));
          check "TP_IDL: td high >= 15 cycles before td_en drops" (f - (t0 + (6 * n)) >= 15)
      | _ -> check_eq "td_en: one rise, one fall" show_edges [] en)

(* Both have a frame and start together: each hears the other's preamble
   while sending (busy: 450 ns of activity), jams, backs off (4.2.3.2.5:
   r slots of 512 bits, r below 2^min(attempts, 10)) until their random
   draws differ; then one sends, the other defers (quiet: 9.6 us), and
   sends after it. Each receiver reports the collision fragments (Short)
   and finally the other's frame, Ok. *)
let ethernet_collision () =
  print_endline "ethernet (board): A and B start together and collide";
  let bn = eth_bench () in
  let ca = chip bn 0 and cb = chip bn 1 in
  I.write ca "eth_tx" "seed" (bits 16 0x1234);
  I.write cb "eth_tx" "seed" (bits 16 0xACE1);
  let fa = frame_bytes 0x30 60 and fb = frame_bytes 0x91 64 in
  queue_frame ca fa;
  queue_frame cb fb;
  List.iter (fun c -> I.start c "eth_tx" "transmit"; I.start c "eth_rx" "receive_frames") [ ca; cb ];
  let ok = List.exists (fun s -> s lsr 16 = 0) in
  let sa = ref [] and sb = ref [] in
  let ba = ref [] and bb = ref [] in
  run_until ~limit:2_000_000 bn (fun () ->
      sa := !sa @ drain ca "eth_rx" "rx_status";
      sb := !sb @ drain cb "eth_rx" "rx_status";
      ba := !ba @ drain ca "eth_rx" "rx_bytes";
      bb := !bb @ drain cb "eth_rx" "rx_bytes";
      ok !sa && ok !sb);
  Printf.printf "  (A heard %s; B heard %s; attempts A %d B %d; at %d)\n" (show_hexes !sa) (show_hexes !sb)
    (int (I.read ca "eth_tx" "attempts")) (int (I.read cb "eth_tx" "attempts")) bn.now;
  check "a collision first: a Short (1) fragment on both sides" (List.exists (fun s -> s lsr 16 = 1) !sa && List.exists (fun s -> s lsr 16 = 1) !sb);
  Printf.printf "  (bytes heard: A %d, B %d; flags A %b B %b)\n" (List.length !ba) (List.length !bb)
    (fst (I.fifo_flags ca "eth_rx" "rx_bytes")) (fst (I.fifo_flags cb "eth_rx" "rx_bytes"));
  let frag_bytes bytes statuses =
    let n = List.fold_left (fun a s -> if s lsr 16 = 1 then a + (s land 0xFFFF) else a) 0 statuses in
    List.filteri (fun i _ -> i < n) bytes
  in
  (* The jam (4.2.3.2.4: 32 bits, any value) starts a fresh grid after the
     preamble's release: the reader takes the jam's first bit-start fall
     as a middle (the first transition 3/4 bit after its last one) and
     then every bit boundary: 32 ones read as 32 zeros. Only its length is
     checked: each fragment is 4 bytes (status Short @: 4). *)
  check_eq "fragments: 4 bytes each" show_ints
    (List.filter_map (fun s -> if s lsr 16 = 1 then Some 4 else None) (!sa @ !sb))
    (List.filter_map (fun s -> if s lsr 16 = 1 then Some (s land 0xFFFF) else None) (!sa @ !sb));
  check_eq "fragment bytes delivered as counted" show_ints [ 12; 12 ] [ List.length (frag_bytes !ba !sa); List.length (frag_bytes !bb !sb) ];
  let last_frame bytes statuses =
    (* the bytes of the last status *)
    let lens = List.map (fun s -> s land 0xFFFF) statuses in
    let before = List.fold_left ( + ) 0 (List.filteri (fun i _ -> i < List.length lens - 1) lens) in
    List.filteri (fun i _ -> i >= before) bytes
  in
  check_eq "A received B's frame" show_hexes (fb @ fcs_bytes fb) (last_frame !ba !sa);
  check_eq "B received A's frame" show_hexes (fa @ fcs_bytes fa) (last_frame !bb !sb);
  check_eq "last statuses Ok" show_hexes [ 68; 64 ] [ List.nth !sa (List.length !sa - 1); List.nth !sb (List.length !sb - 1) ]

let tests =
  [ ("uart_duplex", uart_duplex); ("uart_after_framing", uart_after_framing); ("uart_proxy", uart_proxy); ("spi_pair", spi_pair); ("i2c_pair", i2c_pair);
    ("probe_and_can", probe_and_can); ("ethernet", ethernet); ("ethernet_collision", ethernet_collision) ]
