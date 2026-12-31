(* Usage: tt_script.exe FILE -- the script of the TT cocotb test
   (test/test.py, RTL and gate level) for the package of this process
   (CHIP_PKG; make gen: the default, make tt PKG=X: X). A demo board (a
   UART transmitter and receiver, an SPI target: the registry's core
   programs) is compiled by the core compiler (corec's path:
   Core_barrel.compile_board, Barrel_image.build) and brought up over
   the host SPI in Bhost's order (Bhost.bringup: the chip ID, the load,
   the boot, the params and starts, the first starts, go); then the test
   drives the pins as the devices on the other end would and reads the
   host FIFOs. Every frame is Bhost's (load_ops, push_ops, count_ops,
   pop_ops, ...); test.py only clocks them out (Host_spi_model.wave's
   framing, [host_gap] after each byte) and runs the pin benches.

   Lines (numbers hex unless noted; pins ui0..4, uo0..6, uio0..7):
     pkg NAME              the package (CI regenerates with it)
     gap N                 sclk-low chip cycles after each byte (decimal)
     level PIN V           a bench input pin's level from now on
     id ADDR B..           a read frame that must return the chip ID B..
     w ADDR B..            a write frame
     r ADDR B..            a read frame that must return B.. (-- any)
     poll ADDR N MASK      read N bytes until byte 0 & MASK <> 0 (<= 100 reads)
     run N                 N chip cycles (decimal)
     uo MASK V / oe MASK V uo_out / uio_oe & MASK must be V
     uart_tx PIN DIV B..   bench: expect 8E1 characters B.. on output PIN,
                           DIV cycles a bit (decimal), starting now
     uart_rx PIN DIV B..   bench: send 8E1 characters B.. on input PIN
     spi SCK MOSI CS MISO HALF B.. / E..
                           bench: an SPI mode 0 controller transfer of
                           bytes B.. (sclk HALF cycles a phase, decimal);
                           E.. the bytes MISO must carry (-- any)
     wait N                every bench started has finished within N
                           cycles (decimal)
   '#' starts a comment line. *)
module H = Js_asic.Bhost
module CB = Jscore_compile.Core_barrel
module Reg = Jscore_boards.Registry

(* the demo board's pins: name in the script, the chip pin (Board's index) *)
let pin_ix = function `Ui k -> k | `Uo k -> 8 + k | `Uio k -> 16 + k
let pin_name = function `Ui k -> Printf.sprintf "ui%d" k | `Uo k -> Printf.sprintf "uo%d" k | `Uio k -> Printf.sprintf "uio%d" k

let p_tx = `Uo 0
and p_rx = `Ui 0
and p_sck = `Ui 1
and p_mosi = `Ui 2
and p_cs_n = `Ui 3
and p_miso = `Uio 0

(* Board.place puts the pins in this order: tx the first uo, rx, sck,
   mosi, cs_n the first ui, miso the first uio *)
let tt_demo = Reg.board "tt_demo" [ "uart.transmitter"; "uart.receiver"; "spi.spi_target" ]

let () =
  List.iter
    (fun (i, p, at) -> if Jscore.Board.phys tt_demo (i, p) <> pin_ix at then failwith (Printf.sprintf "tt_script: %s.%s is not on %s" i p (pin_name at)))
    [ ("transmitter", "tx", p_tx); ("receiver", "rx", p_rx); ("spi_target", "sck", p_sck); ("spi_target", "mosi", p_mosi); ("spi_target", "cs_n", p_cs_n);
      ("spi_target", "miso", p_miso) ]

let divisor = 32 (* UART: cycles a bit *)
(* SPI: cycles a phase. The target's line allows a period of 10, but on
   the chip (every package) this board's target, sharing the slots with
   the UART's two threads, misses the first bit of the data byte after the
   command at a period of 22 or less (the interpreter takes it at 12): an
   e2e divergence (docs/flow.md section 4, r4-ttcontent), fixed in
   r4-fuzzfix (the e2e test tt_spi passes at 20). 32 has margin. *)
let half = 16
let tx_bytes = [ 0x4a; 0x53; 0x00; 0xff ]
let rx_bytes = [ 0x54; 0x54; 0xa5 ]
let spi_reg = 0x05
let spi_writes = [ 0xab; 0xcd ]
let spi_reads = [ 0x3c; 0xc3 ]

let () =
  let file = Sys.argv.(1) in
  let l, bank, _ = CB.compile_board ~min_period:Reg.min_period tt_demo in
  List.iter2 (fun (i : Jscore.Board.inst) (_, (c : CB.compiled)) -> match c.inst.error with Some e -> failwith (Printf.sprintf "tt_script: %s: %s" i.name e) | None -> ()) tt_demo.insts l;
  let b = Jscompile.Barrel_image.build ~bank ~board:tt_demo.b_name (List.map (fun (m, (c : CB.compiled)) -> (m, c.inst)) l) ~copies:[] in
  if b.problems <> [] then failwith ("tt_script: the demo board does not fit: " ^ String.concat "; " b.problems);
  let img = b.image in
  let th n = match H.thread img n with Some t -> t | None -> failwith ("tt_script: no thread " ^ n) in
  let fifo t n = List.find (fun (f : H.fifo) -> f.f_name = n) t.H.fifos in
  let reg t n = List.find (fun (r : H.reg) -> r.r_name = n) t.H.regs in
  let txt = th "transmitter" and rxt = th "receiver" and spit = th "spi_target" in
  let entry t = List.hd t.H.entries in
  let started = List.map (fun t -> (t.H.tid, fst (entry t))) [ txt; rxt; spit ] in
  Out_channel.with_open_text file (fun oc ->
      let pr fmt = Printf.fprintf oc fmt in
      let hex l = String.concat " " (List.map (Printf.sprintf "%02x") l) in
      let opt l = String.concat " " (List.map (function Some x -> Printf.sprintf "%02x" x | None -> "--") l) in
      let ops = List.iter (function H.Write (a, bs) -> pr "w %04x %s\n" a (hex bs) | H.Read (a, _) -> invalid_arg (Printf.sprintf "tt_script: a read of %04x needs its bytes" a)) in
      let expect op bytes = match op with [ H.Read (a, n) ] when List.length bytes = n -> pr "r %04x %s\n" a (hex bytes) | _ -> invalid_arg "tt_script: expect" in
      pr "# Generated by e2e/tt/tt_script.ml (make gen; make tt PKG=X): do not edit.\n";
      pr "# The TT test (test/test.py): board %s (core) on package %s\n" tt_demo.b_name (Chip_pkg.Pkg.describe Chip_pkg.Pkg.current);
      pr "pkg %s\n" Chip_pkg.Pkg.current.name;
      pr "gap %d\n" H.host_gap;
      pr "# the devices' idle levels: UART rx high, SPI cs_n high, sck low\n";
      List.iter (fun (p, v) -> pr "level %s %d\n" (pin_name p) v) [ (p_rx, 1); (p_cs_n, 1); (p_sck, 0); (p_mosi, 0); (p_miso, 0) ];
      pr "# after reset: no uio pin driven, every uo protocol pin low\n";
      pr "oe ff 00\n";
      pr "uo 7f 00\n";
      let load = H.load_ops img in
      let step = function
        | H.Check_id -> "the chip ID"
        | H.Ops o when o = load -> "the load"
        | H.Ops (H.Write (a, _) :: _) when a = H.slots_addr -> "a table"
        | H.Ops _ -> "starts"
        | H.Poll_done t -> Printf.sprintf "thread %d's status until done" t
        | H.Idle _ -> "idle"
        | H.Calls -> "the calls before go"
        | H.Go _ -> "go"
      in
      let plan = H.bringup img ~started in
      let n = List.length plan in
      List.iteri
        (fun k st ->
          pr "# bring-up (Bhost.bringup) %d/%d: %s\n" (k + 1) n (step st);
          match st with
          | H.Check_id -> pr "# the chip ID (package, Bhost, Bisa, Tport, Cond versions): refuse another chip\n";
              (match H.id_ops with [ H.Read (a, _) ] -> pr "id %04x %s\n" a (hex img.chip_id) | _ -> assert false)
          | H.Ops o -> ops o
          | H.Poll_done tid -> (match H.status_ops ~tid with [ H.Read (a, n) ] -> pr "poll %04x %d 06\n" a n | _ -> assert false)
          | H.Idle n -> pr "run %d\n" n
          | H.Calls ->
              pr "# params (baud_divisor = %d) and starts\n" divisor;
              List.iter (fun t -> ops (H.write_reg_ops t (reg t "baud_divisor") divisor)) [ txt; rxt ];
              List.iter (fun t -> ops (H.start_ops ~tid:t.H.tid ~pc:(snd (entry t)))) [ txt; rxt; spit ]
          | H.Go o -> ops o)
        plan;
      pr "run %d\n" (H.ready img ~started + 16);
      pr "# every thread running\n";
      List.iter (fun t -> expect (H.status_ops ~tid:t.H.tid) [ 1; 0 ]) [ txt; rxt; spit ];
      pr "# UART tx: the host pushes, the pin carries 8E1\n";
      pr "uart_tx %s %d %s\n" (pin_name p_tx) divisor (hex tx_bytes);
      List.iter (fun v -> ops (H.push_ops (fifo txt "tx_data") v)) tx_bytes;
      pr "wait %d\n" (divisor * 12 * (List.length tx_bytes + 2));
      pr "# UART rx: the pin carries 8E1, the host pops 0 @: byte\n";
      pr "uart_rx %s %d %s\n" (pin_name p_rx) divisor (hex rx_bytes);
      pr "wait %d\n" (divisor * 12 * (List.length rx_bytes + 1));
      pr "run %d\n" (divisor * 2);
      let rxf = fifo rxt "rx_data" in
      expect (H.count_ops rxf) (H.le16 (List.length rx_bytes));
      List.iter (fun v -> expect (H.pop_ops rxf) (H.le16 v)) rx_bytes;
      pr "# SPI write: register %d <- %s; the host pops (command, data)\n" spi_reg (hex spi_writes);
      let frame_cycles n = (n * 16 * half) + (8 * half) in
      pr "spi %s %s %s %s %d %s / %s\n" (pin_name p_sck) (pin_name p_mosi) (pin_name p_cs_n) (pin_name p_miso) half (hex (spi_reg :: spi_writes))
        (opt (List.map (fun _ -> None) (spi_reg :: spi_writes)));
      pr "wait %d\n" (frame_cycles (1 + List.length spi_writes));
      pr "run 64\n";
      let wf = fifo spit "writes" in
      expect (H.count_ops wf) (H.le16 (List.length spi_writes));
      List.iter (fun d -> expect (H.pop_ops wf) (H.le16 ((spi_reg lsl 8) lor d))) spi_writes;
      pr "# SPI read: register %d; the host pushes the bytes MISO carries\n" spi_reg;
      List.iter (fun v -> ops (H.push_ops (fifo spit "read_data") v)) spi_reads;
      pr "spi %s %s %s %s %d %s / %s\n" (pin_name p_sck) (pin_name p_mosi) (pin_name p_cs_n) (pin_name p_miso) half
        (hex ((0x80 lor spi_reg) :: List.map (fun _ -> 0) spi_reads))
        (opt (None :: List.map Option.some spi_reads));
      pr "wait %d\n" (frame_cycles (1 + List.length spi_reads));
      pr "run 64\n";
      pr "# MISO released after the transfer\n";
      pr "oe 01 00\n";
      pr "# every thread still running (none failed)\n";
      List.iter (fun t -> expect (H.status_ops ~tid:t.H.tid) [ 1; 0 ]) [ txt; rxt; spit ])
