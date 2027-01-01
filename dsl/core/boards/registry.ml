(* Every core program, by its registry name <protocol>.<process name>
   (the module that defines it, the process's own pr_name), and the boards
   (Jscore.Board) e2e, corec and certify run: a program registered here is
   enrolled in all three with no further edit (W10a).

   An entry carries only what no program can say: a Clock_in clock pin's
   shortest period (the peer's promise, [min_period]) and the host driver's
   frame FIFO pairs ([packed], Host_bytes.pair). A param's range is the
   program's (Lib.require), which the schedule check and cc read from its
   branches.

   Boards: each program alone ([solo]), placed by Board.place from its own
   pins; and the boards of more than one program ([multi]), each its
   programs and the wiring between them (Board.ties).

   The boards' headers name the old DSL's sources and benches they were
   ported from (dsl/examples, dsl/fanout, dsl/interp/test, test_ext):
   removed at W10c (2a9cbf0), read them at 2a9cbf0^. *)
type entry = { key : string; make : unit -> Jscore.Core.process; min_period : (string * int) list; packed : Jscore.Host_bytes.pair list }

let progs proto l =
  List.map (fun (make, min_period) -> { key = proto ^ "." ^ (make ()).Jscore.Core.pr_name; make; min_period; packed = [] }) l

let plain proto l = progs proto (List.map (fun m -> (m, [])) l)

let core =
  List.concat
    [ plain "uart" [ Uart.transmitter; Uart.receiver ];
      progs "spi"
        [ (Spi.target, [ ("sck", 10) ]); (Spi.controller, []); (Spi.ctl20, []); (Spi.mode1_target, [ ("sck", 12) ]); (Spi.mode1_controller, []);
          (Spi.clocked_reader, []); (Spi.clocked_holder, []); (Spi.target_reader, [ ("tsck", 80) ]) ];
      plain "jtag" [ Jtag.host ];
      plain "mdio" [ Mdio.controller ];
      plain "swd" [ Swd.host ];
      progs "i2c" [ (I2c.node, [ ("scl", 150) ]) ];
      plain "usb_ls" [ Usb_ls.device ];
      plain "coded" [ Coded.m_sender; Coded.m_receiver; Coded.m_skipper; Coded.nrzi_sender; Coded.nrzi_receiver; Coded.stuff_sender; Coded.stuff_receiver; Coded.table_sender ];
      plain "pulses" [ Pulses.strip; Pulses.esc_driver; Pulses.esc_driver_bidir ];
      plain "can" [ Can.can_node ];
      (* r5 W3d: BRS = 1 (tport 7's second pair), 500 kbit/s nominal, 2 Mbit/s
         data, sample points 75 % / 73 %; and TDC (shadow words on can_rx's
         port) at 4 Mbit/s data (15 cycles, 73 %) *)
      plain "can_fd"
        [ Can_fd.can_fd_node;
          (fun () -> Can_fd.can_fd_node ~brs:(90, 30, 22, 8) ~name:"can_fd_brs_node" ());
          (fun () -> Can_fd.can_fd_node ~brs:(90, 30, 11, 4) ~tdc:true ~name:"can_fd_tdc_node" ()) ];
      progs "hdlc" [ (Hdlc.transmitter, [ ("txc", 30) ]); (Hdlc.receiver, [ ("rxc", 30) ]) ];
      plain "ir" [ Ir.ir_tx; Ir.ir_rx ];
      (* the open-drain family (W7c) *)
      progs "odf" [ (Odf.odf_sender, []); (Odf.odf_receiver, [ ("cc", 200) ]) ];
      progs "ps2_host" [ (Ps2_host.host, [ ("kclk", 40) ]); (Ps2_host.host_pre, [ ("kclk", 40) ]) ];
      progs "smbus" [ (Smbus.smb_target, [ ("scl", 40) ]) ];
      progs "ps2" [ (Ps2.keyboard_device, [ ("clk", 4800) ]) ];
      plain "cec" [ Cec.cec_device ];
      plain "dali" [ Dali.controller; Dali.monitor ];
      plain "onewire" [ Onewire.master; Onewire.device ];
      plain "qspi" [ Qspi.flash_reader ];
      plain "sd" [ Sd.sd_host ];
      plain "biss" [ Biss.encoder_master ];
      progs "i2s" [ (I2s.rx, [ ("sck", 20) ]); (I2s.tx, [ ("sck", 20) ]); (I2s.clocks, []) ];
      (* W7a: async serial *)
      plain "dmx512" [ Dmx512.transmitter; Dmx512.receiver ];
      plain "modbus" [ Modbus.master ];
      plain "lin" [ Lin.node ];
      (* W7f: 10BASE-T; the host driver packs the frame's bytes *)
      [ { (List.hd (plain "eth10" [ Eth10.transmitter ])) with packed = [ { Jscore.Host_bytes.bytes = "tx_bytes"; length = "tx_length" } ] } ];
      plain "eth10" [ Eth10.receiver ];
      (* C1 (r5 W3d): the glitcher with uart_proxy's copy (tport 7 ifol) *)
      plain "glitch" [ Glitch.glitcher ];
      (* the benches' own programs (test-local: timing switches, paths, fuzz cases) *)
      List.concat_map
        (fun (proto, l) -> progs proto (List.map (fun (_, make, mp) -> (make, mp)) l))
        [ ("misc", Misc.all); ("misc_paths", Misc_paths.all); ("misc_lower", Misc_lower.all); ("misc_fuzz", Misc_fuzz.all) ] ]

(* the held-out protocols (heldout/, W9): registered (found by name:
   [find], cc, corec BOARD) but listed in the default corec run and e2e
   grid only with HELDOUT=1 (W10a decision 4, B: CI stays short) *)
let heldout = List.concat_map (fun (proto, l) -> progs proto (List.map (fun (_, make, mp) -> (make, mp)) l)) Heldout_boards.protocols

let all = core @ heldout
let with_heldout = Sys.getenv_opt "HELDOUT" = Some "1"

(* the programs a default run lists: [core], and [heldout] with HELDOUT=1 *)
let listed = if with_heldout then all else core

let () =
  let seen = Hashtbl.create 64 in
  List.iter (fun e -> if Hashtbl.mem seen e.key then failwith ("Registry: two programs named " ^ e.key) else Hashtbl.replace seen e.key ()) all

let find key = List.find_opt (fun e -> e.key = key) all
let get key = match find key with Some e -> e | None -> invalid_arg ("Registry: no program " ^ key)

(* ---- boards ---- *)

(* a board of registered programs (by registry name), [ties] as Board.make *)
let board ?ties name keys = Jscore.Board.make ?ties name (List.map (fun k -> (k, (get k).make ())) keys)

(* each program alone: the board named as the program *)
let solo e = board e.key [ e.key ]

(* the boards of more than one program: a pair on one chip, its wiring *)
let multi =
  [ board "uart" [ "uart.transmitter"; "uart.receiver" ];
    (* two SPI targets on one bus: SCK and MOSI tied, each its own CS, MISO tied *)
    board "spi_pair" [ "spi.spi_target"; "spi.spi_target" ]
      ~ties:[ [ ("spi_target", "sck"); ("spi_target#2", "sck") ]; [ ("spi_target", "mosi"); ("spi_target#2", "mosi") ]; [ ("spi_target", "miso"); ("spi_target#2", "miso") ] ];
    (* two I2C nodes on one bus: the wired AND outside the chip *)
    board "i2c_pair" [ "i2c.i2c_node"; "i2c.i2c_node" ] ~ties:[ [ ("i2c_node", "sda"); ("i2c_node#2", "sda") ]; [ ("i2c_node", "scl"); ("i2c_node#2", "scl") ] ];
    board "probe_and_can" [ "swd.swd_host"; "can.can_node" ];
    (* 10BASE-T: transmit and receive on their own engines, one line *)
    board "ethernet" [ "eth10.eth_tx"; "eth10.eth_rx" ] ~ties:[ [ ("eth_tx", "rd"); ("eth_rx", "rd") ] ] ]

(* the boards a run lists ([listed]); [boards_all] every one (a board named on corec's command line) *)
let boards = List.map solo listed @ multi
let boards_all = List.map solo all @ multi

let packed key = match find key with Some e -> e.packed | None -> []
let min_period key = match find key with Some e -> e.min_period | None -> []
