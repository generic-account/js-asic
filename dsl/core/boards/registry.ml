(* The core version of each old DSL process (by the old process's name),
   with the compiler hints the core does not carry: a Clock_in clock pin's
   shortest period (the peer's promise, which no program can check). A
   run-time Rate's shortest bit is no hint (W5d): the program requires
   its range (Lib.require) and the schedule check learns it. Several old processes share a name
   (the benches' small ones: timer, receiver, ...; uart's and dmx512's
   transmitter): an entry is the core version of the one whose host
   names it has (Core_barrel.matches), and [lookup] takes the first that
   matches; [assume]: the board's stated parameter bounds the validator
   assumes (name, least, greatest: the host writes nothing outside them). *)
type entry = { make : unit -> Jscore.Core.process; min_period : (string * int) list; assume : (string * int * int) list }

let all =
  [ (* the divisor: the port's 12-bit counts hold half and the rest up to 4096 *)
    ("transmitter", { make = Uart.transmitter; min_period = []; assume = [ ("baud_divisor", 0, 8192) ] });
    ("receiver", { make = Uart.receiver; min_period = []; assume = [ ("baud_divisor", 0, 8192) ] });
    ("spi_target", { make = Spi.target; min_period = [ ("sck", 10) ]; assume = [] });
    ("spi_controller", { make = Spi.controller; min_period = []; assume = [] });
    ("ctl20", { make = Spi.ctl20; min_period = []; assume = [] });
    ("jtag_host", { make = Jtag.host; min_period = []; assume = [] });
    ("mdio_controller", { make = Mdio.controller; min_period = []; assume = [] });
    ("swd_host", { make = Swd.host; min_period = []; assume = [] });
    ("mode1_target", { make = Spi.mode1_target; min_period = [ ("sck", 12) ]; assume = [] });
    ("mode1_controller", { make = Spi.mode1_controller; min_period = []; assume = [] });
    ("clocked_reader", { make = Spi.clocked_reader; min_period = []; assume = [] });
    ("clocked_holder", { make = Spi.clocked_holder; min_period = []; assume = [] });
    ("target_reader", { make = Spi.target_reader; min_period = [ ("tsck", 80) ]; assume = [] });
    ("i2c_node", { make = I2c.node; min_period = [ ("scl", 150) ]; assume = [] });
    ("usb_device", { make = Usb_ls.device; min_period = []; assume = [] });
    ("m_sender", { make = Coded.m_sender; min_period = []; assume = [] });
    ("m_receiver", { make = Coded.m_receiver; min_period = []; assume = [] });
    ("manch_skipper", { make = Coded.m_skipper; min_period = []; assume = [] });
    ("nrzi_sender", { make = Coded.nrzi_sender; min_period = []; assume = [] });
    ("nrzi_receiver", { make = Coded.nrzi_receiver; min_period = []; assume = [] });
    ("stuff_sender", { make = Coded.stuff_sender; min_period = []; assume = [] });
    ("stuff_receiver", { make = Coded.stuff_receiver; min_period = []; assume = [] });
    ("table_sender", { make = Coded.table_sender; min_period = []; assume = [] });
    ("strip", { make = Pulses.strip; min_period = []; assume = [] });
    ("esc_driver", { make = Pulses.esc_driver; min_period = []; assume = [] });
    ("can_node", { make = Can.can_node; min_period = []; assume = [] });
    ("can_fd_node", { make = Can_fd.can_fd_node; min_period = []; assume = [] });
    ("hdlc_transmitter", { make = Hdlc.transmitter; min_period = [ ("txc", 30) ]; assume = [] });
    ("hdlc_receiver", { make = Hdlc.receiver; min_period = [ ("rxc", 30) ]; assume = [] });
    ("ir_tx", { make = Ir.ir_tx; min_period = []; assume = [] });
    ("ir_rx", { make = Ir.ir_rx; min_period = []; assume = [] });
    (* the open-drain family (W7c) *)
    ("odf_sender", { make = Odf.odf_sender; min_period = []; assume = [] });
    ("odf_receiver", { make = Odf.odf_receiver; min_period = [ ("cc", 200) ]; assume = [] });
    ("ps2_host", { make = Ps2_host.host; min_period = [ ("kclk", 40) ]; assume = [] });
    ("ps2_host_pre", { make = Ps2_host.host_pre; min_period = [ ("kclk", 40) ]; assume = [] });
    ("smb_target", { make = Smbus.smb_target; min_period = [ ("scl", 40) ]; assume = [] });
    ("keyboard_device", { make = Ps2.keyboard_device; min_period = [ ("clk", 4800) ]; assume = [] });
    ("cec_device", { make = Cec.cec_device; min_period = []; assume = [] });
    ("controller", { make = Dali.controller; min_period = []; assume = [] });
    ("monitor", { make = Dali.monitor; min_period = []; assume = [] });
    ("onewire_master", { make = Onewire.master; min_period = []; assume = [] });
    ("onewire_device", { make = Onewire.device; min_period = []; assume = [] });
    ("flash_reader", { make = Qspi.flash_reader; min_period = []; assume = [ ("dummy", 1, 16) (* the dummy clocks are one word: Word n is 1..16 *) ] });
    ("sd_host", { make = Sd.sd_host; min_period = []; assume = [] });
    ("encoder_master", { make = Biss.encoder_master; min_period = []; assume = [] });
    ("audio_rx", { make = I2s.rx; min_period = [ ("sck", 20) ]; assume = [] });
    ("audio_tx", { make = I2s.tx; min_period = [ ("sck", 20) ]; assume = [] });
    ("audio_clocks", { make = I2s.clocks; min_period = []; assume = [] });
    (* W7a: async serial *)
    ("transmitter", { make = Dmx512.transmitter; min_period = []; assume = [] });
    ("receiver", { make = Dmx512.receiver; min_period = []; assume = [] });
    ("master", { make = Modbus.master; min_period = []; assume = [] });
    ("lin_node", { make = Lin.node; min_period = []; assume = [] });
    (* W7f: 10BASE-T *)
    ("eth_tx", { make = Eth10.transmitter; min_period = []; assume = [] });
    ("eth_rx", { make = Eth10.receiver; min_period = []; assume = [] }) ]
  @ List.map (fun (n, make, min_period) -> (n, { make; min_period; assume = [] })) (Misc.all @ Misc_paths.all @ Misc_lower.all @ Misc_fuzz.all)

(* an old instance's core version: the first entry of its process's name
   whose host names match (the one definition e2e, the core bench and
   corec use) *)
let lookup (ii : Protodsl.Ir.instance) =
  List.find_map
    (fun (n, r) -> if n <> ii.process.p_name then None else let p = r.make () in if Jscore_compile.Core_barrel.matches ii p then Some (p, r) else None)
    all

(* the host driver's frame FIFO pairs (Host_bytes.pair) of a core
   version, by the old process's name: the old bytes-then-length pushes
   become the core's packed words (e2e and the core bench drive them) *)
let packed = [ ("eth_tx", [ { Jscore.Host_bytes.bytes = "tx_bytes"; length = "tx_length" } ]) ]

let pairs (ii : Protodsl.Ir.instance) = match lookup ii with Some _ -> Option.value ~default:[] (List.assoc_opt ii.process.p_name packed) | None -> []
