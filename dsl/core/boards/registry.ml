(* The core version of each old DSL process (by the old process's name),
   with the compiler hints the core does not carry: a Clock_in clock pin's
   shortest period (the peer's promise, which no program can check). A
   run-time Rate's shortest bit is no hint (W5d): the program requires
   its range (Lib.require) and the schedule check learns it. Several old processes share a name
   (the benches' small ones: timer, receiver, ...; uart's and dmx512's
   transmitter): an entry is the core version of the one whose host
   names it has (Core_barrel.matches), and [lookup] takes the first that
   matches. A param's range is the program's (Lib.require), which the
   schedule check and cc read from its branches: no stated bounds. *)
type entry = { make : unit -> Jscore.Core.process; min_period : (string * int) list }

let all =
  [ (* the divisor: the port's 12-bit counts hold half and the rest up to 4096 *)
    ("transmitter", { make = Uart.transmitter; min_period = [] });
    ("receiver", { make = Uart.receiver; min_period = [] });
    ("spi_target", { make = Spi.target; min_period = [ ("sck", 10) ] });
    ("spi_controller", { make = Spi.controller; min_period = [] });
    ("ctl20", { make = Spi.ctl20; min_period = [] });
    ("jtag_host", { make = Jtag.host; min_period = [] });
    ("mdio_controller", { make = Mdio.controller; min_period = [] });
    ("swd_host", { make = Swd.host; min_period = [] });
    ("mode1_target", { make = Spi.mode1_target; min_period = [ ("sck", 12) ] });
    ("mode1_controller", { make = Spi.mode1_controller; min_period = [] });
    ("clocked_reader", { make = Spi.clocked_reader; min_period = [] });
    ("clocked_holder", { make = Spi.clocked_holder; min_period = [] });
    ("target_reader", { make = Spi.target_reader; min_period = [ ("tsck", 80) ] });
    ("i2c_node", { make = I2c.node; min_period = [ ("scl", 150) ] });
    ("usb_device", { make = Usb_ls.device; min_period = [] });
    ("m_sender", { make = Coded.m_sender; min_period = [] });
    ("m_receiver", { make = Coded.m_receiver; min_period = [] });
    ("manch_skipper", { make = Coded.m_skipper; min_period = [] });
    ("nrzi_sender", { make = Coded.nrzi_sender; min_period = [] });
    ("nrzi_receiver", { make = Coded.nrzi_receiver; min_period = [] });
    ("stuff_sender", { make = Coded.stuff_sender; min_period = [] });
    ("stuff_receiver", { make = Coded.stuff_receiver; min_period = [] });
    ("table_sender", { make = Coded.table_sender; min_period = [] });
    ("strip", { make = Pulses.strip; min_period = [] });
    ("esc_driver", { make = Pulses.esc_driver; min_period = [] });
    ("can_node", { make = Can.can_node; min_period = [] });
    ("can_fd_node", { make = Can_fd.can_fd_node; min_period = [] });
    (* r5 W3d: BRS = 1 (tport 7's second pair), 500 kbit/s nominal, 2 Mbit/s
       data, sample points 75 % / 73 %: core only (the old DSL has no rate
       switch; its bench renames can_fd_node's old process) *)
    ("can_fd_brs_node", { make = (fun () -> Can_fd.can_fd_node ~brs:(90, 30, 22, 8) ~name:"can_fd_brs_node" ()); min_period = [] });
    (* TDC (shadow words on can_rx's port): 4 Mbit/s data (15 cycles, 73 %) *)
    ("can_fd_tdc_node", { make = (fun () -> Can_fd.can_fd_node ~brs:(90, 30, 11, 4) ~tdc:true ~name:"can_fd_tdc_node" ()); min_period = [] });
    ("hdlc_transmitter", { make = Hdlc.transmitter; min_period = [ ("txc", 30) ] });
    ("hdlc_receiver", { make = Hdlc.receiver; min_period = [ ("rxc", 30) ] });
    ("ir_tx", { make = Ir.ir_tx; min_period = [] });
    ("ir_rx", { make = Ir.ir_rx; min_period = [] });
    (* the open-drain family (W7c) *)
    ("odf_sender", { make = Odf.odf_sender; min_period = [] });
    ("odf_receiver", { make = Odf.odf_receiver; min_period = [ ("cc", 200) ] });
    ("ps2_host", { make = Ps2_host.host; min_period = [ ("kclk", 40) ] });
    ("ps2_host_pre", { make = Ps2_host.host_pre; min_period = [ ("kclk", 40) ] });
    ("smb_target", { make = Smbus.smb_target; min_period = [ ("scl", 40) ] });
    ("keyboard_device", { make = Ps2.keyboard_device; min_period = [ ("clk", 4800) ] });
    ("cec_device", { make = Cec.cec_device; min_period = [] });
    ("controller", { make = Dali.controller; min_period = [] });
    ("monitor", { make = Dali.monitor; min_period = [] });
    ("onewire_master", { make = Onewire.master; min_period = [] });
    ("onewire_device", { make = Onewire.device; min_period = [] });
    ("flash_reader", { make = Qspi.flash_reader; min_period = [] });
    ("sd_host", { make = Sd.sd_host; min_period = [] });
    ("encoder_master", { make = Biss.encoder_master; min_period = [] });
    ("audio_rx", { make = I2s.rx; min_period = [ ("sck", 20) ] });
    ("audio_tx", { make = I2s.tx; min_period = [ ("sck", 20) ] });
    ("audio_clocks", { make = I2s.clocks; min_period = [] });
    (* C1 (r5 W3d): the glitcher with uart_proxy's copy (tport 7 ifol) *)
    ("glitcher", { make = Glitch.glitcher; min_period = [] });
    (* W7a: async serial *)
    ("transmitter", { make = Dmx512.transmitter; min_period = [] });
    ("receiver", { make = Dmx512.receiver; min_period = [] });
    ("master", { make = Modbus.master; min_period = [] });
    ("lin_node", { make = Lin.node; min_period = [] });
    (* W7f: 10BASE-T *)
    ("eth_tx", { make = Eth10.transmitter; min_period = [] });
    ("eth_rx", { make = Eth10.receiver; min_period = [] }) ]
  @ List.map (fun (n, make, min_period) -> (n, { make; min_period })) (Misc.all @ Misc_paths.all @ Misc_lower.all @ Misc_fuzz.all @ Heldout_boards.all)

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

(* processes with no old version (their bench renames an old process for
   its placement and host names): the core is their only reference, the
   old interpreter beside it (Dual) is not compared *)
let core_only = [ "can_fd_brs_node"; "can_fd_tdc_node" ]
