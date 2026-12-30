(* The core version of each old DSL process (by the old process's name),
   with the compiler hints the core does not carry: a Clock_in clock pin's
   shortest period (the schedule check's top speed). *)
type entry = { make : unit -> Jscore.Core.process; min_period : (string * int) list }

let all =
  [ ("transmitter", { make = Uart.transmitter; min_period = [] });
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
    ("nrzi_sender", { make = Coded.nrzi_sender; min_period = [] });
    ("nrzi_receiver", { make = Coded.nrzi_receiver; min_period = [] });
    ("flash_reader", { make = Qspi.flash_reader; min_period = [] });
    ("sd_host", { make = Sd.sd_host; min_period = [] });
    ("encoder_master", { make = Biss.encoder_master; min_period = [] });
    ("audio_rx", { make = I2s.rx; min_period = [ ("sck", 20) ] });
    ("audio_tx", { make = I2s.tx; min_period = [ ("sck", 20) ] });
    ("audio_clocks", { make = I2s.clocks; min_period = [] }) ]

let find name = List.assoc_opt name all
