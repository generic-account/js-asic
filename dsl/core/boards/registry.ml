(* The core version of each old DSL process (by the old process's name),
   with the compiler hints the core does not carry: a Clock_in clock pin's
   shortest period (the schedule check's top speed). *)
type entry = { make : unit -> Jscore.Core.process; min_period : (string * int) list }

let all =
  [ ("transmitter", { make = Uart.transmitter; min_period = [] });
    ("receiver", { make = Uart.receiver; min_period = [] });
    ("spi_target", { make = Spi.target; min_period = [ ("sck", 10) ] });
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
    ("hdlc_transmitter", { make = Hdlc.transmitter; min_period = [ ("txc", 30) ] });
    ("hdlc_receiver", { make = Hdlc.receiver; min_period = [ ("rxc", 30) ] });
    ("ir_tx", { make = Ir.ir_tx; min_period = [] });
    ("ir_rx", { make = Ir.ir_rx; min_period = [] }) ]

let find name = List.assoc_opt name all
