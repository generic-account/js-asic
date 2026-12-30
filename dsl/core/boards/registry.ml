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
    ("nrzi_sender", { make = Coded.nrzi_sender; min_period = [] });
    ("nrzi_receiver", { make = Coded.nrzi_receiver; min_period = [] });
    (* the open-drain family (W7c) *)
    ("odf_sender", { make = Odf.odf_sender; min_period = [] });
    ("odf_receiver", { make = Odf.odf_receiver; min_period = [ ("cc", 20) ] });
    ("ps2_host", { make = Ps2_host.host; min_period = [ ("kclk", 40) ] });
    ("ps2_host_pre", { make = Ps2_host.host_pre; min_period = [ ("kclk", 40) ] });
    ("smb_target", { make = Smbus.smb_target; min_period = [ ("scl", 40) ] });
    ("onewire_master", { make = Onewire.master; min_period = [] });
    ("onewire_device", { make = Onewire.device; min_period = [] }) ]

let find name = List.assoc_opt name all
