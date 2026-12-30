(* The core version of each old DSL process (by the old process's name),
   with the compiler hints the core does not carry: a Clock_in clock pin's
   shortest period (the schedule check's top speed); and the board's
   stated parameter bounds the validator assumes ([assume]: name, least,
   greatest: the host writes nothing outside them). *)
type entry = { make : unit -> Jscore.Core.process; min_period : (string * int) list; assume : (string * int * int) list }

let all =
  [ (* the divisor: the port's 12-bit counts hold half and the rest up to 4096 *)
    ("transmitter", { make = Uart.transmitter; min_period = []; assume = [ ("baud_divisor", 0, 8192) ] });
    ("receiver", { make = Uart.receiver; min_period = []; assume = [ ("baud_divisor", 0, 8192) ] });
    ("spi_target", { make = Spi.target; min_period = [ ("sck", 10) ]; assume = [] });
    ("i2c_node", { make = I2c.node; min_period = [ ("scl", 150) ]; assume = [] });
    ("usb_device", { make = Usb_ls.device; min_period = []; assume = [] });
    ("m_sender", { make = Coded.m_sender; min_period = []; assume = [] });
    ("m_receiver", { make = Coded.m_receiver; min_period = []; assume = [] });
    ("nrzi_sender", { make = Coded.nrzi_sender; min_period = []; assume = [] });
    ("nrzi_receiver", { make = Coded.nrzi_receiver; min_period = []; assume = [] }) ]

let find name = List.assoc_opt name all
