(* The core version of each old DSL process (by the old process's name),
   with the compiler hints the core does not carry: a Clock_in clock pin's
   shortest period (the schedule check's top speed). *)
type entry = { make : unit -> Jscore.Core.process; min_period : (string * int) list }

let all =
  [ ("transmitter", { make = Uart.transmitter; min_period = [] });
    ("receiver", { make = Uart.receiver; min_period = [] });
    ("spi_target", { make = Spi.target; min_period = [ ("sck", 10) ] });
    ("i2c_node", { make = I2c.node; min_period = [ ("scl", 150) ] });
    ("usb_device", { make = Usb_ls.device; min_period = [] }) ]

let find name = List.assoc_opt name all
