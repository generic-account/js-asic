(* The 10BASE-T receiver alone (eth10.ml's eth_rx, rd = ui0), for the
   receiver tolerance sweep (sweep.py) on the RTL: the ethernet board's
   image does not build (its transmitter's 1514-byte ring), the
   receiver's does. *)
open Protodsl

let () = Serve.reg "eth_rx_only" (Proto.Declare.program "eth_rx_only" (Proto.chip [ Proto.place Eth10.eth_rx Proto.[ Eth10.rd => ui 0 ] ]))
