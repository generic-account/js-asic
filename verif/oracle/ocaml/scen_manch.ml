(* The 10BASE-T receiver alone (eth10.ml's eth_rx, rd = ui0), for the
   receiver tolerance sweep (sweep.py) on the RTL: the ethernet board's
   image does not build (its transmitter's 1514-byte ring), the
   receiver's does. *)

let () = Serve.reg "eth_rx_only" (lazy (Harness.solo "eth10.eth_rx"))
