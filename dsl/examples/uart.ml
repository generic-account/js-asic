(* UART 8E1: start bit, 8 data bits LSB first, even parity, stop bit.
   Baud rate = 60 MHz / baud_divisor. Transmitter and receiver are separate
   processes, so they run at the same time. *)
open Protodsl.Proto

let%pin tx = output
let%pin rx = input
let%param baud_divisor = bits 16
let%from_host tx_data = bits 8
let%to_host rx_data = bits 9 (* 0 and the byte, or 1 and an error code *)
let%var tx_byte = bits 8 and rx_byte = bits 8 and rx_ok = bits 1

let uart = line ~tx ~rx ~bit_order:Lsb_first (Timing.period (cycles_of baud_divisor))

(* One character; the receiver keeps parity (1) and framing (2) errors apart. *)
let character ?ok ?else_ byte = chars ~parity:`Even ~stop:1 ?ok ?else_ [ field byte ]

let%transaction send_bytes = [ forever [ pop tx_data ~into:tx_byte; send uart [ character tx_byte ] ] ]

let error n = push rx_data (vdd @: of_int ~width:8 n)

type state = Next

let%transaction receive_bytes =
  [ machine Next (function
      | Next ->
          [ receive uart [ character rx_byte ~ok:rx_ok ~else_:[ error 2; goto Next ] ];
            branch rx_ok [ push rx_data (gnd @: rx_byte) ] ~else_:[ error 1 ];
            goto Next ]) ]

let%process transmitter = [ send_bytes ]
let%process receiver = [ receive_bytes ]
