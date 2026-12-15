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

let%transaction send_bytes =
  [ forever [ pop tx_data ~into:tx_byte; send uart [ chars ~parity:`Even ~stop:1 [ field tx_byte ] ] ] ]

(* GAP: chars has one error path. Keep parity (1) distinct from framing (2). *)
type state = Next

let framing_error = [ push rx_data (vdd @: of_int ~width:8 2); goto Next ]

let%transaction receive_bytes =
  [ machine Next (function
      | Next ->
          [ wait (falls rx);
            receive uart
              [ expect gnd ~else_:framing_error;
                crc ~width:1 ~poly:1 ~ok:rx_ok [ field rx_byte ];
                expect vdd ~else_:framing_error ];
            branch rx_ok [ push rx_data (gnd @: rx_byte) ]
              ~else_:[ push rx_data (vdd @: of_int ~width:8 1) ];
            goto Next ]) ]

let%process transmitter = [ send_bytes ]
let%process receiver = [ receive_bytes ]
