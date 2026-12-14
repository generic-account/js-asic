(* UART 8E1: start bit, 8 data bits LSB first, even parity, stop bit.
   Baud rate = 60 MHz / baud_divisor. Transmitter and receiver are separate
   processes, so they run at the same time. *)
open Protodsl.Proto

type error = Parity_error | Framing_error

let%pin tx = output
let%pin rx = input
let%param baud_divisor = bits 16
let%from_host tx_data = bits 8
let%to_host rx_data = bits 9 (* 0 and the byte, or 1 and an error code *)
let%var tx_byte = bits 8 and rx_byte = bits 8 and parity_ok = bits 1

let uart =
  Line.create ~tx ~rx ~start:Falling_edge ~bit_order:Lsb_first
    (Timing.bit_period (cycles_of baud_divisor))

let uart_frame ?ok data = [ field gnd; parity Even ?ok [ field data ]; field vdd ]

let%transaction send_bytes = [ forever [ pop tx_data ~into:tx_byte; send uart (uart_frame tx_byte) ] ]

let%transaction receive_bytes =
  [ forever
      [ catch
          [ receive uart (uart_frame ~ok:parity_ok rx_byte) ~else_:[ fail Framing_error ];
            check parity_ok ~else_:[ fail Parity_error ];
            push rx_data (gnd @: rx_byte) ]
          ~on_error:(function
            | Parity_error -> [ push rx_data (vdd @: of_int ~width:8 1) ]
            | Framing_error -> [ push rx_data (vdd @: of_int ~width:8 2) ]) ] ]

let%process transmitter = [ send_bytes ]
let%process receiver = [ receive_bytes ]
