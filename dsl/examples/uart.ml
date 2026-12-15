(* UART 8E1: start bit, 8 data bits LSB first, even parity, stop bit.
   Baud rate = 60 MHz / baud_divisor. Transmitter and receiver are separate
   processes, so they run at the same time. *)
open Protodsl.Proto

type rx_error = Parity_error | Framing_error

let%pin tx = output
let%pin rx = input
let%param baud_divisor = bits 16
let%from_host tx_data = bits 8
let%to_host rx_data = bits 9 (* 0 and the byte, or 1 and an error code *)
let%var tx_byte = bits 8 and rx_byte = bits 8 and tx_ok = bits 1 and rx_ok = bits 1

let uart = line ~tx ~rx ~bit_order:Lsb_first (Timing.period (cycles_of baud_divisor))

let uart_frame ~ok data =
  [ expect gnd ~else_:[ fail Framing_error ] (* start *);
    parity Even ~ok [ field data ];
    expect vdd ~else_:[ fail Framing_error ] (* stop *) ]

type state = Next

let%transaction send_bytes =
  [ machine Next (function
      | Next -> [ pop tx_data ~into:tx_byte; send uart (uart_frame ~ok:tx_ok tx_byte); goto Next ]) ]

let%transaction receive_bytes =
  [ machine Next (function
      | Next ->
          [ wait (falls rx);
            catch
              [ receive uart (uart_frame ~ok:rx_ok rx_byte);
                branch (~:rx_ok) [ fail Parity_error ];
                push rx_data (gnd @: rx_byte) ]
              ~on_error:(function
                | Parity_error -> [ push rx_data (vdd @: of_int ~width:8 1) ]
                | Framing_error -> [ push rx_data (vdd @: of_int ~width:8 2) ]);
            goto Next ]) ]

let%process transmitter = [ send_bytes ]
let%process receiver = [ receive_bytes ]
