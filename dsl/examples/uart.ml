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

type state = Next

let report code = seq [ push rx_data (vdd @: of_int ~width:8 code); goto Next ]

(* For both sides: only the receiver reads, so only it runs [report]. *)
let uart_frame data =
  [ expect gnd ~else_:[ report 2 ] (* start *);
    crc ~width:1 ~poly:1 ~ok:rx_ok [ field data ] (* even parity *);
    expect vdd ~else_:[ report 2 ] (* stop *) ]

let%transaction send_bytes =
  [ machine Next (function
      | Next -> [ pop tx_data ~into:tx_byte; send uart (uart_frame tx_byte); goto Next ]) ]

(* A receive ends in the middle of the stop bit, in time for the next start bit. *)
let%transaction receive_bytes =
  [ machine Next (function
      | Next ->
          [ wait (falls rx);
            receive uart (uart_frame rx_byte);
            branch (~:rx_ok) [ report 1 ];
            push rx_data (gnd @: rx_byte);
            goto Next ]) ]

let%process transmitter = [ send_bytes ]
let%process receiver = [ receive_bytes ]
