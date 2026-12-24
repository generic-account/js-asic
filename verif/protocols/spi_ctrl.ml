(* SPI controller, mode 0 (CPOL 0: SCK idles low, sample on the rising
   edge, change on the falling one), MSB first: a full-duplex exchange of
   one byte per transaction with CS held low around it. Written for the
   verification pipeline (docs/verification.md): no example board had an
   SPI controller. SCK = 60 MHz / 20 = 3 MHz. *)
open Protodsl.Proto

let%pin sck = output and mosi = output and miso = input and cs_n = output
let%from_host tx_data = bits 8
let%to_host rx_data = bits 8
let%var out_byte = bits 8 and in_byte = bits 8

let spi = line ~tx:mosi ~rx:miso (Timing.clocked ~sample:Rise ~t_low:(cycles 10) ~t_high:(cycles 10) sck)

let%transaction exchange =
  [ pop tx_data ~into:out_byte;
    drive cs_n low;
    send spi [ field out_byte ~into:in_byte ];
    drive cs_n high;
    push rx_data in_byte ]

let%process spi_controller = [ exchange ]
