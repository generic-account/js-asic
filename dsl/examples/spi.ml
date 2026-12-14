(* SPI target, mode 0 (sample on SCK rising, change on falling), MSB first.
   A register device: a command byte (bit 7 = read, bits 6..0 = register),
   then one data byte, read from or written by the controller. MISO is
   released while CS is high, so several targets can share it. *)
open Protodsl.Proto

type error = |

let%pin sck = input and mosi = input and cs_n = input
let%pin miso = inout
let%var cmd = bits 8 and data = bits 8
let%from_host read_data = bits 8
let%to_host writes = bits 16 (* command, data *)

let spi = Line.create ~tx:miso ~rx:mosi ~start:Immediately ~sample:Clock_rise (Timing.clocked_by sck)

let%transaction serve =
  [ forever
      [ drive miso released;
        wait (falls cs_n);
        receive spi [ field cmd ];
        branch (msb cmd)
          [ pop read_data ~into:data; send spi [ field data ] ]
          ~else_:[ receive spi [ field data ]; push writes (cmd @: data) ];
        wait (is cs_n high) ] ]

let%process spi_target = [ serve ]
