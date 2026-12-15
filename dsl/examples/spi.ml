(* SPI target, mode 0 (sample on SCK rising, change on falling), MSB first.
   A register device: a command byte (bit 7 = read, bits 6..0 = register),
   then data bytes, read from or written by the controller, until CS rises.
   MISO is released while CS is high, so several targets can share it.
   A read takes each byte from [read_data] when its first bit is due, on
   the SCK fall right after the previous byte. *)
open Protodsl.Proto

let%pin sck = input and mosi = input and cs_n = input
let%pin miso = inout
let%var cmd = bits 8 and data = bits 8
let%from_host read_data = bits 8
let%to_host writes = bits 16 (* command, data *)

let spi = line ~tx:miso ~rx:mosi (Timing.clocked_by ~sample:Rise sck)

type state = Deselected | Command | Read | Write

let%transaction serve =
  [ machine Deselected ~on:[ (rises cs_n, Deselected); (falls cs_n, Command) ] (function
      | Deselected -> [ drive miso released; stay ]
      | Command -> [ receive spi [ field cmd ]; branch (msb cmd) [ goto Read ] ~else_:[ goto Write ] ]
      | Read -> [ send spi [ stream read_data (Bytes vdd) ~max_bytes:1 ]; goto Read ]
      | Write -> [ receive spi [ field data ]; push writes (cmd @: data); goto Write ]) ]

let%process spi_target = [ serve ]
