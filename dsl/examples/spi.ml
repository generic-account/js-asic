(* SPI target, mode 0 (sample on SCK rising, change on falling), MSB first.
   A register device: a command byte (bit 7 = read, bits 6..0 = register),
   then data bytes, read from or written by the controller, until CS rises.
   MISO is released between transfers, so several targets can share it.
   A read takes each byte from [read_data] when its first bit is due, on
   the SCK fall right after the previous byte. *)
open Protodsl.Proto

let%pin sck = input and mosi = input and cs_n = input
let%pin miso = inout
let%var cmd = bits 8 and data = bits 8
let%from_host read_data = bits 8
let%to_host writes = bits 16 (* command, data *)

(* SCK up to 6 MHz: a phase of at least 10/2 - 1 = 4 cycles must hold the
   3 for MISO to change (SCK seen 2 cycles late, the drive 1 more). *)
let spi = line ~tx:miso ~rx:mosi (Timing.clocked_by ~min_period:(cycles 10) ~sample:Rise sck)

type state = Command | Read | Write

let%transaction serve =
  [ machine Command ~on:[ (is cs_n high, Command) ] (function
      | Command ->
          [ wait (falls cs_n);
            receive spi [ field cmd ];
            (* the first read byte goes out here: through goto Read it
               would be due 4 cycles after the read, with 3 spent *)
            branch (msb cmd) [ send spi [ stream read_data ]; goto Read ] ~else_:[ goto Write ] ]
      | Read -> [ send spi [ stream read_data ]; goto Read ]
      | Write -> [ receive spi [ field data ]; push writes (cmd @: data); goto Write ]) ]

let%process spi_target = [ serve ]
