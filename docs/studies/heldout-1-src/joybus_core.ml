(* joybus (joybus.ml) for the core bench (r5, set 1): the console and the
   controller each on its own pin (uio 0, uio 1), tied on the board: a chip
   pin has one driver (Core.Wiring), so two nodes of one bus are two pins
   and the bus a wired-AND outside the chip. *)
include Joybus
open Protodsl.Proto

let%program joybus_board = chip [ place console [ data => uio 0 ]; place pad_device [ pad => uio 1 ] ]
let programs = [ ("joybus_core", joybus_board) ]
