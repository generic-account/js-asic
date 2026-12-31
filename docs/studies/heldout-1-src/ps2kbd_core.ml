(* PS/2 (ps2kbd.ml) for the core bench (r5, set 1): the device on uio 0 / 1,
   the host on uio 2 / 3, tied on the board (a chip pin has one driver:
   Core.Wiring). *)
include Ps2kbd
open Protodsl.Proto

let%program ps2kbd_board = chip [ place keyboard_device [ kclk => uio 0; kdata => uio 1 ]; place ps2_host [ hclk => uio 2; hdata => uio 3 ] ]
let programs = [ ("ps2kbd_core", ps2kbd_board) ]
