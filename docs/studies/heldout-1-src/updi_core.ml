(* UPDI (updi.ml) for the core bench (r5, set 1): the programmer on uio 0,
   the model target on uio 1, tied on the board (a chip pin has one
   driver: Core.Wiring), the one open-drain wire outside the chip. *)
include Updi
open Protodsl.Proto

let%program updi_board =
  chip [ Updi_prog.(place updi_programmer [ updi => uio 0 ]); Updi_tgt.(place updi_target [ updi_t => uio 1 ]) ]

let programs = [ ("updi_core", updi_board) ]
