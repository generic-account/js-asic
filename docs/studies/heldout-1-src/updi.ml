(* UPDI board: the programmer and the model target on one open-drain pin. *)
open Protodsl.Proto

let%program updi_board =
  chip [ Updi_prog.(place updi_programmer [ updi => uio 0 ]); Updi_tgt.(place updi_target [ updi_t => uio 0 ]) ]

let programs = [ ("updi", updi_board) ]
