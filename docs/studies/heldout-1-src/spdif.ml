(* S/PDIF board: the transmitter looped to the receiver. *)
open Protodsl.Proto

let%program spdif_board =
  chip [ Spdif_tx.(place spdif_tx [ spdif_out => uo 0 ]); Spdif_rx.(place spdif_rx [ spdif_in => ui 0 ]) ]

let%program spdif_host_coded_board =
  chip [ Spdif_txh.(place spdif_txh [ spdif_out => uo 0 ]); Spdif_rx.(place spdif_rx [ spdif_in => ui 0 ]) ]

let programs = [ ("spdif", spdif_board) ]
