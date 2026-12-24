(* Boards the verification pipeline adds to dsl/examples and dsl/fanout
   (compile/bin/all_boards.ml): programs written for it. *)
open Protodsl.Proto

let%program spi_ctrl = chip [ Spi_ctrl.(place spi_controller [ sck => uo 0; mosi => uo 1; miso => ui 0; cs_n => uo 2 ]) ]

let all = [ ("spi_ctrl", spi_ctrl) ]
