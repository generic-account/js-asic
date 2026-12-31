(* the updi bench (updi_test.ml) on updi_core.ml's board: uio 0 and uio 1 tied *)
let run = Updi_test.run_with ~prog:Updi_core.updi_board ~net:[ (0, Protodsl.Proto.uio 0); (0, Protodsl.Proto.uio 1) ]
