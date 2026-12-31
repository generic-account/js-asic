(* the qspi_dtr bench (one flash model: qspi_dtr_test.ml) on the
   one-process board *)
let run = Qspi_dtr_test.run_with ~one:true Qspi_dtr_core.qspi_dtr_board
