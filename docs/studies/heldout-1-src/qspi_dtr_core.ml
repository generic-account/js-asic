(* qspi_dtr (qspi_dtr.ml) for the core bench (r5, set 1): one process,
   the controller, with its own FIFO data for the bytes (the core reads
   both edges in it: no readers). The old DSL cannot (qspi_dtr.ml's GAP):
   its read_sdr, the host name's owner, is a stand-in (SDR reads at the
   rises), so the old interpreter's run of this board fails its data
   check; the core's is the one that counts. IO0..IO3 on uio 0..3: a
   lanes line is the lead port's (uio 0, lanes uio 1..3). *)
include Qspi_dtr
open Protodsl.Proto

let%to_host data = bits 8 ~depth:64
let quad_rx = line ~rx:(lanes [ io3; io2; io1; io0 ]) (Timing.clocked ~sample:Rise sck ~t_low:(cycles half) ~t_high:(cycles half))
let%transaction read_sdr = [ receive quad_rx [ stream data ~words:length ] ]
let%process dtr_controller = [ fast_read_quad_dtr; read_sdr ]
let%program qspi_dtr_board = chip [ place dtr_controller [ sck => uio 4; cs_n => uio 5; io0 => uio 0; io1 => uio 1; io2 => uio 2; io3 => uio 3 ] ]
let programs = [ ("qspi_dtr_core", qspi_dtr_board) ]
