(* sbus (sbus.ml) for the core bench (r5, set 1): no program copies (the
   core does not cover them: Core_interp.covers), so the transmitter's pin
   is the S.BUS line itself (uo 1; the core's port inverts: a coder's
   inverted code), and the receiver that read the UART level reads that
   line too (ui 0, tied to it on the board; ui 1 the raw one's). The old
   transmitter drives it uninverted, so the old interpreter's run of this
   board fails; the core's is the one that counts. *)
include Sbus
open Protodsl.Proto

let%program sbus_board = chip [ place sbus_transmitter [ sbus_tx => uo 1 ]; place sbus_receiver [ sbus_rx => ui 0 ]; place sbus_receiver_raw [ sbus_inv => ui 1 ] ]
let programs = [ ("sbus_core", sbus_board) ]
