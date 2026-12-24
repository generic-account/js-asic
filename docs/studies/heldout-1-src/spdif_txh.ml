(* S/PDIF transmitter, host-coded variant (see spdif_tx.ml for the format).
   WORKAROUND for the barrel: the host does the biphase-mark coding: it
   pushes each subframe as 4 words of 16 NRZI half slots (preamble, the
   (0, ~b) pairs, parity), first sent in bit 0; the chip only shifts them
   out, on one grid, at 10 cycles a half slot (46.875 kHz at 60 MHz, 48 kHz
   at 61.44 MHz). *)
open Protodsl.Proto

let half_cycles = match Sys.getenv_opt "HALF" with Some s -> int_of_string s | None -> 10

let%pin spdif_out = output
let%from_host tx_halves = bits 16

let halves_tx = line ~tx:spdif_out ~idle:low ~bit_order:Lsb_first ~coding:Nrzi (Timing.period ~sample:(cycles 1) (cycles half_cycles))

let%transaction transmit = [ forever [ send halves_tx [ stream tx_halves ~words:(of_int ~width:4 4) ] ] ]

let%process spdif_txh = [ transmit ]
let%program spdif_txh_board = chip [ place spdif_txh [ spdif_out => uo 0 ] ]
let programs = [ ("spdif_txh", spdif_txh_board) ]
