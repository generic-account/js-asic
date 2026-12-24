(* pdm.ml's raw variant alone, for the engine target (pdm.ml's CIC
   transactions are engine build errors). *)
open Protodsl.Proto

let%pin clk = output
let%pin pdm_data = input
let mic_l = line ~rx:pdm_data (Timing.clocked ~sample:Rise clk ~t_low:(cycles 10) ~t_high:(cycles 10))
let%to_host pdm_words = bits 16 ~depth:64
let%transaction raw_words = [ forever [ receive mic_l [ stream pdm_words ] ] ]
let%process pdm_raw_proc = [ raw_words ]
let%program pdm_raw = chip [ place pdm_raw_proc [ clk => uio 0; pdm_data => ui 0 ] ]
let programs = [ ("pdm_raw", pdm_raw) ]
