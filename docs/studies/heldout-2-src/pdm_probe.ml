(* Checker probe: pdm_left with its loop unrolled once by hand, so the
   second receive continues the grid after a run of CIC work. The rolled
   version (pdm.ml) models one receive only. *)
open Protodsl.Proto
include Pdm

let%transaction listen_unrolled =
  [ machine Run (function
      | Run ->
          [ receive mic_l [ field wl ] ] @ L.popcount @ L.integrate @ [ L.comb pcm_l ]
          @ [ receive mic_l [ field wl ] ] @ L.popcount @ L.integrate @ [ L.comb pcm_l; goto Run ]) ]

let%process pdm_unrolled = [ listen_unrolled ]
let%program pdm_probe = chip [ place pdm_unrolled [ clk => uio 0; pdm_data => ui 0 ] ]
let programs = [ ("pdm_probe", pdm_probe) ]
