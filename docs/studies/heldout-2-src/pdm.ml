(* PDM microphone receiver (as in the common digital-MEMS-microphone data
   sheets, e.g. Infineon IM69D130 / Knowles SPH0641 / ST MP34DT: CLK
   0.4..3.3 MHz from the host, DATA 1 bit per clock, two microphones share
   DATA: the SELECT=low one drives DATA after CLK falls and the host reads
   it on CLK's rise; the SELECT=high one drives after CLK rises and is read
   on CLK's fall; each releases DATA (high-Z) on the other edge).

   We drive CLK. Standard 3.072 MHz (48 kHz x 64) is 19.53 cycles at 60 MHz:
   not an integer, so CLK here is 10 + 10 cycles = 3.000 MHz (46.875 kHz
   PCM at /64), inside the microphones' range. (Exact 3.072 MHz needs a
   fractional bit timer, or a 61.44 MHz board clock.)

   Decimation, in the thread: each 16-bit PDM word is reduced to its
   popcount (a first-order CIC of 16, the boxcar), then a 3rd-order CIC of
   decimation 4 runs at the word rate (187.5 kHz): integrators every word,
   combs every 4th. The filter is sinc1(16) . sinc3(4 at /16), 16-bit
   modular arithmetic (the gain, 16 x 4^3 = 1024, fits). Output: 16-bit
   two's complement PCM, (c - 512) << 5, at 46.875 kHz.
   (A classic sinc^4 of 64 at the bit rate needs 4 adds per PDM bit: 20
   cycles a bit gives 5 ops at 2 slots, so not that one.)

   Variants:
   - pdm_raw: the PDM words straight to the host (host decimates).
   - pdm_mono: CIC in the thread, left (rise) microphone.
   - pdm_stereo: a second thread reads the right microphone on CLK's fall,
     clocked_by the CLK pin the first thread drives. *)
open Protodsl.Proto

let%pin clk = output
let%pin pdm_data = input
let%pin clk_in = input (* the right channel's thread reads CLK back *)

(* PDM_HALF (speed sweeps only): the half period in cycles *)
let half_n = match Sys.getenv_opt "PDM_HALF" with Some s -> int_of_string s | None -> 10
let half = cycles half_n (* 10: 3.000 MHz *)
let mic_l = line ~rx:pdm_data (Timing.clocked ~sample:Rise clk ~t_low:half ~t_high:half)
let mic_r = line ~rx:pdm_data (Timing.clocked_by ~min_period:(cycles (2 * half_n)) ~sample:Fall clk_in)

(* ---------------- raw: words to the host ---------------- *)
let%to_host pdm_words = bits 16 ~depth:64
(* one 16-bit word per receive, on one grid *)
let%transaction raw_words = [ forever [ receive mic_l [ stream pdm_words ] ] ]

let%process pdm_raw_proc = [ raw_words ]

(* ---------------- CIC in the thread ---------------- *)
let k16 v = of_int ~width:16 v

module Cic (X : sig
  val w : t
  val a : t
  val i1 : t
  val i2 : t
  val i3 : t
  val d1 : t
  val d2 : t
  val d3 : t
  val c : t
  val ph : t
end) =
struct
  open X

  let popcount =
    [ a := w -: (srl w 1 &: k16 0x5555);
      a := (a &: k16 0x3333) +: (srl a 2 &: k16 0x3333);
      a := (a +: srl a 4) &: k16 0x0f0f;
      a := (a +: srl a 8) &: k16 0x001f ]

  let integrate = [ i1 := i1 +: a; i2 := i2 +: i1; i3 := i3 +: i2; ph := ph +:. 1 ]

  let comb pcm =
    branch (ph ==:. 0)
      [ c := i3 -: d1; d1 := i3; a := c -: d2; d2 := c; c := a -: d3; d3 := a;
        push pcm (sll (c -: k16 512) 5) ]
end

type st = Run

let%to_host pcm_l = bits 16 ~depth:32
let%var wl = bits 16 and al = bits 16 and l1 = bits 16 and l2 = bits 16 and l3 = bits 16
let%var e1 = bits 16 and e2 = bits 16 and e3 = bits 16 and cl = bits 16 and phl = bits 2

module L = Cic (struct
  let w = wl and a = al and i1 = l1 and i2 = l2 and i3 = l3 and d1 = e1 and d2 = e2 and d3 = e3 and c = cl and ph = phl
end)

let%transaction listen_left =
  [ machine Run (function Run -> [ receive mic_l [ field wl ] ] @ L.popcount @ L.integrate @ [ L.comb pcm_l; goto Run ]) ]

let%process pdm_left = [ listen_left ]

let%to_host pcm_r = bits 16 ~depth:32
let%var wr = bits 16 and ar = bits 16 and r1 = bits 16 and r2 = bits 16 and r3 = bits 16
let%var f1 = bits 16 and f2 = bits 16 and f3 = bits 16 and cr = bits 16 and phr = bits 2

module R = Cic (struct
  let w = wr and a = ar and i1 = r1 and i2 = r2 and i3 = r3 and d1 = f1 and d2 = f2 and d3 = f3 and c = cr and ph = phr
end)

let%transaction listen_right =
  [ machine Run (function Run -> [ receive mic_r [ field wr ] ] @ R.popcount @ R.integrate @ [ R.comb pcm_r; goto Run ]) ]

let%process pdm_right = [ listen_right ]

let%program pdm_raw = chip [ place pdm_raw_proc [ clk => uio 0; pdm_data => ui 0 ] ]
let%program pdm_mono = chip [ place pdm_left [ clk => uio 0; pdm_data => ui 0 ] ]

let%program pdm_stereo =
  chip [ place pdm_left [ clk => uio 0; pdm_data => ui 0 ]; place pdm_right [ clk_in => uio 0; pdm_data => ui 0 ] ]

let programs = [ ("pdm_raw", pdm_raw); ("pdm_mono", pdm_mono); ("pdm_stereo", pdm_stereo) ]
