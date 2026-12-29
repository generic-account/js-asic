(* RC PPM (CPPM) decoder + 8-channel servo PWM generator.

   Spec: there is no published standard for CPPM. The numbers below are
   the de-facto ones every RC transmitter/receiver vendor uses; written
   from memory (spec caveat), cross-checked against the conventions
   documented by e.g. the Futaba/Graupner trainer-port descriptions and
   the ArduPilot / Betaflight "PPM receiver" docs (not at hand):
   - A frame is a train of short separator pulses (300..400 us, either
     polarity); a channel's value is the time from one pulse's leading
     edge to the next one's: 1000..2000 us (1500 us centre; 900..2100 us
     on extended-range transmitters).
   - After the last channel, a sync gap: no pulse for more than 3 ms (the
     usual decoder threshold; frames are 20..22.5 ms for 8 channels).
   - Servo PWM (the "analog servo" convention): a positive pulse of the
     channel's width, 1..2 ms, repeated every 20 ms (50 Hz). Each servo
     has its own wire; the pulses need not be simultaneous, and the usual
     receiver (a 4017-style decoder) sends them one after another, as
     here.
   1 cycle = 16.67 ns: 1 ms = 60 000 cycles, 3 ms = 180 000, 20 ms =
   1 200 000. *)
open Protodsl.Proto

(* ---------------- Decoder ---------------- *)

let%pin ppm = input

(* the measured channel times, in cycles (17 bits: up to 2.18 ms), read
   by the generator: one writer (the decoder), any reader *)
let%shared ch0 = bits 17 and ch1 = bits 17 and ch2 = bits 17 and ch3 = bits 17
let%shared ch4 = bits 17 and ch5 = bits 17 and ch6 = bits 17 and ch7 = bits 17
let chans = [ ch0; ch1; ch2; ch3; ch4; ch5; ch6; ch7 ]

(* leading edge to leading edge: up to 4.37 ms (18 bits; all 1s beyond),
   enough to tell a sync gap (> 3 ms) *)
let%var t = bits 18 and idx = bits 4
let%to_host frames = bits 20 (* channel index (3 bits) @ cycles (17) *)

let sync_gap = 180_000 (* 3 ms *)
let max_ch = 131_071 (* 2.18 ms: a longer time that is no sync is clamped *)

let store =
  seq
    (List.mapi (fun i c -> branch (idx ==:. i) [ c := mux2 (t >=:. max_ch) (of_int ~width:17 max_ch) (t.:[16, 0]) ]) chans)

(* back-to-back waits measure leading edge to leading edge ([~elapsed]
   counts from the wait before, the run between included) *)
(* no channel is stored until the first sync gap (idx 8: past the 8th) *)
let%transaction decode =
  [ idx := of_int ~width:4 8;
    forever
      [ wait (rises ppm) ~elapsed:t;
        branch (t >=:. sync_gap) [ idx := zero 4 ]
          ~else_:
            [ branch (idx <:. 8)
                [ store;
                  push frames (idx.:[2, 0] @: mux2 (t >=:. max_ch) (of_int ~width:17 max_ch) (t.:[16, 0]));
                  idx := idx +:. 1 ] ] ] ]

let%process cppm_decoder = [ decode ]

(* ---------------- Servo generator ---------------- *)

let%pin s0 = output and s1 = output and s2 = output and s3 = output
let%pin s4 = output and s5 = output and s6 = output and s7 = output
let servos = [ s0; s1; s2; s3; s4; s5; s6; s7 ]
(* 50 Hz frame timer. WORKAROUND: the direct form, [hold ~mark:frame] on
   the first pulse and [hold ~from:frame (ms 20)] after the last, is
   refused: "an anchor is 16 bits (at most 32704)" cycles, 545 us. A
   [stable] timer restarted by a store as the first pulse starts instead
   (as set 3's SNES poll). *)
let%var frame_tmr = bits 1
let frame = stable frame_tmr ~for_:(cycles (1_200_000 - 3))

(* A pulse is [hold] plus the run after it (the next servo's drives and
   its length's setup): [width_adj] cycles, taken off the hold so the
   wire shows the channel's time (bench-measured on the interpreter; a
   target whose runs cost otherwise is off by the difference). The last
   pulse is followed by one drive only (1 cycle). Below 900 us (no signal
   yet: 0) a pulse is 900 us. *)
let width_adj = 9
let len ?(adj = width_adj) c = cycles_of ~min:(us 900) (mux2 (c <:. adj) c (c -:. adj))

(* 50 Hz: the timer restarts in the run before the first pulse's hold;
   after the last pulse, wait for it (3 cycles short: the wait acts the
   cycle after it holds, and the store and drive run; bench-measured). *)
let pwm_steps n =
  [ forever
      ([ frame_tmr := vdd; drive s0 high; hold (len ch0) ]
      @ List.concat
          (List.init (n - 1) (fun i ->
               [ drive (List.nth servos i) low;
                 drive (List.nth servos (i + 1)) high;
                 hold (len ~adj:(if i = n - 2 then 1 else width_adj) (List.nth chans (i + 1))) ]))
      @ [ drive (List.nth servos (n - 1)) low; wait frame ]) ]

let%transaction pwm = pwm_steps 8
let%transaction pwm6 = pwm_steps 6
let%process servo_gen = [ pwm ]
let%process servo_gen6 = [ pwm6 ]

(* Package C has 6 pins usable as ports (pin mux): 8 servo outputs are
   refused there ("8 pins used as ports ... package C has 6 ports"), as a
   build error under the barrel target. So the 8-servo board is built
   only for the neutral target; the 6-servo board (servos 0-5; channels
   7 and 8 still decoded and pushed) is the one for the chip. *)
let board6 =
  chip
    [ place cppm_decoder [ ppm => ui 0 ];
      place servo_gen6 [ s0 => uo 0; s1 => uo 1; s2 => uo 2; s3 => uo 3; s4 => uo 4; s5 => uo 5 ] ]

let%program cppm_board6 = board6

let full () =
  chip
    [ place cppm_decoder [ ppm => ui 0 ];
      place servo_gen [ s0 => uo 0; s1 => uo 1; s2 => uo 2; s3 => uo 3; s4 => uo 4; s5 => uo 5; s6 => uo 6; s7 => uo 7 ] ]

let cppm_board = match !target with Neutral -> Some (Declare.program "cppm_board" (full ())) | Barrel _ -> None

let programs = (match cppm_board with Some b -> [ ("cppm_board", b) ] | None -> []) @ [ ("cppm_board6", cppm_board6) ]
