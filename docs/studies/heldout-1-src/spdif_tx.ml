(* S/PDIF (IEC 60958-1 / -3 consumer) transmitter, 48 kHz, 2 channels.

     subframe = 32 time slots, LSB first:
       0-3   preamble (B: block start, ch A; M: ch A; W: ch B)
       4-27  audio, 24 bits (slot 4 = LSB)
       28 V, 29 U, 30 C (channel status, one bit per frame), 31 P (even
       parity over slots 4..31)
     frame = 2 subframes (A, B), block = 192 frames.

   Biphase-mark: every slot starts with a transition, a 1 adds one in the
   middle. A preamble breaks the rule (it holds a level for 1.5 slots):
     B 11101000, M 11100010, W 11100100 (or their complements; which one
   follows from the level before, so only the transitions matter).
   48 kHz: 64 slots x 48k = 3.072 Mbit/s, a slot 325.5 ns = 19.53 cycles of
   60 MHz, half a slot 9.77.

   Biphase-mark is NRZI over half slots (a 0 changes the level): each data
   bit b is the half-slot pair (0, ~b), a preamble a fixed 8-half-slot NRZI
   pattern. The even parity of the bits is the parity of the pairs: over 27
   pairs the parity of the ~b is parity(b) xor 1 = ~P, the second half of
   P's pair, so a 1-bit crc around the pairs (and the first half of P's
   pair, a 0) sends exactly that.

   GAP (rate): a line period is a whole number of cycles; 10 cycles a half
   slot is 3.0 Mbit/s, 46.875 kHz at 60 MHz (2.3 % slow). It is exactly
   48 kHz with the chip clocked at 61.44 MHz (TT's clock is the user's).
   GAP (coding): no biphase-mark coding; the pairs are worked out bit by
   bit, one 2-bit item each.
   WORKAROUND: the host marks the block start (frame 0 of 192) in bit 27:
   counting frames on the chip costs a run between two subframes, which
   continue one grid and leave half a slot for it. *)
open Protodsl.Proto

let half_cycles = match Sys.getenv_opt "HALF" with Some s -> int_of_string s | None -> 10

let%pin spdif_out = output
let%from_host tx_subframes = bits 28 (* block start, C U V, audio 24: channel A then B *)
let%var w = bits 28

let halves_tx = line ~tx:spdif_out ~idle:low ~bit_order:Lsb_first ~coding:Nrzi (Timing.period ~sample:(cycles 1) (cycles half_cycles))

(* a constant from its bits in wire order (first sent first) *)
let wire l = of_int ~width:(List.length l) (fst (List.fold_left (fun (v, k) b -> (v lor (b lsl k), k + 1)) (0, 0) l))

(* the preambles as NRZI half slots: 0 = a transition *)
let pre_b = wire [ 0; 1; 1; 0; 0; 0; 1; 1 ]
let pre_m = wire [ 0; 1; 1; 0; 1; 1; 0; 0 ]
let pre_w = wire [ 0; 1; 1; 0; 1; 0; 0; 1 ]

(* data bit i as its half-slot pair: (0, ~b), first half first *)
let pair i = field (~:(select w i i) @: gnd)
let data = crc ~width:1 ~poly:1 (List.init 27 pair @ [ reserved gnd ])

let%transaction transmit =
  [ forever
      [ pop tx_subframes ~into:w;
        send halves_tx [ branch (msb w) [ reserved pre_b ] ~else_:[ reserved pre_m ]; data ];
        pop tx_subframes ~into:w;
        send halves_tx [ reserved pre_w; data ] ] ]

let%process spdif_tx = [ transmit ]
let%program spdif_tx_board = chip [ place spdif_tx [ spdif_out => uo 0 ] ]
let programs = [ ("spdif_tx", spdif_tx_board) ]
