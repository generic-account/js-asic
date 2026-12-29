(* SNES controller: the console's reader and the controller (two 4021-style
   shift registers), on one chip.

   There is no public Nintendo document; the numbers are the ones every
   reference uses (J. Christy, "SNES controller protocol" (1996), and the
   SNES Development Manual, Book I, ch. 24.2 "Standard controller
   serial data"):
   - LATCH (console -> pad): a 12 us high pulse, every 16.67 ms (once per
     NTSC frame, 60 Hz). While it is high the pad loads its buttons, and
     data bit 0 (B) is on DATA.
   - CLOCK (console -> pad): rests high; 6 us after LATCH falls, 16 pulses,
     each 6 us low then 6 us high (12 us period, 50 % duty). The pad shifts
     the next bit out on each rising edge; the console reads DATA on each
     falling edge.
   - DATA (pad -> console): active low (a pressed button reads 0). Order:
     B Y Select Start Up Down Left Right A X L R, then 4 bits that are 1 on
     a standard pad (the ID nibble).
   1 cycle = 16.67 ns: 6 us = 360 cycles, 12 us = 720, 16.67 ms = 1 000 000. *)
open Protodsl.Proto

(* ---------------- Console side (the reader) ---------------- *)

let%pin latch = output and clk = output and data = input
let%to_host pads = bits 16 (* bit 0 = B ... bit 11 = R, bits 12..15 the ID; 1 = pressed *)
let%var buttons = bits 16 and frame_tmr = bits 1

(* The clock rests high; a bit is the high phase (the pad has changed DATA
   at its rise), then the low phase, read at the fall. Fresh, the first
   (high) phase starts at once, so LATCH's fall and the first read are 6 us
   apart (Christy: "6 us after the fall of the latch"). *)
let pad_rx = line ~rx:data ~bit_order:Lsb_first (Timing.clocked ~sample:Fall ~idle:high clk ~t_low:(us 6) ~t_high:(us 6))

(* 60 Hz: one poll per 1 000 000 cycles, timed by a stable timer restarted
   by a store as LATCH rises (the store and the drive are in one run, so
   the period is 1 000 000 + the wait's 1 + the run's cycles: see bench). *)
(* LATCH as a one-bit frame: high for exactly 12 us (Christy), released
   (low) at the next bit's change. Read at 719 so that the steps after it
   (the clock's receive) start at 720, as LATCH falls; with [drive]/[hold]
   the drive's own run cycle made it 721. *)
let latch_line = line ~tx:latch ~idle:low (Timing.period ~sample:(cycles 719) (us 12))

let frame = stable frame_tmr ~for_:(cycles 1_000_000)

let%transaction poll =
  [ forever
      [ frame_tmr := vdd;
        send latch_line [ reserved vdd ];
        receive pad_rx [ field buttons ];
        push pads (~:buttons) (* active low on the wire *);
        wait frame ] ]

let%process snes_host = [ poll ]

(* ---------------- Controller side ---------------- *)

let%pin p_latch = input and p_clk = input and p_data = output
let%from_host pad_state = bits 16 (* 1 = pressed; the latest is kept *)
let%var cur = bits 16 and out = bits 16

(* The console's clock: the pad changes DATA after each rise, the console
   reads at the fall. 12 us is the console's period (no faster). Fresh (at
   LATCH's fall, the clock high since the last poll) the first bit, B,
   changes at once. *)
let pad_tx = line ~tx:p_data ~idle:high ~bit_order:Lsb_first (Timing.clocked_by ~sample:Fall ~min_period:(us 12) p_clk)

type pstate = Wait_latch

let%transaction serve =
  [ machine Wait_latch
      ~on:[ (rises p_latch, Wait_latch) ] (* a new latch restarts a poll cut short *)
      (function
        | Wait_latch ->
            [ wait (falls p_latch);
              branch (has_data pad_state) [ pop pad_state ~into:cur ];
              out := ~:cur;
              send pad_tx [ field out ];
              goto Wait_latch ]) ]

let%process snes_pad = [ serve ]

let%program snes_board =
  chip
    [ place snes_host [ latch => uo 0; clk => uo 1; data => ui 0 ];
      place snes_pad [ p_latch => ui 1; p_clk => ui 2; p_data => uo 2 ] ]

let programs = [ ("snes_board", snes_board) ]
