(* UART 8E1 at the pins (dsl/examples/uart.ml's frame: idle 1, start 0,
   8 data bits LSB first, even parity, stop 1), written from the standard
   and verif/spec (frames.ml Uart, line_uart.ml), not from the port:
   a cycle-exact monitor of a transmitter, and an adversarial transmitter
   with the standard's timing freedom for the chip's receiver. Bit period
   [p] cycles. *)
open! Base
open Hardcaml
open Signal
open Env

(* The receiver of the standard, cycle-exact: a character starts at a
   fall of the idle line (cycle s); bit k is [s + kp, s + (k+1)p), sampled
   at s + kp + p/2. Returns (valid, byte, start): valid in the stop bit's
   sample cycle, start in the start edge's cycle. Asserted (the chip is
   the transmitter, so it must be exact):
     <name>_start   the start bit is 0 at its sample;
     <name>_parity  the parity bit is the xor of the data bits (even);
     <name>_stop    the stop bit is 1;
     <name>_edges   inside a character the line changes only at bit
                    boundaries (so every bit is exactly p cycles);
     <name>_idle    outside characters the line only falls (a start). *)
let monitor ctx ~name ~p ~line =
  let s = espec ctx in
  let pw = Int.ceil_log2 (p + 1) in
  let infr = wire 1
  and ph = wire pw
  and k = wire 4
  and sh = wire 8
  and par = wire 1 in
  (* the line before the setup ended: idle *)
  let prev = ~:(reg s ~:line) in
  let fall = prev &: ~:line in
  let change = prev ^: line in
  let start = ~:infr &: fall in
  let endb = ph ==:. p - 1 in
  let last = infr &: endb &: (k ==:. 10) in
  infr <== reg s (mux2 start vdd (mux2 last gnd infr));
  ph <== reg s (mux2 start (one pw) (mux2 endb (zero pw) (ph +:. 1)));
  k <== reg s (mux2 start (zero 4) (mux2 (infr &: endb) (k +:. 1) k));
  let sample = infr &: (ph ==:. p / 2) in
  let data = sample &: (k >=:. 1) &: (k <=:. 8) in
  sh <== reg s (mux2 data (line @: select sh 7 1) sh);
  par <== reg s (mux2 start gnd (mux2 data (par ^: line) par));
  let valid = sample &: (k ==:. 10) in
  assert_ ctx (name ^ "_start") ~:(sample &: (k ==:. 0) &: line);
  assert_ ctx (name ^ "_parity") ~:(sample &: (k ==:. 9) &: (line <>: par));
  assert_ ctx (name ^ "_stop") ~:(valid &: ~:line);
  assert_ ctx (name ^ "_edges") ~:(infr &: change &: (ph <>:. 0));
  assert_ ctx (name ^ "_idle") ~:(~:infr &: change &: line);
  (* [bit]: in the cycle a data bit is read, its index (0 = LSB) *)
  valid, sh, start, (data, k -:. 1)
;;

(* An adversarial transmitter of up to [frames] characters. Each starts
   whenever the adversary likes (any idle gap, back to back included) and
   carries a free byte, a free parity bit and a free stop bit (so parity
   and framing errors are sent too; after a 0 stop bit the line idles
   [brk] cycles before the next start: the standard needs 1, for a start
   edge; README finding 1).
   Each bit lasts p-1, p or p+1 cycles (free per bit), the edge drift
   from the ideal grid of the start edge within +-dmax at every edge:
   jitter and baud mismatch. With [glitches], the line may be inverted for
   single cycles inside a bit (a pulse of 1 cycle, below the two-flop
   synchroniser's resolution of a level, so the shortest a pad can show):
   at an offset q in [2, len-3] of the bit, outside the receiver's sample
   window [w0, w1] (the mid-bit read plus drift), not in the stop bit after
   w0 nor on the idle line (there the standard's receiver hunts for a
   start: any low is one; the chip has no pad filter, README). The pad
   shows each change of the line in its cycle or one cycle late (free per
   change: the synchroniser's first flop may resolve either way). Returns
   (pad, stop_begin, word): stop_begin in the last cycle of the parity
   bit, word (valid from the character's start to the next start) the
   receiver's expected rx_data word (0 @ byte, 0x101 parity, 0x102 framing:
   frames.ml Uart.rx_word). *)
let adversary ctx ~name ~p ~dmax ~glitches ~w0 ~w1 ~brk ~frames =
  let s = espec ctx in
  let go = free ctx (name ^ "_go") 1
  and d = free ctx (name ^ "_d") 2
  and g = free ctx (name ^ "_glitch") 1
  and m = free ctx (name ^ "_late") 1
  and byte_in = free ctx (name ^ "_byte") 8
  and par_in = free ctx (name ^ "_par") 1
  and stop_in = free ctx (name ^ "_stopbit") 1 in
  assume ctx (name ^ "_d_legal") (d <>:. 3);
  let lw = Int.ceil_log2 (Int.max (p + 3) (brk + 1)) in
  let act = wire 1
  and k = wire 4
  and pos = wire lw
  and len = wire lw
  and dacc = wire 6
  and byte = wire 8
  and parb = wire 1
  and stopb = wire 1
  and hold = wire lw
  and nsent = wire 4 in
  let start = ~:act &: go &: (nsent <:. frames) &: (hold ==:. 0) in
  let endb = act &: (pos ==: len -:. 1) in
  let newbit = start |: (endb &: (k <>:. 10)) in
  let nlen = of_int ~width:lw (p - 1) +: uresize d lw in
  let dacc' = mux2 start (zero 6) dacc +: sresize (uresize d 3 -:. 1) 6 in
  assume ctx (name ^ "_drift") (~:newbit |: ((dacc' <+. dmax + 1) &: (dacc' >+. -dmax - 1)));
  let fin = endb &: (k ==:. 10) in
  act <== reg s (mux2 start vdd (mux2 fin gnd act));
  k <== reg s (mux2 start (zero 4) (mux2 endb (k +:. 1) k));
  pos <== reg s (mux2 (newbit |: endb) (zero lw) (pos +:. 1));
  len <== reg s (mux2 newbit nlen len);
  dacc <== reg s (mux2 newbit dacc' dacc);
  byte <== reg s ~enable:start byte_in;
  parb <== reg s ~enable:start par_in;
  stopb <== reg s ~enable:start stop_in;
  (* after a 0 stop bit: [brk] idle cycles before the next start (at
     least 1, else there is no start edge) *)
  hold <== reg s (mux2 (fin &: ~:stopb) (of_int ~width:lw brk) (mux2 (hold ==:. 0) hold (hold -:. 1)));
  nsent <== reg s (mux2 start (nsent +:. 1) nsent);
  let data_bit = mux (k -:. 1) (bits_lsb byte) in
  let level =
    mux2
      act
      (mux2 (k ==:. 0) gnd (mux2 (k ==:. 9) parb (mux2 (k ==:. 10) stopb data_bit)))
      vdd
  in
  let window =
    let below = pos <:. w0 in
    (pos >=:. 2) &: (pos <: len -:. 2) &: (below |: ((pos >:. w1) &: (k <>:. 10)))
  in
  let w = level ^: if glitches then g &: act &: window else gnd in
  let wprev = ~:(reg s ~:w) in
  let pad = mux2 ((w ^: wprev) &: m) wprev w -- (name ^ "_pad") in
  ignore (k -- (name ^ "_k") : Signal.t);
  ignore (pos -- (name ^ "_pos") : Signal.t);
  if glitches then cover ctx (name ^ "_glitch_used") (g &: act &: window);
  let parity = reduce ~f:( ^: ) (bits_lsb byte) in
  let word =
    mux2
      ~:stopb
      (of_int ~width:9 0x102)
      (mux2 (parb <>: parity) (of_int ~width:9 0x101) (gnd @: byte))
  in
  (* the stop bit begins: the character is all there but its stop bit *)
  let stop_begin = endb &: (k ==:. 9) in
  pad, stop_begin, word
;;
