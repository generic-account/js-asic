(* PT2262 / EV1527 433 MHz OOK remote codes (Princeton PT2262 and
   Silvan EV1527 data sheets; the PT2272 decoder's behaviour), rewritten
   with the language extensions (docs/studies/lang-ext.md; v1:
   docs/studies/heldout-2-src/pt2262.ml).

   Timing in units u = 4 alpha (alpha: the encoder's oscillator period,
   set by Rosc; typically u = 300..600 us). The OOK receiver output is
   high while the 433 MHz carrier is on.
   - a pulse cycle is 4u: "short" = high 1u, low 3u; "long" = high 3u,
     low 1u.
   - PT2262: 12 tri-state code bits, each 2 pulse cycles: '0' = short
     short, '1' = long long, 'F' (floating pin) = short long (long short
     is not produced). Then a sync bit: high 1u, low 31u. The word repeats
     while a key is held (at least 4 words).
   - EV1527: a preamble (high 1u, low 31u), then 24 bits (20-bit ID, 4
     data), each one pulse cycle: 0 = short, 1 = long. Repeats while
     held.

   The line is an alphabet: short and long are the bits, the sync is a
   third symbol ([~others], sent with [sym]); a reader matches lengths
   ([~tol]) and reads PT2262's trits as pulse-pair symbols ([syms]). *)
open Protodsl.Proto

(* ---------------- Encoders (fixed unit: symbol segments are constants) ---------------- *)

(* An encoder with high/low lengths in us: short = (hs, ls), long = (hl, ll),
   sync = (hs, sync_low).
   GAP (G-RUNTIME-SEGMENTS, still): a symbol's lengths are constants, so an
   encoder's unit (Rosc) cannot be a param: one process per unit. *)
module Encoder (U : sig
  val pin_name : string
  val hs : int
  val ls : int
  val hl : int
  val ll : int
  val sync_low : int
end) =
struct
  let rf_out = Declare.pin U.pin_name output
  let nm x = U.pin_name ^ "_" ^ x
  let ev1527 = Declare.param (nm "ev1527") (bits 1) (* 1: preamble before each word; 0: PT2262, sync after *)
  let words = Declare.from_host (nm "words") (bits 32) (* repeats(8), 24 pulse bits, first sent = bit 23 *)
  let e_word = Declare.var (nm "word") (bits 32)
  let e_raw = Declare.var (nm "raw") (bits 24)
  let e_reps = Declare.var (nm "reps") (bits 8)
  let sync = [ (high, us U.hs); (low, us U.sync_low) ]
  let pt = line ~tx:rf_out ~idle:low (Timing.pulses ~zero:[ (high, us U.hs); (low, us U.ls) ] ~one:[ (high, us U.hl); (low, us U.ll) ] ~others:[ sync ] ())

  type st = Next | Word | Gap

  let send_code =
    Declare.transaction "send_code"
      [ machine Next (function
          | Next -> [ pop words ~into:e_word; e_raw := e_word.:[23, 0]; e_reps := e_word.:[31, 24]; goto Word ]
          | Word -> [ send pt [ branch ev1527 [ sym sync ]; field e_raw; branch ~:ev1527 [ sym sync ] ]; goto Gap ]
          | Gap -> [ branch (e_reps ==:. 0) [ goto Next ]; e_reps := e_reps -:. 1; goto Word ]) ]

  let proc = Declare.process ("encoder_" ^ U.pin_name) [ send_code ]
end

(* a nominal u = 350 us encoder *)
module E1 = Encoder (struct
  let pin_name = "rf_a"
  let hs = 350
  let ls = 1050
  let hl = 1050
  let ll = 350
  let sync_low = 10850
end)

(* a skewed one, as cheap remotes are: u ~ 520 us, short high 600 us,
   long high 1400 us (ratio 2.33, not 3), sync low 16000 us *)
module E2 = Encoder (struct
  let pin_name = "rf_b"
  let hs = 600
  let ls = 1400
  let hl = 1400
  let ll = 600
  let sync_low = 16000
end)

(* a fast one (u = 100 us), for a short bench of the software decoder *)
module E3 = Encoder (struct
  let pin_name = "rf_c"
  let hs = 100
  let ls = 300
  let hl = 300
  let ll = 100
  let sync_low = 3100
end)

(* ---------------- Decoder by symbols (u = 350 us, +-120 us a segment) ---------------- *)

(* A PT2272-like decoder for remotes at the nominal unit: the sync, then a
   word of 12 trits (PT2262: [syms] of the pulse pairs; a "long short"
   pair matches none: a code violation) or of 24 pulse bits (EV1527), then
   the next sync (PT2262's own, EV1527's next preamble; none: the last
   word). A word seen twice running is reported (once), as v1.
   GAP (G-TOL-ABS): [~tol] is one length in cycles for every segment, so
   +-120 us is +-34 % of a 1u segment but +-1 % of the 31u sync low; real
   remotes vary in u by +-30 % (Rosc) and in duty, which v1's software
   decoder (below, kept) follows by learning u from each sync. A relative
   tolerance (per segment, a fraction of its length) would cover a fixed
   range of units; a learned unit still needs software. *)
let u = 350
let short = [ (high, us u); (low, us (3 * u)) ]
let long = [ (high, us (3 * u)); (low, us u) ]
let sync = [ (high, us u); (low, us (31 * u)) ]
let p0 = short @ short and p1 = long @ long and pf = short @ long
let%pin rf_sym = input
let rx_line = line ~rx:rf_sym (Timing.pulses ~zero:short ~one:long ~others:[ sync; p0; p1; pf ] ~tol:(us 120) ())

let%param pt_mode = bits 1 (* 1: PT2262 words (trits); 0: EV1527 (bits) *)
let%to_host sym_codes = bits 26 (* pt_valid(1), raw 24 pulse bits, confirmed(1) *)

let%var sraw = bits 24 and slast = bits 24 and shas_last = bits 1 and sreported = bits 1
let trits = List.init 12 (fun k -> Declare.var (Printf.sprintf "trit%d" k) (bits 2))

(* a trit's pulse pair: '0' 00, '1' 11, 'F' 01 *)
let pair t = [ t ==:. 1; t <>:. 0 ]

(* PT2262: no "long short" pair *)
let valid raw =
  let firsts = concat_msb (List.init 12 (fun k -> raw.:(23 - (2 * k)))) and seconds = concat_msb (List.init 12 (fun k -> raw.:(22 - (2 * k)))) in
  (firsts &: ~:seconds) ==:. 0

type s = Seek | Word | Next

let%transaction sym_decode =
  [ machine Seek (function
      | Seek ->
          [ shas_last := gnd;
            sreported := gnd;
            receive rx_line [ coded ~else_:[ goto Seek ] [ sym ~else_:[ goto Seek ] sync ] ];
            goto Word ]
      | Word ->
          [ receive rx_line
              [ coded ~else_:[ goto Seek ]
                  [ branch pt_mode (List.map (fun t -> syms ~into:t ~else_:[ goto Seek ] [ p0; p1; pf ]) trits) ~else_:[ field sraw ] ] ];
            branch pt_mode [ sraw := concat_msb (List.concat_map pair trits) ];
            (* a PT2272 acts on a word seen twice running *)
            branch (shas_last &: (sraw ==: slast))
              [ branch ~:sreported [ push sym_codes (valid sraw @: sraw @: vdd); sreported := vdd ] ]
              ~else_:[ slast := sraw; shas_last := vdd; sreported := gnd ];
            goto Next ]
      | Next -> [ receive rx_line [ coded ~else_:[ goto Seek ] [ sym ~else_:[ goto Seek ] sync ] ]; goto Word ]) ]

let%process sym_decoder = [ sym_decode ]

(* ---------------- Decoder in software (any unit 100 us .. 1.1 ms; ratio-based; v1's) ---------------- *)

let%pin rf_in = input (* OOK receiver data out: high = carrier *)
let%to_host codes = bits 26 (* pt_valid(1) ev_mode-free raw 24 pulse bits, confirmed(1) *)
let%result unit_cycles = bits 17 (* the last sync's unit, in cycles *)

let%var h = bits 22 and l = bits 22 and u = bits 17 and raw = bits 24 and last_raw = bits 24
and n = bits 5 and thr = bits 27 and thr2 = bits 22 and u_half = bits 22 and u2 = bits 22 and u3 = bits 22 and u4 = bits 22 and u5 = bits 22 and has_last = bits 1 and reported = bits 1

let w = 27
let z x = uresize x w
let times20 x = z (x @: zero 4) +: z (x @: zero 2)
let times40 x = z (x @: zero 5) +: z (x @: zero 3)

(* the sync: a high of 67 us .. 2 ms, then a low of 20 .. 40 highs; in
   steps (the engine has 2 temp words) *)
type d = Seek | Sync | Bits | Bit_low | Done_word

let not_sync = [ goto Sync ]
let sync_checks =
  [ branch ((h <:. 4_000) |: (h >:. 120_000)) not_sync;
    thr := times20 h;
    branch (z l <: thr) not_sync;
    thr := times40 h;
    branch (z l >: thr) not_sync ]

(* a pulse: high within (u/2, 4u); a whole cycle within (3u, 5u); long iff
   high > 2u *)
let uz = uresize u 22
let unit_setup = [ u_half := srl uz 1; u2 := sll uz 1; u3 := u2 +: uz; u4 := sll uz 2; u5 := u4 +: uz ]
let h_checks = [ branch (h <: u_half) not_sync; branch (h >: u4) not_sync ]
let p_checks = [ thr2 := h +: l; branch (thr2 <: u3) not_sync; branch (thr2 >: u5) not_sync ]
let long = h >: u2
(* v1 also had [~on:[ (stable (is rf_in low) ~for_:(ms 100) &: has_last,
   Seek) ]] (forget a word after 100 ms quiet), which the barrel no longer
   takes (7 chained held entries; the condition unit has 4 with a
   counter). It never acted: quiet, the Sync state's timeouts (45 ms at
   most) reach Seek, which forgets the word, first. *)
let%transaction decode =
  [ machine Seek (function
      | Seek -> [ has_last := gnd; reported := gnd; wait (is rf_in low); wait (is rf_in high); goto Sync ]
      | Sync (* at a rise *) ->
          [ wait (is rf_in low) ~elapsed:h ~timeout:(ms 3) ~else_:[ goto Seek ];
            wait (is rf_in high) ~elapsed:l ~timeout:(ms 45) ~else_:[ goto Seek ];
            seq sync_checks;
            thr := z h +: z l;
            u := thr.:[21, 5];
            unit_cycles := u;
            seq unit_setup;
            n := zero 5;
            goto Bits ]
      | Bits (* at a pulse's rise *) ->
          [ wait (is rf_in low) ~elapsed:h ~timeout:(ms 5) ~else_:[ goto Seek ];
            seq h_checks;
            raw := raw.:[22, 0] @: long;
            goto Bit_low ]
      | Bit_low ->
          [ wait (is rf_in high) ~elapsed:l ~timeout:(ms 5)
              ~else_:[ (* silence after the last pulse (EV1527's last word) *)
                       branch (n ==:. 23) [ goto Done_word ]; goto Seek ];
            branch (n ==:. 23) [ goto Done_word ];
            seq p_checks;
            n := n +:. 1;
            goto Bits ]
      | Done_word ->
          [ (* a PT2272 acts on a word seen twice running *)
            branch (has_last &: (raw ==: last_raw))
              [ branch ~:reported [ push codes (valid raw @: raw @: vdd); reported := vdd ] ]
              ~else_:[ last_raw := raw; has_last := vdd; reported := gnd ];
            (* the next sync follows at once (PT2262), or the next preamble
               (EV1527): we are at a rise, or in silence *)
            branch (is rf_in high) [ goto Sync ];
            goto Seek ]) ]

let%process decoder = [ decode ]
