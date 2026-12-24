(* PT2262 / EV1527 433 MHz OOK remote codes (Princeton PT2262 and
   Silvan EV1527 data sheets; the PT2272 decoder's behaviour).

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
   So both are a sync of 32u and 24 pulse cycles; they differ in where the
   sync sits and in how pulses pair into symbols. *)
open Protodsl.Proto

(* ---------------- Encoders (fixed unit: a pulses line is constants) ---------------- *)

(* An encoder with high/low lengths in us: short = (hs, ls), long = (hl, ll),
   sync = (hs, sync_low). *)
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

  let pt =
    line ~tx:rf_out ~idle:low
      (Timing.pulses ~zero:[ (high, us U.hs); (low, us U.ls) ] ~one:[ (high, us U.hl); (low, us U.ll) ] ())

  (* WORKAROUND: the sync is a third symbol (high 1u, low 31u); a pulses
     line has two, so it is written with drives and holds between sends
     (each send then starts fresh; a run's few cycles of slack go into the
     sync's low). *)
  let sync = [ drive rf_out high; hold (us U.hs); drive rf_out low; hold (us U.sync_low) ]

  type st = Next | Word | Gap

  let send_code =
    Declare.transaction "send_code"
      [ machine Next (function
          | Next -> [ pop words ~into:e_word; e_raw := e_word.:[23, 0]; e_reps := e_word.:[31, 24]; goto Word ]
          | Word ->
              [ branch ev1527 sync;
                send pt [ field e_raw ];
                branch ~:ev1527 sync;
                goto Gap ]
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

(* ---------------- Decoder (any unit 100 us .. 1.1 ms; ratio-based) ---------------- *)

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

(* PT2262: pairs (first, second) = bits (23 - 2k, 22 - 2k); "long short"
   is not a symbol *)
let firsts = concat_msb (List.init 12 (fun k -> raw.:(23 - (2 * k))))
let seconds = concat_msb (List.init 12 (fun k -> raw.:(22 - (2 * k))))
let pt_valid = (firsts &: ~:seconds) ==:. 0


let quiet = stable (is rf_in low) ~for_:(ms 100)

let%transaction decode =
  [ machine Seek ~on:[ (quiet &: has_last, Seek) ] (function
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
              [ branch ~:reported [ push codes (pt_valid @: raw @: vdd); reported := vdd ] ]
              ~else_:[ last_raw := raw; has_last := vdd; reported := gnd ];
            (* the next sync follows at once (PT2262), or the next preamble
               (EV1527): we are at a rise, or in silence *)
            branch (is rf_in high) [ goto Sync ];
            goto Seek ]) ]

let%process decoder = [ decode ]

let%program pt2262_board =
  chip ~engines:Chip.[ full; times 2 std ]
    [ place E1.proc [ E1.rf_out => uo 0 ]; place E2.proc [ E2.rf_out => uo 1 ]; place decoder [ rf_in => ui 0 ] ]

let programs = [ ("pt2262", pt2262_board) ]
