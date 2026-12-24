(* Incremental quadrature encoder with index (A/B in quadrature, Z once a
   revolution; as in the usual encoder data sheets / MCU QEI peripherals):
   x4 decoding, every edge of A or B counts one, up when A leads B:
     (A,B) 00 -> 10 -> 11 -> 01 -> 00  = +1 each step
   a step where both changed is an error (a lost edge: too fast, or noise).
   Z: on its rise the count is latched to the host (and the count zeroed if
   [zero_at_index]); gated or ungated index both work, ungated latches at
   the first quadrature step the rise is seen in.

   Speed: up to 1 MHz edges (60 cycles between edges at 60 MHz).

   No edge is ever missed silently: the wait is on the levels differing
   from the last ones taken ([is a high ^: pa]), not on edges, so an edge
   during the update is seen at the next wait, and two edges in one pass
   show as a double change (counted as an error).

   The count is 16 bits (wraps; the host extends it from the reports);
   a report (count, errors) goes to the host every [report_cycles]
   without an edge, and at the latest after every 256 edges. *)
open Protodsl.Proto

let%pin enc_a = input and enc_b = input and enc_z = input
let%param report_cycles = bits 16 (* e.g. 60000: 1 ms *)
let%param zero_at_index = bits 1
let%var pa = bits 1 and pb = bits 1 and pz = bits 1 and na = bits 1 and nb = bits 1 and nz = bits 1
let%var zmode = bits 1
let%var count = bits 16 and errs = bits 8 and since = bits 8
let%to_host position = bits 24 ~depth:16 (* errors, count *)
let%to_host index_latch = bits 16 ~depth:8 (* the count at Z's rise *)

type st = Track

let moved = (is enc_a high ^: pa) |: (is enc_b high ^: pb)
let report = [ push position (errs @: count); since := zero 8 ]

let%transaction track =
  [ pa := is enc_a high;
    pb := is enc_b high;
    pz := is enc_z high;
    zmode := zero_at_index;
    machine Track (function
      | Track ->
          [ wait ~timeout:(cycles_of ~min:(us 10) report_cycles) ~else_:(report @ [ goto Track ]) moved;
            na := is enc_a high;
            nb := is enc_b high;
            nz := is enc_z high;
            branch ((na ^: pa) ^: (nb ^: pb))
              [ count := mux2 (na ^: pb) (count +:. 1) (count -:. 1) ]
              ~else_:[ errs := errs +:. 1 ];
            pa := na;
            pb := nb;
            branch (nz &: ~:pz) [ push index_latch count; branch zmode [ count := zero 16 ] ];
            pz := nz;
            since := since +:. 1;
            branch (since ==:. 0) report;
            goto Track ]) ]

let%process quad_decoder = [ track ]

(* v2, the fast one: the (A,B) state is the machine state, so each state
   waits on the two pins against constants (and Z against its last level:
   3 pins + 1 var, the 4 inputs a watch may have), and the direction of
   each move is a constant of the state and the pin that changed. *)
type q = Init | S00 | S01 | S10 | S11

let st a b = match (a, b) with false, false -> S00 | false, true -> S01 | true, false -> S10 | true, true -> S11
let nlvl v = if v then low else high

(* forward: 00 -> 10 -> 11 -> 01 -> 00. A moved: up iff new A <> B; B moved: up iff new B = A *)
let%var count2 = bits 16 and errs2 = bits 8 and since2 = bits 8 and pz2 = bits 1 and zmode2 = bits 1
let%to_host position2 = bits 24 ~depth:16
let%to_host index2 = bits 16 ~depth:8
let report2 = [ push position2 (errs2 @: count2); since2 := zero 8 ]
(* [motion]: also report every 256 steps while moving (else only after
   report_cycles without an edge) *)
let step ~motion up =
  [ (count2 := if up then count2 +:. 1 else count2 -:. 1) ]
  @ if motion then [ since2 := since2 +:. 1; branch (since2 ==:. 0) report2 ] else []

let state ~motion a b =
  let step = step ~motion in
  let here = st a b in
  [ wait ~timeout:(cycles_of ~min:(us 10) report_cycles)
      ~else_:(report2 @ [ goto here ])
      (is enc_a (nlvl a) |: is enc_b (nlvl b) |: (is enc_z high ^: pz2));
    branch (is enc_a (nlvl a))
      [ branch (is enc_b (nlvl b))
          [ errs2 := errs2 +:. 1; goto (st (not a) (not b)) ]
          ~else_:(step (a = b) (* new A = not a; up iff new A <> B *) @ [ goto (st (not a) b) ]) ]
      ~else_:
        [ branch (is enc_b (nlvl b))
            (step (a <> b) (* new B = not b; up iff new B = A *) @ [ goto (st a (not b)) ])
            ~else_:
              [ (* Z changed *)
                branch (is enc_z high &: ~:pz2) [ push index2 count2; branch zmode2 [ count2 := zero 16 ] ];
                pz2 := is enc_z high;
                goto here ] ] ]

let track2_steps ~motion =
  let state = state ~motion in
  [ pz2 := is enc_z high;
    zmode2 := zero_at_index;
    errs2 := zero 8;
    machine Init (function
      | Init ->
          [ branch (is enc_a high)
              [ branch (is enc_b high) [ goto S11 ] ~else_:[ goto S10 ] ]
              ~else_:[ branch (is enc_b high) [ goto S01 ] ~else_:[ goto S00 ] ] ]
      | S00 -> state false false
      | S01 -> state false true
      | S10 -> state true false
      | S11 -> state true true) ]

let%transaction track2 = track2_steps ~motion:true
let%transaction track2_quiet = track2_steps ~motion:false
let%process quad_fast = [ track2 ]
let%process quad_fast_quiet = [ track2_quiet ]

(* The lean loop, for speed: no double-change check, no index; the count
   moves +1 or -1 on every change seen (a double change counts wrong). *)
let%var la = bits 1 and lb = bits 1 and lcount = bits 16
let%to_host lposition = bits 16 ~depth:16

let%transaction track_lean =
  [ la := is enc_a high;
    lb := is enc_b high;
    machine Track (function
      | Track ->
          [ wait ~timeout:(cycles_of ~min:(us 10) report_cycles)
              ~else_:[ push lposition lcount; goto Track ]
              ((is enc_a high ^: la) |: (is enc_b high ^: lb));
            la := is enc_a high;
            lcount := lcount +: mux2 (la ^: lb) (of_int ~width:16 1) (ones 16);
            lb := is enc_b high;
            goto Track ]) ]

let%process quad_lean = [ track_lean ]

let%program quad_board = chip [ place quad_decoder [ enc_a => ui 0; enc_b => ui 1; enc_z => ui 2 ] ]
let%program quad_lean_board = chip [ place quad_lean [ enc_a => ui 0; enc_b => ui 1 ] ]
let%program quad_fast_board = chip [ place quad_fast [ enc_a => ui 0; enc_b => ui 1; enc_z => ui 2 ] ]
let%program quad_quiet_board = chip [ place quad_fast_quiet [ enc_a => ui 0; enc_b => ui 1; enc_z => ui 2 ] ]
let programs = [ ("quad_quiet", quad_quiet_board); ("quad_enc", quad_board); ("quad_lean", quad_lean_board); ("quad_fast", quad_fast_board) ]
