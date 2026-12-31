(* Held-out set 2: the quadrature encoder decoders (docs/studies/
   heldout-2-src/quad_enc.ml, its spec notes: x4, Z latch, reports) in
   the core, the four variants with their old host names: param
   report_cycles zero_at_index; quad_decoder FIFOs position (24 bits: 2
   words) index_latch, vars count errs; quad_fast / quad_fast_quiet
   position2 index2; quad_lean lposition; pins enc_a enc_b enc_z.

   The levels last taken are soft flags, so "a pin differs from the last
   level taken" is a condition entry (pin xor flag), as the old wait on
   levels: an edge during the update is seen at the next wait. The report
   timeout is a deadline at a stamp plus max (report_cycles, 600)
   (report_cycles at most 32767: Lib.require, fail 0). v2: the (A,B)
   state is the block, its wait an entry of the two pins against the
   state's constants and Z against its flag (a WAIT on two events). *)
open Jscore
open Core
open Lib

(* the timeout: t := now + max (rc, 600) *)
let timeout rc t = [ Stamp t; If (Op (Ltu, R rc, K 600), [ Set (t, Op (Add, R t, K 600)) ], [ Set (t, Op (Add, R t, R rc)) ]) ]

(* the entries over a soft flag see its write a cycle or two later (the
   cascade's filter): a wait right after the write would see the old
   level and wake at once, so the update waits them out *)
(* the pads reach the entries and Pin reads 2 cycles late: the first
   sample waits for the levels driven at start *)
let settle = Wait ([], Some (Within 2, None))

let pins3 () = (pin "enc_a", pin "enc_b", pin "enc_z")

let quad_decoder () =
  let a, b, z = pins3 () in
  proc "quad_decoder" [ (a, `In); (b, `In); (z, `In) ] (fun () ->
      let rc = param "report_cycles" 16 and zero_at = param "zero_at_index" 1 in
      let pa = flag "pa" and pb = flag "pb" and pz = var "pz" 1 and na = var "na" 1 and nb = var "nb" 1 and nz = var "nz" 1 in
      let count = var "count" 16 and errs = var "errs" 8 and since = var "since" 8 and t = var "t" 16 in
      let position = chan ~to_host:true ~depth:32 "position" and index_latch = chan ~to_host:true ~depth:8 "index_latch" in
      let xa = entry ~b:(Sflag pa) (Spin a) (fun a _ b _ -> a <> b) and xb = entry ~b:(Sflag pb) (Spin b) (fun a _ b _ -> a <> b) in
      let moved = entry ~b:(Sentry xb.k) (Sentry xa.k) (fun a _ b _ -> a || b) in
      let report = [ Push (position, R count); Push (position, R errs); Set (since, K 0) ] in
      [ { tr_name = "track";
          blocks =
            [ { name = "go"; body = require ~hi:32767 rc 0 @ [ Wait ([], Some (Within 4, None)); Set (pa, Pin a); Set (pb, Pin b); Set (pz, Pin z) ] };
              { name = "Track"; body = timeout rc t @ [ Wait ([ (Level moved, None) ], Some (At_t t, Some "report")) ] };
              { name = "step";
                body =
                  [ Set (na, Pin a); Set (nb, Pin b); Set (nz, Pin z);
                    If (Op (Xor, Op (Xor, R na, R pa), Op (Xor, R nb, R pb)), [ If (Op (Xor, R na, R pb), [ Set (count, Op (Add, R count, K 1)) ], [ Set (count, Op (Sub, R count, K 1)) ]) ],
                        [ If (Op (And, Op (Xor, R na, R pa), Op (Xor, R nb, R pb)), [ Set (errs, Op (Add, R errs, K 1)) ], []) ]);
                    Set (pa, R na); Set (pb, R nb); settle;
                    If (Op (And, R nz, Op (Xor, R pz, K 1)), [ Push (index_latch, R count); If (R zero_at, [ Set (count, K 0) ], []) ], []);
                    Set (pz, R nz); Set (since, Op (Add, R since, K 1)); If (Op (Eq, R since, K 0), report, []); Goto "Track" ] };
              { name = "report"; body = report @ [ Goto "Track" ] } ] } ])

(* v2: forward 00 -> 10 -> 11 -> 01 -> 00; A moved: up iff new A <> B; B moved: up iff new B = A *)
let fast ~motion name tr ~fifo ~index () =
  let a, b, z = pins3 () in
  proc name [ (a, `In); (b, `In); (z, `In) ] (fun () ->
      let rc = param "report_cycles" 16 and zero_at = param "zero_at_index" 1 in
      let pz2 = flag "pz2" and t = var "t" 16 in
      let count2 = var "count2" 16 and errs2 = var "errs2" 8 and since2 = var "since2" 8 in
      let position2 = chan ~to_host:true ~depth:32 fifo and index2 = chan ~to_host:true ~depth:8 index in
      let zch = entry ~b:(Sflag pz2) (Spin z) (fun a _ b _ -> a <> b) in
      let report = [ Push (position2, R count2); Push (position2, R errs2); Set (since2, K 0) ] in
      let st a b = Printf.sprintf "S%d%d" (Bool.to_int a) (Bool.to_int b) in
      let step up = [ Set (count2, if up then Op (Add, R count2, K 1) else Op (Sub, R count2, K 1)) ] @ if motion then [ Set (since2, Op (Add, R since2, K 1)); If (Op (Eq, R since2, K 0), report, []) ] else [] in
      let state sa sb =
        let here = st sa sb in
        let moved = levels2 a b (fun x y -> x <> sa || y <> sb) in
        let ma = if sa then Op (Eq, Pin a, K 0) else Pin a and mb = if sb then Op (Eq, Pin b, K 0) else Pin b in
        [ { name = here; body = timeout rc t @ [ Wait ([ (Level moved, None); (Level zch, None) ], Some (At_t t, Some (here ^ "_rep"))) ] };
          { name = here ^ "_ev";
            body =
              [ If (ma, [ If (mb, [ Set (errs2, Op (Add, R errs2, K 1)); Goto (st (not sa) (not sb)) ], step (sa = sb) @ [ Goto (st (not sa) sb) ]) ],
                    [ If (mb, step (sa <> sb) @ [ Goto (st sa (not sb)) ],
                          [ If (Op (And, Pin z, Op (Xor, R pz2, K 1)), [ Push (index2, R count2); If (R zero_at, [ Set (count2, K 0) ], []) ], []); Set (pz2, Pin z); settle; Goto here ]) ]) ] };
          { name = here ^ "_rep"; body = report @ [ Goto here ] } ]
      in
      [ { tr_name = tr;
          blocks =
            [ { name = "Init"; body = require ~hi:32767 rc 0 @ [ Wait ([], Some (Within 4, None)); Set (pz2, Pin z); Set (errs2, K 0);
                If (Pin a, [ If (Pin b, [ Goto "S11" ], [ Goto "S10" ]) ], [ If (Pin b, [ Goto "S01" ], [ Goto "S00" ]) ]) ] } ]
            @ state false false @ state false true @ state true false @ state true true } ])

let quad_fast = fast ~motion:true "quad_fast" "track2" ~fifo:"position2" ~index:"index2"
let quad_fast_quiet = fast ~motion:false "quad_fast_quiet" "track2_quiet" ~fifo:"position2" ~index:"index2"

let quad_lean () =
  let a = pin "enc_a" and b = pin "enc_b" in
  proc "quad_lean" [ (a, `In); (b, `In) ] (fun () ->
      let rc = param "report_cycles" 16 in
      let la = flag "la" and lb = flag "lb" and lcount = var "lcount" 16 and t = var "t" 16 in
      let lposition = chan ~to_host:true ~depth:16 "lposition" in
      let xa = entry ~b:(Sflag la) (Spin a) (fun a _ b _ -> a <> b) and xb = entry ~b:(Sflag lb) (Spin b) (fun a _ b _ -> a <> b) in
      let moved = entry ~b:(Sentry xb.k) (Sentry xa.k) (fun a _ b _ -> a || b) in
      [ { tr_name = "track_lean";
          blocks =
            [ { name = "go"; body = require ~hi:32767 rc 0 @ [ Wait ([], Some (Within 4, None)); Set (la, Pin a); Set (lb, Pin b) ] };
              { name = "Track"; body = timeout rc t @ [ Wait ([ (Level moved, None) ], Some (At_t t, Some "report")) ] };
              { name = "step";
                body =
                  [ If (Op (And, Op (Eq, Pin a, R la), Op (Eq, Pin b, R lb)), [ settle; Goto "Track" ], []);
                    Set (la, Pin a); If (Op (Xor, R la, R lb), [ Set (lcount, Op (Add, R lcount, K 1)) ], [ Set (lcount, Op (Sub, R lcount, K 1)) ]); Set (lb, Pin b); settle; Goto "Track" ] };
              { name = "report"; body = [ Push (lposition, R lcount); Goto "Track" ] } ] } ])

let all = [ ("quad_decoder", quad_decoder, []); ("quad_fast", quad_fast, []); ("quad_fast_quiet", quad_fast_quiet, []); ("quad_lean", quad_lean, []) ]
