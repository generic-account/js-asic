(* The library's timed and misc idioms (W7e: timers, pulses, copies, the
   small path benches): plain OCaml functions returning core statements
   and blocks, as lib.ml. Nothing here has semantics of its own.

   - long times: an exact deadline chain from a time in a register (16-bit
     At_t steps of 2^15), and a held entry past one counter (a cascade:
     the next entry holds the previous one's level);
   - ~elapsed: exact edge times from a port in Edges timing (no cond
     stamps), differences of 16-bit stamps;
   - run-time stables: a level held for a register's cycles (the entry's
     length is the program's, so a run-time one is a deadline);
   - restarting a flag's stable (a store of the same value restarts the
     old DSL's; an entry sees levels, so the flag drops for a cycle). *)
open Core
open Lib

(* ---- long times ---- *)

let step_max = 1 lsl 15

(* the blocks [pre ^ "_long"] and [pre ^ "_rest"] wait until [t] + n
   (exactly; t is a 16-bit time a Stamp or an edge gave), with [k] a
   counter; [evs]: events that end the wait early (to their label). They
   fall through to the next block. [Set k] comes first: [start]. *)
let until_long ~pre ?(evs = []) ~t ~k n =
  let steps = n / step_max and rest = n mod step_max in
  let w = Wait (List.map (fun (e, l) -> (e, Some l)) evs, Some (At_t t, None)) in
  ( [ Set (k, K steps) ],
    [ { name = pre ^ "_long";
        body = [ If (Op (Eq, R k, K 0), [ Goto (pre ^ "_rest") ], []); Set (t, Op (Add, R t, K step_max)); Set (k, Op (Sub, R k, K 1)); w; Goto (pre ^ "_long") ] };
      { name = pre ^ "_rest"; body = (if rest = 0 then [] else [ Set (t, Op (Add, R t, K rest)); w ]) } ] )

(* a Held entry's longest exact length is 4095 x 256 (Cond_spec.of_mode);
   [held_long src n]: an entry high once [src] has been high n cycles
   (now included: Held (n - 1) when it fits), a cascade of exact stages
   past that, each stage one cycle of its own (the chained entry's level
   is seen a cycle later). Returns the last entry. *)
let held_max = 4095 * 256

let exact_part t =
  (* the largest exact Held length <= t *)
  if t <= 4095 then t else if t <= 4095 * 16 then t / 16 * 16 else min held_max (t / 256 * 256)

let held_long ?b ?(f = fun a _ -> a) src n =
  let rec go first src t =
    let p = exact_part t in
    let c = if first then entry ?b src ~mode:(Held p) (fun a _ b _ -> f a b) else entry src ~mode:(Held p) (fun a _ _ _ -> a) in
    if p = t then c else go false (Sentry c.k) (t - p - 1)
  in
  go true src (n - 1)

(* ---- edges and elapsed times ---- *)

(* a port that stamps each [e] edge of its pin (no items) *)
let edges e = coder (Edges e)

(* the next stamped edge after now: drop what the port holds, take the next *)
let next_edge p r = [ Abort (`Port p); Get (p, r, 16) ]

(* x := min (v, 2^w - 1): an elapsed count saturates in its width *)
let saturate x w v =
  let top = (1 lsl w) - 1 in
  if w >= 16 then [ Set (x, v) ] else [ If (Op (Ltu, K top, v), [ Set (x, K top) ], [ Set (x, v) ]) ]

(* ---- stables ---- *)

(* [hi] high for the run-time cycles in [len] (a register), restarted
   while [lo] (its complement) shows: the block [pre], falling through
   once it held. [t] a time register. *)
let stable_rt ~pre ~hi ~lo ~len ~t =
  [ { name = pre;
      body =
        [ Wait ([ (Level hi, None) ], None); Stamp t; Set (t, Op (Add, R t, R len)); Wait ([ (Level lo, Some pre) ], Some (At_t t, None)) ] } ]

(* a flag's stable restarted: the flag drops for a cycle, then is set *)
let restart f = [ Set (f, K 0); delay 1; Set (f, K 1) ]

(* ---- bit stuffing (the old [stuffed ~after]) ----
   [stuff ~after v k]: the k bits of v (LSB first, as sent) with the
   complement inserted after each [after] equal bits, built in zero time
   into [w] (LSB first) and its length [n] (k + the stuffed bits <= 16):
   statements, unrolled over the k bits; [run], [lb] (the last bit), [bt]
   scratch registers. One Put of [w], [n] bits sends it. *)
let stuff ~after ~w ~n ~run ~lb ~bt v k =
  let put x = [ Set (w, Op (Or, R w, Op (Shl, x, R n))); Set (n, Op (Add, R n, K 1)) ] in
  [ Set (w, K 0); Set (n, K 0); Set (run, K 0); Set (lb, K 0) ]
  @ List.concat
      (List.init k (fun j ->
           [ Set (bt, Ext (v, j, 1));
             If (Op (And, Op (Ne, R run, K 0), Op (Eq, R bt, R lb)), [ Set (run, Op (Add, R run, K 1)) ], [ Set (run, K 1); Set (lb, R bt) ]) ]
           @ put (R bt)
           @ [ If (Op (Eq, R run, K after), put (Op (Xor, R lb, K 1)) @ [ Set (lb, Op (Xor, R lb, K 1)); Set (run, K 1) ], []) ]))

(* the pins read high (the pull-up) before the pads' first levels are
   through the synchronisers, and an entry's previous values are 0 at
   reset (Cond_spec.reset): in cycles 0 .. 2 an entry on a pin low from
   reset shows high (and a rise). A wait or an On at a transaction's
   start comes after them (a start at cycle 0: the benches) *)
let after_reset = delay 3

(* ---- held-out set 1 (r5-w9-s1) ---- *)

(* a 16-bit register's odd bits packed into its low 8 (bit 2k + 1 to bit
   k), the rest 0, in place ([inv]: of its complement): the second halves
   of a line read as half cells, two a bit (S/PDIF's NRZI half slots:
   a bit's second half a change for a 1) *)
let odd_bits ?(inv = false) r =
  let step s m = Set (r, Op (And, Op (Or, R r, Op (Shr, R r, K s)), K m)) in
  [ Set (r, Op (And, Op (Shr, (if inv then Op (Xor, R r, K 0xFFFF) else R r), K 1), K 0x5555)); step 1 0x3333; step 2 0x0F0F; step 4 0x00FF ]

(* ---- held-out set 3 (W9) ---- *)

(* [wait_by ~s ~rem d evs ~late]: wait for [evs] (labels as Wait's: None
   goes on after) until the 16-bit time in [d] (a stamp plus a constant:
   a period's end, a reply window), then to [late]; [late] at once when
   less than [lead] cycles are left or [d] has passed (d - now as a signed
   16-bit difference). The deadline's T is a stamp here plus the time
   left, bounded by the two branches, so the schedule check follows it:
   an [At_t d] straight after code that an external event starts may be
   reached late, which the check refuses. [s], [rem]: 16-bit scratch. *)
let wait_by ?(lead = 128) ~s ~rem d evs ~late =
  [ Stamp s; Set (rem, Op (Sub, R d, R s)); If (Op (Geu, R rem, K 0x8000), [ Goto late ], []); If (Op (Ltu, R rem, K lead), [ Goto late ], []);
    Set (s, Op (Add, R s, R rem)); Wait (evs, Some (At_t s, Some late)) ]

(* [at_by ~s ~rem d]: d := a T for a [Put (p, item, Some d)] at the 16-bit
   time in [d]: d itself when it is [lead] to 4000 cycles ahead of a
   stamp here (Window.at), else (d near or past) the stamp plus [lead]:
   a stamp plus a bounded register, which the schedule check follows (a
   T computed from an earlier deadline may be past when the code reaches
   its AT). *)
let at_by ?(lead = 64) ~s ~rem d =
  [ Stamp s; Set (rem, Op (Sub, R d, R s));
    If (Op (Geu, R rem, K 4000), [ Set (rem, K lead) ], []); If (Op (Ltu, R rem, K lead), [ Set (rem, K lead) ], []); Set (d, Op (Add, R s, R rem)) ]
