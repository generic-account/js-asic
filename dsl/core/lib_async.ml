(* The async serial family's library (uart, dmx512, modbus, lin, sdi12,
   mdb): characters, long holds and long silences over the core. Like
   lib.ml, nothing here has semantics of its own: each function returns
   core statements, blocks or condition entries. *)
open Core
open Lib

(* ---- straight-line code with labels: blocks in order, each falling
   through to the next ---- *)
type code = { mutable done_ : block list; mutable cur : stmt list; mutable name : label }

let code name = { done_ = []; cur = []; name }
let emit c l = c.cur <- c.cur @ l

(* a new block from here (the one before falls through to it) *)
let label c l =
  c.done_ <- c.done_ @ [ { name = c.name; body = c.cur } ];
  c.cur <- [];
  c.name <- l

let blocks c = label c "_end"; List.filter (fun (b : block) -> b.name <> "_end" || b.body <> []) c.done_

let syms = ref 0
let gensym p = incr syms; Printf.sprintf "%s~%d" p !syms

(* ---- characters ---- *)

(* a character's word, LSB first: start 0, [bits] data bits, the parity
   bit ([`Even] / [`Odd] / [`None]), [stop] stop bits 1; its value and
   length *)
let char_word ?(parity = `None) ?(stop = 1) ?(bits = 8) v =
  let data = Op (Shl, (match v with R r when r.r_width <= bits -> v | _ -> Ext (v, 0, bits)), K 1) in
  let pb = match parity with `None -> None | `Even -> Some (Par (Ext (v, 0, bits))) | `Odd -> Some (Op (Xor, Par (Ext (v, 0, bits)), K 1)) in
  let np = if pb = None then 0 else 1 in
  let stops = ((1 lsl stop) - 1) lsl (1 + bits + np) in
  let w = match pb with Some p -> Op (Or, data, Op (Shl, p, K (1 + bits))) | None -> data in
  (Op (Or, w, K stops), 1 + bits + np + stop)

(* a received character word (as [char_word] lays it out, the start bit
   at bit 0): its data, whether its first stop bit is 1, whether its
   parity holds *)
let char_data ?(bits = 8) w = Ext (R w, 1, bits)
let char_stop ?(parity = `None) ?(bits = 8) w = Ext (R w, 1 + bits + (if parity = `None then 0 else 1), 1)
let char_parity_bad ?(bits = 8) ~parity w =
  match parity with `None -> K 0 | `Even -> Par (Ext (R w, 1, bits + 1)) | `Odd -> Op (Xor, Par (Ext (R w, 1, bits + 1)), K 1)

(* a bit time of [bt] cycles read at its middle (half = bt >> 1): the
   coder timing. The second phase is bt - half written as half + bt's
   low bit (the same value), so the schedule check's bounds (interval
   arithmetic: core_time) give it half's low bound, not bt's less half's
   high one *)
let half_rate bt half = rate (R half) (Op (Add, R half, Op (And, R bt, K 1)))

(* ---- exact times past the Put At window ----
   [after t d]: t := t + d (any d of 16 bits less [at_margin]), waiting
   until just before it, so that a [Put (p, item, Some t)] next is in
   its window (5..4098 cycles ahead) *)
let at_margin = 64

let after t d = [ Set (t, Op (Add, R t, d)); Set (t, Op (Sub, R t, K at_margin)); Wait ([], Some (At_t t, None)); Set (t, Op (Add, R t, K at_margin)) ]

(* ---- long stables: held entries chained (the cascade), each at most
   the counter's 4095 ticks of 16 cycles (exact) ---- *)

let held_max = 4095 * 16

(* [src] high for n cycles (now included): a chain of held entries *)
let stable_long ?b ?(f = fun a _ _ _ -> a) src n =
  if n <= held_max then entry ?b src ~mode:(Held (n - 1)) f
  else
    let first = entry ?b src ~mode:(Held (held_max - 1)) f in
    let rec go (e : cond) n = if n <= held_max then entry (Sentry e.k) ~mode:(Held (n - 1)) (fun a _ _ _ -> a) else go (entry (Sentry e.k) ~mode:(Held (held_max - 1)) (fun a _ _ _ -> a)) (n - held_max) in
    (* each stage after the first sees its source a cycle late (the filter) *)
    go first (n - held_max)

(* ---- a long silence counted in software: [ms]-cycle ticks ----
   A wait whose deadline is a tick: [tick c ~count ~limit ~over k] is the
   tick's block body: the count goes up, saturating past [limit]; at
   [limit] control goes to [over] (once: the count then stays past it
   until something resets it); else back to [k]. *)
let tick_body ~count ~limit ~over k =
  [ If (Op (Eq, R count, K limit), [ Set (count, K (limit + 1)); Goto over ], []);
    If (Op (Ne, R count, K (limit + 1)), [ Set (count, Op (Add, R count, K 1)) ], []);
    Goto k ]

(* ---- 32-bit times: long silences, timeouts and grids ----
   The core's times are 16 bits (mod 2^16); a protocol whose times reach
   past 2^15 cycles (Modbus at 19200 baud: 3.5 characters are 121874
   cycles) keeps a software clock of 32 bits, [hi:lo], [lo] the core's
   time: [sync] stamps (a cycle >= now, Core.Window) and carries a wrap
   into [hi]. A thread using the clock syncs at least every 2^15 cycles:
   its long waits ([wait_until]) are chunks of [chunk] cycles, each
   ending in a sync. *)
type t32 = { hi : reg; lo : reg }

let var32 name = { hi = var (name ^ "_hi") 16; lo = var (name ^ "_lo") 16 }

(* a host param over 16 bits: words [x] and [x#1] (Core.Host) *)
let param32 name = let lo = param name 16 in { lo; hi = param (Host.name name 1) 16 }

type clock = { c : t32; tmp : reg; rh : reg; rl : reg; t : reg }

let clock () = { c = var32 "clk"; tmp = var "clk_s" 16; rh = var "clk_rh" 16; rl = var "clk_rl" 16; t = var "clk_t" 16 }

let chunk = 30_000

(* the least time left a deadline is waited for (wait_until): the code
   from the clock's sync to the WAIT, at the package's most slots *)
let lead = 128

(* the clock from 0 at a stamp *)
let clock_start k = [ Stamp k.c.lo; Set (k.c.hi, K 0) ]

let sync k = [ Stamp k.tmp; If (Op (Ltu, R k.tmp, R k.c.lo), [ Set (k.c.hi, Op (Add, R k.c.hi, K 1)) ], []); Set (k.c.lo, R k.tmp) ]

(* the clock from a stamp at most 2^16 cycles after the 32-bit time [r]
   (a wait longer than 2^16 cycles with no sync, e.g. a Put waiting for
   its character's turn, whose time is known from a grid) *)
let sync_from k r = [ Stamp k.tmp; Set (k.c.hi, Op (Add, R r.hi, Op (Ltu, R k.tmp, R r.lo))); Set (k.c.lo, R k.tmp) ]

(* x := a + b; x may be a or b *)
let add32 k x a b = [ Set (k.tmp, Op (Add, R a.lo, R b.lo)); Set (x.hi, Op (Add, Op (Add, R a.hi, R b.hi), Op (Ltu, R k.tmp, R a.lo))); Set (x.lo, R k.tmp) ]

(* x := a + e, e a 16-bit expression *)
let add32e k x a e = [ Set (k.tmp, Op (Add, R a.lo, e)); Set (x.hi, Op (Add, R a.hi, Op (Ltu, R k.tmp, R a.lo))); Set (x.lo, R k.tmp) ]

let copy32 x a = [ Set (x.lo, R a.lo); Set (x.hi, R a.hi) ]
let set32 x v = [ Set (x.lo, K (v land 0xFFFF)); Set (x.hi, K ((v lsr 16) land 0xFFFF)) ]

(* [rh:rl] := a - b *)
let sub32 k a b = [ Set (k.rl, Op (Sub, R a.lo, R b.lo)); Set (k.rh, Op (Sub, Op (Sub, R a.hi, R b.hi), Op (Ltu, R a.lo, R b.lo))) ]

(* if a < b (unsigned 32) then [yes] else [no] *)
let if_lt32 a b yes no = If (Op (Ltu, R a.hi, R b.hi), yes, [ If (Op (Eq, R a.hi, R b.hi), [ If (Op (Ltu, R a.lo, R b.lo), yes, no) ], no) ])

(* x := min x a *)
let min32 x a = if_lt32 a x (copy32 x a) []

(* wait for [evs] (labels as Wait's: None goes on after) until the clock
   reaches [d]; then to [expired], the clock exactly [d] (the deadline is
   exact: At_t), or later if [d] had passed; with [~exact:false] the
   clock as synced after [d] (a few cycles past it: shorter code). Its
   blocks go into [c] at the current point. *)
let wait_until ?(exact = true) c k evs d ~expired =
  let top = gensym "wu" and near = gensym "wu_n" and near2 = gensym "wu_w" and fin = gensym "wu_t" and go = gensym "wu_go" in
  label c top;
  let past = (* already past: the clock as synced *) If (Op (Ne, Op (And, R k.rh, K 0x8000), K 0), [ Goto expired ], []) in
  let far = If (Op (Eq, R k.rh, K 0), [ If (Op (Ltu, R k.rl, K (chunk + 1)), [ Goto near ], []) ], []) in
  (* the deadline's T is the clock (a stamp) plus the time left (rl, at
     most a chunk on the near way, at least [lead]), so the schedule check
     bounds it (core_time: a stamp plus a bounded register): never a
     T the code may reach late. Exact: less than [lead] left is the
     deadline reached (the clock exactly d); not exact: the wait goes on
     to the clock plus [lead] (past d by less than it) *)
  if exact then (
    emit c (sync k @ sub32 k d k.c @ [ past; far; Set (k.t, Op (Add, R k.c.lo, K chunk)); Wait (evs, Some (At_t k.t, Some top)); Goto go ]);
    label c near;
    emit c [ If (Op (Ltu, R k.rl, K lead), [ Goto fin ], []); Set (k.t, Op (Add, R k.c.lo, R k.rl)); Wait (evs, Some (At_t k.t, Some fin)); Goto go ];
    label c fin;
    emit c (copy32 k.c d @ [ Goto expired ]))
  else (
    (* d reached: d - clock <= 0 *)
    emit c
      (sync k @ sub32 k d k.c
      @ [ past; If (Op (Eq, Op (Or, R k.rh, R k.rl), K 0), [ Goto expired ], []); far; Set (k.t, Op (Add, R k.c.lo, K chunk)); Goto near2 ]);
    label c near;
    emit c [ If (Op (Ltu, R k.rl, K lead), [ Set (k.t, Op (Add, R k.c.lo, K lead)) ], [ Set (k.t, Op (Add, R k.c.lo, R k.rl)) ]) ];
    label c near2;
    emit c [ Wait (evs, Some (At_t k.t, Some top)); Goto go ]);
  label c go

(* [at32 c k d]: k.t := a 16-bit T for a [Put (p, item, Some k.t)] at
   the 32-bit time [d]: exactly d when d is at least [at_lead] after
   the clock's sync here, else (d near or past) the sync plus [at_lead],
   as soon as an At can be met. Long waits are chunks to within 4000
   cycles of d (Window.at's 4098), the last one ending 2000 before it.
   Every T it gives is the sync's stamp plus a bounded register, or a
   WAIT's T plus a constant, so the schedule check follows it (core_time;
   was: the At at d's low word, a T no check can follow). Its blocks go
   into [c] at the current point; [~wait:true] also waits to the T
   (an exact deadline at d: Within d's 32-bit kin) *)
let at_lead = 256

let at32 ?(wait = false) c k d =
  let top = gensym "at" and near = gensym "at_n" and go = gensym "at_go" in
  label c top;
  emit c
    (sync k @ sub32 k d k.c
    @ [ If (Op (Ne, Op (And, R k.rh, K 0x8000), K 0), [ Set (k.t, Op (Add, R k.c.lo, K at_lead)); Goto go ], []);
        If (Op (Eq, R k.rh, K 0), [ If (Op (Ltu, R k.rl, K (chunk + 1)), [ Goto near ], []) ], []);
        Set (k.t, Op (Add, R k.c.lo, K chunk)); Wait ([], Some (At_t k.t, None)); Goto top ]);
  label c near;
  emit c
    [ If (Op (Ltu, R k.rl, K at_lead), [ Set (k.t, Op (Add, R k.c.lo, K at_lead)); Goto go ], []);
      If (Op (Ltu, R k.rl, K 4000), [ Set (k.t, Op (Add, R k.c.lo, R k.rl)); Goto go ], []);
      Set (k.t, Op (Add, R k.c.lo, Op (Sub, R k.rl, K 2000))); Wait ([], Some (At_t k.t, None)); Set (k.t, Op (Add, R k.t, K 2000)) ];
  label c go;
  if wait then emit c [ Wait ([], Some (At_t k.t, None)) ]

(* x := a - e, e a 16-bit expression *)
let sub32e k x a e = [ Set (k.tmp, Op (Sub, R a.lo, e)); Set (x.hi, Op (Sub, R a.hi, Op (Ltu, R a.lo, e))); Set (x.lo, R k.tmp) ]

(* x := 11 * the 16-bit e (a character of 11 bits), [two] a scratch *)
let times11 k x ~two e = [ Set (x.lo, e); Set (x.hi, K 0) ] @ add32 k x x x @ copy32 two x @ add32 k x x x @ add32 k x x x @ add32 k x x two @ add32e k x x e

(* x := the 32-bit time of [ts], a 16-bit time at most 2^16 cycles before the clock *)
let stamp32 k x ts = [ Set (x.hi, Op (Sub, R k.c.hi, Op (Ltu, R k.c.lo, ts))); Set (x.lo, ts) ]

(* x := a 16-bit expression, as 32 bits *)
let of16 x e = [ Set (x.lo, e); Set (x.hi, K 0) ]

(* x := x shifted left by n (1..15) *)
let shl32 x n = [ Set (x.hi, Op (Or, Op (Shl, R x.hi, K n), Op (Shr, R x.lo, K (16 - n)))); Set (x.lo, Op (Shl, R x.lo, K n)) ]

(* x := x shifted right by n (1..15) *)
let shr32 x n = [ Set (x.lo, Op (Or, Op (Shr, R x.lo, K n), Op (Shl, R x.hi, K (16 - n)))); Set (x.hi, Op (Shr, R x.hi, K n)) ]

(* x := m * e (e 16 bits), a loop counting m down in [cnt]; with
   [~most:n] (m at most n), n turns whatever m, each adding e while
   fewer than m are in (e masked: no branch), so the loop takes one
   time (the schedule check follows a known count, not one path per m) *)
let times ?most c k x ~cnt m e =
  let l = gensym "times" and l_ = gensym "times_" in
  emit c (set32 x 0 @ [ Set (cnt, match most with Some n -> K n | None -> m) ]);
  label c l;
  let e = match most with Some n -> Op (And, e, Op (Sub, K 0, Op (Ltu, Op (Sub, K n, m), R cnt))) | None -> e in
  emit c ([ If (Op (Eq, R cnt, K 0), [ Goto l_ ], []) ] @ add32e k x x e @ [ Set (cnt, Op (Sub, R cnt, K 1)); Goto l ]);
  label c l_
