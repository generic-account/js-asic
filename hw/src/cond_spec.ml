(* A condition entry's contract (hw/src/cond.ml sections 1-2) as a pure
   step: the one executable definition of what a core condition (core.ml
   [cond]) is, cycle by cycle. A functor over Hardcaml.Comb.S, no OCaml
   control flow on values (the interpreter: Bits; a ghost: Signal).

   An entry: 2 sources a, b and their previous values a', b' through a
   16-bit LUT (L = lut[{b', b, a', a}]), the filter f (N = 1: f(t+1) =
   L(t); core conds have no filter), then the mode with the counter and
   its tick (cond.ml: plain, held, count, count-to), out, fired (sticky
   rise), the stamp (tbase of the cycle out rose). [out] and [fired] are
   functions of the state (out of a chained entry is seen in the same
   cycle, as cond.ml's). The chip's sizes: a 12-bit counter, an 8-bit
   prescaler (tick 1, 16, 256); [reset_n] gives other sizes (the step
   takes them from the widths: the counter is thr's, the prescaler pre's,
   the stamp its own): the proofs' ghost (hw/src/cond_props.ml) is this
   step at a small instance, proved against the RTL by make formal.
   The RTL's N-cycle filter (some packages; not in the core) is not here:
   [step]'s [?f] takes the filter's output in place of L (N = 1).

   [of_mode] is the one mapping from a core mode to the entry's fields:
   - Plain: mode 0.
   - Held t: out = f stable for t + 1 cycles (f high now and in the t
     cycles before: "t cycles high before it is"), thr = t / u with the
     smallest tick u (1, 16, 256) that fits 12 bits; t not a multiple of
     u rounds up (the entry is then late by up to u - 1 cycles: [exact]).
   - Count: mode 2 (out = f; the counter counts f's cycles).
   - Count_to n: mode 3, thr = n (out once n cycles of f are counted). *)
(* a core condition's mode (core.ml's [cmode] is this type) *)
type cmode = Plain | Held of int (* cycles high before it is *) | Count (* rises counted *) | Count_to of int

let cnt_bits = 12
let tick = 8
let max_cnt = (1 lsl cnt_bits) - 1

(* (mode, thr, ts, exact) *)
let of_mode = function
  | Plain -> (0, 0, 0, true)
  | Count -> (2, 0, 0, true)
  | Count_to n -> (3, min n max_cnt, 0, n <= max_cnt)
  | Held t ->
      let rec pick ts =
        let u = Cond.tick_unit ~tick ts in
        let thr = (t + u - 1) / u in
        if thr <= max_cnt || ts = 2 then (1, min thr max_cnt, ts, thr * u = t) else pick (ts + 1)
      in
      pick 0

module Make (C : Hardcaml.Comb.S) = struct
  open C

  type cfg = { lut : t; (* 16 *) mode : t; (* 2 *) thr : t; (* 12 *) ts : t (* 2 *) }

  type state = {
    pa : t; pb : t; (* the sources' previous values *)
    f : t;
    cnt : t; (* 12 *)
    pre : t; (* 8 *)
    out_prev : t;
    fired : t;
    stamp : t; (* 16 *)
  }

  let reset_n ~cnt_bits ~tick ~tb = { pa = gnd; pb = gnd; f = gnd; cnt = zero cnt_bits; pre = zero tick; out_prev = gnd; fired = gnd; stamp = zero tb }
  let reset = reset_n ~cnt_bits ~tick ~tb:16

  (* field by field (a ghost's registers) *)
  let map2 g (a : state) (b : state) : state =
    { pa = g a.pa b.pa; pb = g a.pb b.pb; f = g a.f b.f; cnt = g a.cnt b.cnt; pre = g a.pre b.pre; out_prev = g a.out_prev b.out_prev; fired = g a.fired b.fired; stamp = g a.stamp b.stamp }

  let map g a = map2 (fun x _ -> g x) a a

  let cfg_of ~lut mode =
    let mode, thr, ts, _ = of_mode mode in
    { lut = of_int ~width:16 lut; mode = of_int ~width:2 mode; thr = of_int ~width:cnt_bits thr; ts = of_int ~width:2 ts }

  (* the entry's level: a function of the state *)
  let out cfg s = mux cfg.mode [ s.f; s.f &: (s.cnt >=: cfg.thr); s.f; s.cnt >=: cfg.thr ]

  (* L this cycle, from the sources' values now *)
  let lut cfg s ~a ~b = mux (concat_lsb [ a; s.pa; b; s.pb ]) (bits_lsb cfg.lut)

  (* one cycle: [a], [b] the sources now (b: gnd if none); [clr_fired],
     [clr_cnt] a CLR this cycle (the barrel's; a rise in this cycle is
     kept); [zero] a ctl write *)
  let step ?f cfg s ~a ~b ~clr_fired ~clr_cnt ~tbase =
    let cnt_bits = width s.cnt and tick = width s.pre in
    let l = lut cfg s ~a ~b in
    let f' = match f with None -> l | Some f -> f l in
    let o = out cfg s in
    let zero_it = clr_cnt in
    let pre' = mux2 (zero_it |: ~:(s.f)) (zero tick) (s.pre +:. 1) in
    let tk = mux cfg.ts [ vdd; sel_bottom s.pre (tick / 2) ==:. -1; s.pre ==:. -1; s.pre ==:. -1 ] in
    let all1 = s.cnt ==:. -1 in
    let inc = s.cnt +:. 1 in
    let ftk = s.f &: tk in
    let next =
      mux cfg.mode [ zero cnt_bits; mux2 s.f (mux2 (all1 |: ~:tk) s.cnt inc) (zero cnt_bits); mux2 ftk inc s.cnt; mux2 (ftk &: ~:all1) inc s.cnt ]
    in
    let rise = o &: ~:(s.out_prev) in
    {
      pa = a;
      pb = b;
      f = f';
      cnt = mux2 zero_it (zero cnt_bits) next;
      pre = pre';
      out_prev = o;
      fired = rise |: (s.fired &: ~:clr_fired);
      stamp = mux2 rise (uresize tbase (width s.stamp)) s.stamp;
    }
end
