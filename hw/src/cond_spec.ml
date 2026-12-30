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
   - Count_to n: mode 3, thr = n (out once n cycles of f are counted).
   - Held t past one entry's reach ([reach]: 4095 x 256 cycles), with the
     cascade (package token "cascade", cond.ml section 1): two counter
     entries over the same sources and LUT, L (held, thr B, tick u) right
     before H (held, thr A, ts 3: it counts L's wraps), H the cond's
     entry: out_H = f stable for (A x 2^12 - B) x u + 1 cycles. u is the
     smallest tick with ceil(t / u) <= 4095 x 2^12 ([pair_of]); exact when
     u divides t (u = 1 up to 16,773,120 cycles). Without the cascade, or
     past 4095 x 2^12 x 256, one entry, saturated (not exact). *)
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

(* one entry's longest held time *)
let reach = max_cnt * Cond.tick_unit ~tick 2

(* a cascade pair for Held t: (L's thr B, L's ts, H's thr A, exact) *)
let pair_of t =
  let rec pick ts =
    if ts > 2 then None
    else
      let u = Cond.tick_unit ~tick ts in
      let k = (t + u - 1) / u in
      let a = (k + (1 lsl cnt_bits) - 1) lsr cnt_bits in
      if a <= max_cnt then Some ((a lsl cnt_bits) - k, ts, a, k * u = t) else pick (ts + 1)
  in
  pick 0

let cascade = Chip_pkg.Pkg.has Chip_pkg.Pkg.current "cascade"

(* the cond takes a cascade pair (two entries) *)
let pair ?(cascade = cascade) = function Held t when cascade && t > reach -> pair_of t | _ -> None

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

  (* a cascade pair's entries (L, H) for Held t ([pair]) *)
  let pair_cfg ~lut t =
    match pair_of t with
    | None -> invalid_arg "Cond_spec.pair_cfg: past the pair's reach"
    | Some (b, ts, a, _) ->
        let c thr ts = { lut = of_int ~width:16 lut; mode = of_int ~width:2 1; thr = of_int ~width:cnt_bits thr; ts = of_int ~width:2 ts } in
        (c b ts, c a 3)

  (* the entry's level: a function of the state *)
  let out cfg s = mux cfg.mode [ s.f; s.f &: (s.cnt >=: cfg.thr); s.f; s.cnt >=: cfg.thr ]

  (* L this cycle, from the sources' values now *)
  let lut cfg s ~a ~b = mux (concat_lsb [ a; s.pa; b; s.pb ]) (bits_lsb cfg.lut)

  (* the counter's tick this cycle; [casc]: the entry has the cascade
     (cond.ml's casc e), ts 3 is this, the previous entry's [wrap] *)
  let tk_of ?casc cfg s =
    let tick = width s.pre in
    mux cfg.ts [ vdd; sel_bottom s.pre (tick / 2) ==:. -1; s.pre ==:. -1; (match casc with Some w -> w | None -> s.pre ==:. -1) ]

  (* the wrap the next entry counts on its ts 3: f, the tick, cnt all ones *)
  let wrap ?casc cfg s = s.f &: tk_of ?casc cfg s &: (s.cnt ==:. -1)

  (* one cycle: [a], [b] the sources now (b: gnd if none); [clr_fired],
     [clr_cnt] a CLR this cycle (the barrel's; a rise in this cycle is
     kept); [zero] a ctl write. The cascade: [casc] as in [tk_of]; [succ]
     the next entry has the cascade, and this is its ts = 3: then this
     entry restarts at its thr (a zeroing, and in held mode a break of f)
     and in held mode wraps instead of saturating *)
  let step ?f ?casc ?succ cfg s ~a ~b ~clr_fired ~clr_cnt ~tbase =
    let cnt_bits = width s.cnt and tick = width s.pre in
    let l = lut cfg s ~a ~b in
    let f' = match f with None -> l | Some f -> f l in
    let o = out cfg s in
    let zero_it = clr_cnt in
    let pre' = mux2 (zero_it |: ~:(s.f)) (zero tick) (s.pre +:. 1) in
    let tk = tk_of ?casc cfg s in
    let sc = match succ with Some x -> x | None -> gnd in
    let rv = mux2 sc cfg.thr (zero cnt_bits) in
    let all1 = s.cnt ==:. -1 in
    let inc = s.cnt +:. 1 in
    let ftk = s.f &: tk in
    let next =
      mux cfg.mode [ zero cnt_bits; mux2 s.f (mux2 ((all1 &: ~:sc) |: ~:tk) s.cnt inc) rv; mux2 ftk inc s.cnt; mux2 (ftk &: ~:all1) inc s.cnt ]
    in
    let rise = o &: ~:(s.out_prev) in
    {
      pa = a;
      pb = b;
      f = f';
      cnt = mux2 zero_it rv next;
      pre = pre';
      out_prev = o;
      fired = rise |: (s.fired &: ~:clr_fired);
      stamp = mux2 rise (uresize tbase (width s.stamp)) s.stamp;
    }
end
