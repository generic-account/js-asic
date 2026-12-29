(* Properties of [Cond] (the condition unit), on a small instance: 3
   entries (2 sources, 16-bit LUT), 2 pins, 2 soft flags, 2 pads, 3-bit
   counters with a 2-bit prescaler (tick select u = 1, 2, 4) and 4-bit
   stamps on entries 0-1, the full filter (N = 1..8) on
   entries 0-1; entry 2 has neither (plain, N = 1). All inputs are free (config, CLR, SFLG,
   pins, tbase, reads, at any time); [ok] must hold in every cycle after
   the first ([clear], the unit's reset, is held in cycle 0).

   A ghost written from cond.ml's spec (§1, §3) in its own terms: config as
   written by the bus, source values from the ghost's own sources (the pins,
   the ghost's flags, the ghost entries' outs: chaining is end to end, not
   per entry), a history of each entry's L over the last 8 cycles (with
   validity since reset), the filter as "flip when the last N L differ from
   f", the counter recurrence per mode, fired and stamp from the ghost's
   out and its previous value. [ok] says:
   1. level, lut (L), fired, flags and rdata equal the ghost's in every cycle: exact
      fire timing (rise of out, the cycle after), stickiness (cleared only
      by CLR, a rise in the CLR's cycle kept), stamp = tbase of the rise,
      the filter, the counter in all modes, chaining, soft flags.
   1b. Pads: pad_en, pad_o, pad_oe are the PAD-written entry's level
      (push-pull, or open drain: low or released) one cycle later.
   2. Held, declaratively: in held mode, at least thr cycles after the
      last ctl write or CLR of cnt, with tick select 0, out(t) =
      f(t-thr) & .. & f(t) (f's history kept here); with any tick u,
      out(t) = f(t) & (run(t) >= thr * u), run(t) the cycles before t
      since the last zeroing that f was 1 without a break (cond.ml
      section 1: the held time is exact, thr * u).
   3. Helpers for induction: the unit's f, cnt, out_prev, stamps, source
      prevs equal the ghost's, and its filter count equals the run of the
      last L's differing from f (< 8).
   Version 4, at the package's tokens (hw/pkg/pkg.ml; the default package
   has neither, so these are the version 3 props there):
   - cascade: the ghost's tick of entry 1 on ts 3 is entry 0's wrap, and
     entry 0 restarts at thr and wraps in held mode while entry 1's ts is
     3 (1); 2 holds where the old behaviour applies (entry 0: ts 3 never
     set on entry 1 since its last restart; entry 1: ts <> 3); 4 is the
     cascade, declaratively (below).
   - netf: lut (the nets) is f for a filtered entry with N > 1, else L
     (1). *)
open! Base
open Hardcaml
open Signal

let name = "cond_props"

let p =
  { Cond.entries = 3
  ; srcs = 2
  ; pins = 2
  ; flags = 2
  ; cnt_bits = 3
  ; cnt_entries = 2
  ; tick = 2
  ; stamp_entries = min 2 Chip_pkg.Pkg.current.cond_stamps (* the package's (hw/pkg/pkg.ml), scaled: 0 in the mux packages *)
  ; tb = 4
  ; filt_bits = 3
  ; filt_entries = min 2 Chip_pkg.Pkg.current.cond_filters
  ; pads = 2
  ; ext = 2 (* sources 40, 41 (the chip's room thresholds), free inputs here *)
  ; silicon = false
  ; cascade = Chip_pkg.Pkg.has Chip_pkg.Pkg.current "cascade"
  ; netf = Chip_pkg.Pkg.has Chip_pkg.Pkg.current "netf"
  }
;;

module U = Cond.Make (struct
    let p = p
  end)

module I = struct
  type 'a t =
    { clock : 'a
    ; clear : 'a
    ; pin_s : 'a [@bits p.pins]
    ; tbase : 'a [@bits p.tb]
    ; wr : 'a
    ; op : 'a [@bits 2]
    ; k : 'a [@bits 3]
    ; fld : 'a [@bits 3]
    ; wd : 'a [@bits 16]
    ; rsel : 'a [@bits 3]
    ; rcnt : 'a
    ; ext : 'a [@bits p.ext]
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t = { ok : 'a } [@@deriving hardcaml]
end

type casc_g =
  { f : Signal.t
  ; gmode : Signal.t
  ; gts : Signal.t
  ; gthr : Signal.t
  ; cnt : Signal.t
  ; out : Signal.t
  ; run8 : Signal.t
  ; thr_at : Signal.t
  ; c3all : Signal.t
  }

let all l = List.fold l ~init:vdd ~f:( &: )
let ( ==> ) a b = ~:a |: b
let depth = 8

let create (i : _ I.t) : _ O.t =
  let o, st, pcfg =
    U.build
      { U.I.clock = i.clock
      ; reset = i.clear
      ; pin_s = i.pin_s
      ; tbase = i.tbase
      ; wr = i.wr
      ; op = i.op
      ; k = i.k
      ; fld = i.fld
      ; wd = i.wd
      ; wd_q = zero 16
      ; rsel = i.rsel
      ; rcnt = i.rcnt
      ; ext = i.ext
      }
  in
  let spec = Reg_spec.create ~clock:i.clock ~reset:i.clear () in
  let r ?enable x = reg spec ?enable x in
  let ne = p.entries
  and cb = p.cnt_bits in
  let maxc = (1 lsl cb) - 1 in
  let wr_op k = i.wr &: (i.op ==:. k) in
  let w_cfg = wr_op Cond.op_cfg
  and w_clr = wr_op Cond.op_clr
  and w_sflg = wr_op Cond.op_sflg in
  let cfgw e f = w_cfg &: (i.k ==:. e) &: (i.fld ==:. f) in
  let wd = i.wd in
  let wb k = bit wd k in
  (* ghost flags *)
  let gflags =
    List.init p.flags ~f:(fun j ->
      let fl = wire 1 in
      fl <== r (mux2 w_sflg (wb j |: (fl &: ~:(wb (8 + j)))) fl);
      fl)
  in
  let gouts = List.init ne ~f:(fun _ -> wire 1) in
  (* the cascade (cascade): entry e's ts is 3 (it counts e - 1's wraps),
     entry e's wrap pulse (its tick with cnt at all ones) *)
  let gc3 = Array.init ne ~f:(fun _ -> wire 1) in
  let gwrap = Array.init ne ~f:(fun _ -> wire 1) in
  let source s =
    (* the spec's source map, as a case per number *)
    let cases =
      List.init 64 ~f:(fun n ->
        let v =
          if n < 24
          then if n < p.pins then bit i.pin_s n else gnd
          else if n < 32
          then if n - 24 < ne then List.nth_exn gouts (n - 24) else gnd
          else if n < 40 && n - 32 < p.flags
          then List.nth_exn gflags (n - 32)
          else if n >= 40 && n < 48 && n - 40 < p.ext
          then bit i.ext (n - 40)
          else gnd
        in
        (s ==:. n) &: v)
    in
    List.fold cases ~init:gnd ~f:( |: )
  in
  let checks = ref [] in
  let check c = checks := c :: !checks in
  let gentry e =
    let has_cnt = e < p.cnt_entries
    and has_stamp = e < p.stamp_entries in
    let ust = List.nth_exn st e in
    (* config as written *)
    let has_filt = e < p.filt_entries in
    let gsrc = r ~enable:(cfgw e Cond.f_src) (select wd 11 0) in
    let gsel = [ select gsrc 5 0; select gsrc 11 6 ] in
    let glut = r ~enable:(cfgw e Cond.f_lut) wd in
    let gmode = if has_cnt then r ~enable:(cfgw e Cond.f_ctl) (select wd 1 0) else zero 2 in
    let gn =
      if has_filt then uresize (r ~enable:(cfgw e Cond.f_ctl) (select wd 4 2)) 4 +:. 1 else of_int ~width:4 1
    in
    let gthr = if has_cnt then r ~enable:(cfgw e Cond.f_thr) (sel_bottom wd cb) else zero cb in
    let gts = if has_cnt then r ~enable:(cfgw e Cond.f_ctl) (select wd 6 5) else zero 2 in
    (* helpers: the unit's config is the ghost's *)
    check (ust.src_cfg ==: gsrc);
    check (ust.lut_cfg ==: glut);
    if has_filt then check (uresize ust.nm1_cfg 4 +:. 1 ==: gn);
    if has_cnt then check (ust.mode_cfg ==: gmode &: (ust.thr_cfg ==: gthr) &: (ust.ts_cfg ==: gts));
    (* a, a', b, b' *)
    let vals =
      List.mapi gsel ~f:(fun j s ->
        let v = source s in
        let pv = r v in
        check (List.nth_exn ust.pv j ==: pv);
        v, pv)
    in
    let a, a' = List.nth_exn vals 0
    and b, b' = List.nth_exn vals 1 in
    (* L as a sum of minterms of the table *)
    let l =
      List.fold (List.init 16 ~f:Fn.id) ~init:gnd ~f:(fun acc n ->
        let lit k x = if (n lsr k) land 1 = 1 then x else ~:x in
        acc |: (bit glut n &: lit 0 a &: lit 1 a' &: lit 2 b &: lit 3 b'))
    in
    (* L history: hist.(k) = L(t-1-k), valid.(k) = that cycle was after reset *)
    let hist = Array.init depth ~f:(fun _ -> wire 1) in
    let valid = Array.init depth ~f:(fun _ -> wire 1) in
    Array.iteri hist ~f:(fun k h -> h <== r (if k = 0 then l else hist.(k - 1)));
    Array.iteri valid ~f:(fun k v -> v <== r (if k = 0 then vdd else valid.(k - 1)));
    Array.iteri valid ~f:(fun k v -> if k > 0 then check (v ==> valid.(k - 1)));
    (* filter *)
    let f = wire 1 in
    let differs k = valid.(k) &: (hist.(k) ^: f) in
    let window_ok =
      (* all of L(t-N+1) .. L(t-1) differ from f *)
      all (List.init depth ~f:(fun k -> (gn >:. k + 1) ==> differs k))
    in
    let flip = (l ^: f) &: window_ok in
    f <== r (mux2 flip l f);
    check (ust.f ==: f);
    (* the filter's count is the run of L's differing from f *)
    let run =
      List.fold (List.rev (List.init depth ~f:Fn.id)) ~init:(zero 4) ~f:(fun acc k ->
        mux2 (differs k) (acc +:. 1) (zero 4))
    in
    check (run <:. depth);
    if has_filt then check (uresize ust.cf 4 ==: run);
    (* counter *)
    let cnt = wire cb in
    let zero_it = (w_clr &: wb (8 + e)) |: cfgw e Cond.f_ctl in
    (* the tick: u = 1, 2, 4 (ts 0, 1, 2-3); the u-th cycle of each u of
       f's run since its start (gpre: that run mod 4) *)
    let gpre = wire 2 in
    gpre <== r (mux2 (zero_it |: ~:f) (zero 2) (gpre +:. 1));
    if has_cnt then check (ust.pre ==: gpre);
    let casc = U.casc e in
    let succ = e + 1 < ne && U.casc (e + 1) in
    gc3.(e) <== (if casc then gts ==:. 3 else gnd);
    let sc = if succ then gc3.(e + 1) else gnd in
    let tk =
      if casc
      then
        (gts ==:. 0)
        |: ((gts ==:. 1) &: bit gpre 0)
        |: ((gts ==:. 2) &: (gpre ==:. 3))
        |: ((gts ==:. 3) &: gwrap.(e - 1))
      else (gts ==:. 0) |: ((gts ==:. 1) &: bit gpre 0) |: ((gts >=:. 2) &: (gpre ==:. 3))
    in
    (* with a cascaded successor (sc): cnt restarts at thr, held wraps *)
    let rv = mux2 sc gthr (zero cb) in
    let f_c = uresize (f &: tk) cb in
    let sat x = mux2 (x >:. maxc) (of_int ~width:(cb + 1) maxc) x in
    let wide x = uresize x (cb + 1) in
    let next =
      mux
        gmode
        [ zero cb
        ; mux2
            f
            (mux2 sc (cnt +: uresize tk cb) (sel_bottom (sat (wide cnt +: uresize tk (cb + 1))) cb))
            rv
        ; cnt +: f_c
        ; sel_bottom (sat (wide cnt +: wide f_c)) cb
        ]
    in
    cnt <== r (mux2 zero_it rv next);
    gwrap.(e) <== (if has_cnt then f &: tk &: (cnt ==:. maxc) else gnd);
    (* restarts: since the last one, was sc 0 in every cycle (old
       behaviour) / 1 in every cycle *)
    let restart = zero_it |: ~:f in
    let c3seen = wire 1 in
    c3seen <== r (mux2 restart sc (c3seen |: sc));
    let c3all = wire 1 in
    c3all <== r (mux2 restart sc (c3all &: sc));
    let old = (if succ then ~:c3seen else vdd) &: if casc then gts <>:. 3 else vdd in
    if has_cnt then check (ust.cnt ==: cnt);
    let ge = cnt >=: gthr in
    let out =
      if has_cnt
      then
        (gmode ==:. Cond.m_plain &: f)
        |: (gmode ==:. Cond.m_held &: f &: ge)
        |: (gmode ==:. Cond.m_count &: f)
        |: (gmode ==:. Cond.m_count_to &: ge)
      else f
    in
    List.nth_exn gouts e <== out;
    (* 2. held, declaratively: f's history and the age of the setting *)
    if has_cnt
    then (
      let fh = Array.init maxc ~f:(fun _ -> wire 1) in
      Array.iteri fh ~f:(fun k h -> h <== r (if k = 0 then f else fh.(k - 1)));
      let changed = zero_it in
      let age = wire 4 in
      age <== r (mux2 changed (zero 4) (mux2 (age ==:. 15) age (age +:. 1)));
      let held_all =
        all (List.init maxc ~f:(fun k -> (gthr >:. k) ==> fh.(k))) &: f
      in
      check ((old &: (gmode ==:. Cond.m_held) &: (gts ==:. 0) &: (age >=: uresize gthr 4)) ==> (out ==: held_all));
      (* any tick: f's unbroken run since the last zeroing (saturating at
         63 > max thr * u = 28), the held time exact *)
      let run = wire 6 in
      run <== r (mux2 (zero_it |: ~:f) (zero 6) (mux2 (run ==:. 63) run (run +:. 1)));
      let thr_u = mux gts [ uresize gthr 6; uresize (gthr @: gnd) 6; uresize (gthr @: zero 2) 6; uresize (gthr @: zero 2) 6 ] in
      check ((old &: (gmode ==:. Cond.m_held)) ==> (out ==: (f &: (run >=: thr_u))));
      (* helpers: the prescaler is the run mod 4; in held mode cnt is
         min(run / u, max) *)
      check ((run <>:. 63) ==> (gpre ==: sel_bottom run 2));
      let run_u = mux gts [ run; srl run 1; srl run 2; srl run 2 ] in
      check ((old &: (gmode ==:. Cond.m_held)) ==> (uresize cnt 6 ==: mux2 (run_u >:. maxc) (of_int ~width:6 maxc) run_u));
      (* helper: in held mode cnt is f's run since the last zeroing *)
      let hrun =
        List.fold (List.rev (List.init maxc ~f:Fn.id)) ~init:(zero cb) ~f:(fun acc k ->
          mux2 (fh.(k) &: (age >:. k)) (acc +:. 1) (zero cb))
      in
      check ((old &: (gmode ==:. Cond.m_held) &: (gts ==:. 0)) ==> (cnt ==: hrun)));
    (* fired, stamp *)
    let out_prev = r out in
    check (ust.out_prev ==: out_prev);
    let rise = out &: ~:out_prev in
    let fired = wire 1 in
    fired <== r (rise |: (fired &: ~:(w_clr &: wb e)));
    let stamp = r ~enable:rise i.tbase in
    if has_stamp then check (ust.stamp ==: stamp);
    let rd =
      mux2
        i.rcnt
        (if has_cnt then uresize cnt 16 else zero 16)
        (if has_stamp then uresize stamp 16 else zero 16)
    in
    (* the nets (netf): a filtered entry's f when N > 1, else L *)
    let net = if p.netf && has_filt then mux2 (gn >:. 1) f l else l in
    (* for the cascade property: an unbroken run since the restart (8
       bits, saturating), thr at the restart, sc in every cycle since *)
    let run8 = wire 8 in
    run8 <== r (mux2 restart (zero 8) (mux2 (run8 ==:. 255) run8 (run8 +:. 1)));
    let thr_at = r ~enable:restart gthr in
    let casc_g = { f; gmode; gts; gthr; cnt; out; run8; thr_at; c3all } in
    ((fired, net), rd), casc_g
  in
  let ge = List.init ne ~f:gentry in
  (* 4. The cascade, declaratively: entry e (ts 3) and e - 1 both held,
     the same unbroken run (since the same restart) and e's ts 3 in every
     cycle of it: e - 1 counts from its thr at the restart, N = thr_at +
     run / u (u: e - 1's tick), e - 1's cnt is N mod 2^C, e's is the
     number of e - 1's wraps, N / 2^C (saturating), and e's out is f &
     (N >= thr * 2^C): held exactly (thr * 2^C - thr_at) * u. *)
  List.iteri ge ~f:(fun e (_, hi) ->
    if U.casc e
    then (
      let _, lo = List.nth_exn ge (e - 1) in
      let run_u = mux lo.gts [ lo.run8; srl lo.run8 1; srl lo.run8 2; srl lo.run8 2 ] in
      let n = uresize lo.thr_at 9 +: uresize run_u 9 in
      let wraps = srl n cb in
      let ante =
        (lo.gmode ==:. Cond.m_held)
        &: (hi.gmode ==:. Cond.m_held)
        &: (hi.gts ==:. 3)
        &: lo.c3all
        &: (lo.run8 ==: hi.run8)
        &: (lo.run8 <>:. 255)
      in
      check (ante ==> (lo.cnt ==: sel_bottom n cb));
      check (ante ==> (uresize hi.cnt 9 ==: mux2 (wraps >:. maxc) (of_int ~width:9 maxc) wraps));
      check (ante ==> (hi.out ==: (hi.f &: (n >=: uresize (hi.gthr @: zero cb) 9))))));
  let ge = List.map ge ~f:fst in
  check (o.level ==: concat_lsb gouts);
  check (o.fired ==: concat_lsb (List.map ge ~f:(fun ((f, _), _) -> f)));
  check (o.lut ==: concat_lsb (List.map ge ~f:(fun ((_, l), _) -> l)));
  check (o.flags ==: concat_lsb gflags);
  let grd =
    List.foldi ge ~init:(zero 16) ~f:(fun e acc (_, rd) -> mux2 (i.rsel ==:. e) rd acc)
  in
  check (o.rdata ==: grd);
  (* pads: the written entry's level, a cycle later *)
  List.iter (List.init p.pads ~f:Fn.id) ~f:(fun d ->
    let en_w = wr_op Cond.op_pad &: (select wd 4 0 ==:. d) in
    let ent = r ~enable:en_w (select wd 7 5)
    and en = r ~enable:en_w (wb 8)
    and od = r ~enable:en_w (wb 9) in
    check (List.nth_exn pcfg d ==: (od @: en @: ent));
    let lv = List.foldi gouts ~init:gnd ~f:(fun e acc x -> acc |: ((ent ==:. e) &: x)) in
    let gpo = r (mux2 od gnd lv)
    and gpoe = r (mux2 od (~:lv) vdd)
    and gpen = r en in
    check (bit o.pad_o d ==: gpo);
    check (bit o.pad_oe d ==: gpoe);
    check (bit o.pad_en d ==: gpen));
  { ok = all !checks }
;;
