(* Properties of [Cond] (the condition unit), on a small instance: 3
   entries (2 sources, 16-bit LUT), 2 pins, 2 soft flags, 2 pads, 3-bit
   counters with a 2-bit prescaler (tick select u = 1, 2, 4) and 4-bit
   stamps on entries 0-1, the full filter (N = 1..8) on
   entries 0-1; entry 2 has neither (plain, N = 1). All inputs are free (config, CLR, SFLG,
   pins, tbase, reads, at any time); [ok] must hold in every cycle after
   the first ([clear], the unit's reset, is held in cycle 0).

   The ghost is the entry's contract itself, hw/src/cond_spec.ml
   (Cond_spec.Make (Signal) at this size: L, the counter and its tick in
   every mode, out, fired, the stamp), stepped per entry on the ghost's
   own sources. Hand-written here only what the spec does not define:
   the bus (config as written, CLR, SFLG and the soft flags), the source
   map (pins, flags, the entries' outs: chaining end to end), the RTL's
   N-cycle filter (f flips when the last N L differ from it; a history of
   L over 8 cycles, fed to the spec's step as its f), rdata and the pads.
   [ok] says:
   1. level, lut (L), fired, flags and rdata equal the ghost's in every
      cycle (exact fire timing, stickiness, stamp, filter, counter,
      chaining, soft flags).
   1b. Pads: pad_en, pad_o, pad_oe are the PAD-written entry's level
      (push-pull, or open drain: low or released) one cycle later.
   2. Held, declaratively (a check of the spec's recurrence, not a
      definition): in held mode, at least thr cycles after the last ctl
      write or CLR of cnt, with tick select 0, out(t) = f(t-thr) & .. &
      f(t); with any tick u, out(t) = f(t) & (run(t) >= thr * u), run(t)
      the cycles before t since the last zeroing that f was 1 without a
      break (cond.ml section 1: the held time is exact, thr * u).
   3. Helpers for induction: the unit's f, cnt, out_prev, stamps, source
      prevs equal the ghost's, and its filter count equals the run of the
      last L's differing from f (< 8).
   With the package's cascade (hw/pkg/pkg.ml; the default package has
   none, so these are the props without it there): the ghost's entry 1
   ticks on entry 0's wrap at ts 3, and entry 0 restarts at thr and wraps
   in held mode while entry 1's ts is 3 (the spec's [casc] / [succ]: 1);
   2 holds where the plain behaviour applies (entry 0: ts 3 never set on
   entry 1 since its last restart; entry 1: ts <> 3);
   4. the cascade, declaratively (below): entry e (ts 3) after e - 1, both
      held over the same unbroken run, is held exactly (thr_e x 2^C -
      thr_(e-1)) x u. *)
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
  ; silicon = false
  ; cascade = Chip_pkg.Pkg.has Chip_pkg.Pkg.current "cascade"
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
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t = { ok : 'a } [@@deriving hardcaml]
end

module CS = Cond_spec.Make (Signal)

(* what property 4 reads of an entry's ghost *)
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
  (* the cascade: entry e's ts is 3 (it counts e - 1's wraps), entry e's
     wrap (Cond_spec.wrap) *)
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
    (* the ghost: the entry's contract (hw/src/cond_spec.ml) at this size *)
    let cfg = { CS.lut = glut; mode = gmode; thr = gthr; ts = gts } in
    let reset = CS.reset_n ~cnt_bits:cb ~tick:p.tick ~tb:p.tb in
    let gs = CS.map (fun x -> wire (width x)) reset in
    let a = source (List.nth_exn gsel 0)
    and b = source (List.nth_exn gsel 1) in
    check (List.nth_exn ust.pv 0 ==: gs.pa);
    check (List.nth_exn ust.pv 1 ==: gs.pb);
    let l = CS.lut cfg gs ~a ~b in
    (* the filter (not in the spec: the RTL's, some packages): f flips to
       L when the last N L differ from it. L history: hist.(k) = L(t-1-k),
       valid.(k) = that cycle was after reset *)
    let f = gs.f in
    let hist = Array.init depth ~f:(fun _ -> wire 1) in
    let valid = Array.init depth ~f:(fun _ -> wire 1) in
    Array.iteri hist ~f:(fun k h -> h <== r (if k = 0 then l else hist.(k - 1)));
    Array.iteri valid ~f:(fun k v -> v <== r (if k = 0 then vdd else valid.(k - 1)));
    Array.iteri valid ~f:(fun k v -> if k > 0 then check (v ==> valid.(k - 1)));
    let differs k = valid.(k) &: (hist.(k) ^: f) in
    let window_ok =
      (* all of L(t-N+1) .. L(t-1) differ from f *)
      all (List.init depth ~f:(fun k -> (gn >:. k + 1) ==> differs k))
    in
    let flip = (l ^: f) &: window_ok in
    let zero_it = (w_clr &: wb (8 + e)) |: cfgw e Cond.f_ctl in
    let casc = U.casc e in
    let succ = e + 1 < ne && U.casc (e + 1) in
    gc3.(e) <== (if casc then gts ==:. 3 else gnd);
    let sc = if succ then gc3.(e + 1) else gnd in
    let casc_in = if casc then Some gwrap.(e - 1) else None
    and succ_in = if succ then Some sc else None in
    gwrap.(e) <== (if has_cnt then CS.wrap ?casc:casc_in cfg gs else gnd);
    let next =
      CS.step
        ~f:(fun _ -> mux2 flip l f)
        ?casc:casc_in
        ?succ:succ_in
        cfg
        gs
        ~a
        ~b
        ~clr_fired:(w_clr &: wb e)
        ~clr_cnt:zero_it
        ~tbase:i.tbase
    in
    ignore (CS.map2 (fun x n -> x <== r n; x) gs next : CS.state);
    check (ust.f ==: f);
    (* the filter's count is the run of L's differing from f *)
    let run =
      List.fold (List.rev (List.init depth ~f:Fn.id)) ~init:(zero 4) ~f:(fun acc k ->
        mux2 (differs k) (acc +:. 1) (zero 4))
    in
    check (run <:. depth);
    if has_filt then check (uresize ust.cf 4 ==: run);
    let cnt = gs.cnt
    and gpre = gs.pre in
    if has_cnt then check (ust.pre ==: gpre);
    if has_cnt then check (ust.cnt ==: cnt);
    let out = CS.out cfg gs in
    List.nth_exn gouts e <== out;
    (* restarts: since the last one, was sc 0 in every cycle (the plain
       behaviour) / 1 in every cycle *)
    let restart = zero_it |: ~:f in
    let c3seen = wire 1 in
    c3seen <== r (mux2 restart sc (c3seen |: sc));
    let c3all = wire 1 in
    c3all <== r (mux2 restart sc (c3all &: sc));
    let old = (if succ then ~:c3seen else vdd) &: if casc then gts <>:. 3 else vdd in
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
    check (ust.out_prev ==: gs.out_prev);
    let fired = gs.fired
    and stamp = gs.stamp in
    if has_stamp then check (ust.stamp ==: stamp);
    let rd =
      mux2
        i.rcnt
        (if has_cnt then uresize cnt 16 else zero 16)
        (if has_stamp then uresize stamp 16 else zero 16)
    in
    (* for property 4: an unbroken run since the restart (8 bits,
       saturating), thr at the restart, sc in every cycle since *)
    let run8 = wire 8 in
    run8 <== r (mux2 restart (zero 8) (mux2 (run8 ==:. 255) run8 (run8 +:. 1)));
    let thr_at = r ~enable:restart gthr in
    ((fired, l), rd), { f; gmode; gts; gthr; cnt; out; run8; thr_at; c3all }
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
