(* The chip-wide condition unit of the barrel chip: 8 entries of small,
   user-programmable glue logic over the synchronised pins, the 8 chip-wide
   soft flags and each other's outputs. It replaces bchip.ml's 4 nets
   (docs/studies/council-1.md: minimalist M7, maximalist §3 #1, hawk §3 #3).
   Interface version [version]; bump with any change to the bus, the
   fields or the timing below.

   ==== 1. What an entry is ====

     2 sources a, b (select) and their previous values a', b' --> 16-bit
     LUT --> L
     L --> filter (N cycles) --> f --> mode (plain / held / count / count-to,
     with the counter cnt and threshold thr) --> out
     out --> level (event source, net, pad), fired (sticky rise), stamp

   Sources (6-bit select each):
     0..23   pin_s[s]: the pad, synchronised by the chip (2 flops); absent
             pins (s >= pins) read 0
     24..31  out of entry s - 24 (itself included; absent entries read 0)
     32..39  soft flag s - 32
     40..47  external flag s - 40 (ext; version 5: bchip's room
             thresholds, the thresh token, Bchan's thr j at 40 + j);
             absent ones read 0
     48..63  0
   a' (b') is the selected value in the previous cycle (the source's own
   flop: after a select change, the old source's value; after reset, 0).
   LUT: L(t) = lut[{b'(t), b(t), a'(t), a(t)}] (bit 0 = a). Any function of
   two inputs and their edges: rise a = a & ~a', fall, either, levels, and
   two-input edges qualified by levels, e.g.
     I2C START (fall SDA while SCL high): a = SDA, b = SCL: ~a & a' & b
     quadrature up step: a = A, b = B: a Gray step from (a', b') to (a, b).
   Conditions over 3 or more inputs chain (an entry reads another's out),
   one cycle per hop. (Measured alternative: 4 selected slots with
   qualifiers, +21k um2 for 8 entries; docs/studies/cond-unit.md.)

   Filter (entries < filt_entries; others N = 1), N = 1..8 cycles (ctl
   field nf = N - 1): f flips to L once L has
   differed from f for N consecutive cycles:
     f(t+1) = L(t)  if L(t-N+1) .. L(t) all differ from f(t) (and all are
                    after reset)
     f(t+1) = f(t)  otherwise.
   N = 1 is a plain register: f(t+1) = L(t). A filter longer than 1 drops
   pulses shorter than N, so filter levels (a pin, a LUT of levels) in one
   entry and take edges of its out in the next (I2C: 50 ns = N 3).

   Modes (ctl field mode; entries without a counter: always plain):
     0 plain     out = f; cnt = 0
     1 held      out = f & (cnt >= thr); cnt(t+1) = f(t) ? min(cnt+tk, max) : 0
                 so (u = 1) out(t) = f(t-thr) & .. & f(t): "f stable for
                 thr+1 cycles"; with a tick u, "f stable for thr*u + 1
                 cycles", exactly (below)
     2 count     out = f; cnt(t+1) = cnt(t) + (f(t) & tk(t)) (mod 2^C):
                 counts the cycles f is 1 (with an edge-qualified L, the
                 edges; u = 1)
     3 count-to  out = (cnt >= thr); cnt(t+1) = min(cnt(t) + (f(t) & tk(t)), max):
                 "thr edges seen", stays until a CLR of the counter
   max = 2^C - 1, C = counter bits. A ctl write (mode, N, tick) zeroes cnt
   and pre; a thr write keeps them.

   Tick select (counter entries, tick > 0; ctl field ts): the counter
   counts every u-th cycle of a run of f, u = 1 (ts 0), 2^(tick/2) (ts 1)
   or 2^tick (ts 2, 3): on the chip (tick 8) 1, 16 or 256, as a port's x8
   (tport.ml). A tap of the chip's time base would leave a held time
   short by up to u - 1 cycles (the run starts anywhere in a tick), so
   each counter entry has its own prescaler, restarted as f's run starts:
     pre(t+1) = (~f(t) | zero(t)) ? 0 : pre(t) + 1 (mod 2^tick)
     tk(t) = 1 (ts 0); pre(t)[tick/2-1:0] all ones (ts 1); pre(t) all
             ones (ts 2, 3)
   (zero: a ctl write of the entry or a CLR of its cnt). So, run(t) = the
   cycles before t since the last zero in which f was 1 without a break
   (0 if f(t-1) = 0), cnt(t) = min(run(t) / u, max) in held mode, and
     held: out(t) = f(t) & (run(t) >= thr * u)
   exactly: f stable for thr*u + 1 cycles (cond_props, 2). Held up to
   4095 x 256 = 1,048,320 cycles (17.5 ms at 60 MHz) in one entry. In the
   count modes a tick u > 1 counts each u cycles of a run of f (an edge
   L, 1-cycle runs, then counts nothing).

   Cascade (version 4; [cascade], the package's token "cascade"; without
   it ts 3 is ts 2): on counter entry e >= 1, ts 3 makes its tick entry
   e - 1's wrap, wrap(t) = f(t) & tk(t) & (cnt(t) all ones) of e - 1. A
   counter entry whose successor has ts 3 restarts at its thr instead of
   0 (a CLR of its cnt, a ctl write, and in held mode a break of f) and,
   in held mode, wraps instead of saturating. So with L = e - 1 held
   (thr B, tick u) and H = e held (thr A, ts 3) over the same L input
   (the same f), N = B + run / u: cnt_L = N mod 2^C, cnt_H = min(N /
   2^C, max), and
     out_H(t) = f(t) & (run(t) >= (A x 2^C - B) x u)
   exactly (cond_props, 4): any held time k x u, k <= 4095 x 4096, in
   two entries (u = 1: 16,773,120 cycles, 0.28 s; u = 256: 71 s). L's
   out is not that (its count wraps); entry 0's ts 3 is ts 2.

   fired(t+1) = (fired(t) & ~clr(t)) | rise(t), rise(t) = out(t) & ~out(t-1)
     (a rise in the cycle of its CLR is kept).
   stamp(t+1) = rise(t) ? tbase(t) : stamp(t): tbase of the cycle out rose.

   ==== 2. Timing (exact, static: the checker's model) ====

   A pad changes in cycle p (first cycle with the new value). Then
     pin_s changes at p + 2 (the chip's synchroniser), and so does L of
       an entry that reads it;
     f at p + 2 + N if L holds for N cycles (N = 1: p + 3);
     out: plain / count p + 2 + N; held p + 2 + N + thr * u;
     the level source and nets show out in the same cycle (pads: next);
     fired is 1 from the cycle after out rises (p + 3 + N [+ thr * u]);
     stamp = tbase(p + 2 + N [+ thr * u]): the pad cycle is
       stamp - 2 - N [- thr * u] (tport's stamp mode returns tbase(p + 2)).
   A chained entry reading out of entry j at cycle t sees it in cycle t
   (out is a function of registers), so each hop adds its own N
   (and thr): the stable-in-stable of eth10 is exact if the compiler
   subtracts the hops (below). Soft flags: SFLG written in cycle w is seen
   by sources in w + 1. Config written in cycle w applies from w + 1
   (silicon: latches loaded from wd_q, as tport's); CLR in w: fired and cnt
   read 0 in w + 1 (unless set again in w).

   ==== 3. Bus (one command per cycle; from the barrel's W stage or the
   host) ====

   Inputs: wr, op[1:0], k[2:0] (entry), fld[2:0], wd[15:0], wd_q (wd one
   cycle late: the chip's register, silicon only).
   op 0 CFG entry k, field fld:
       0     src: wd[5:0] a, wd[11:6] b
       1     lut: wd[15:0]
       2     ctl: wd[1:0] mode, wd[4:2] nf = N - 1, wd[6:5] ts (tick
             select; version 3)
       3     thr: wd[C-1:0]
       4..7: nothing
   op 1 CLR: wd[7:0] clear fired of entries (mask), wd[15:8] zero cnt
   op 2 SFLG: flag j := wd[j] | (flag j & ~wd[8+j]) (set wins)
   op 3 PAD: pad wd[4:0] (< pads): wd[7:5] entry, wd[8] en, wd[9] od.
       While en, the chip drives the pad from the unit instead of its port:
       push-pull pad_o = level, pad_oe = 1; od: pad_o = 0, pad_oe = ~level
       (released while the level is 1). Registered: a pad copy of pad p is
       on the output pad from p + 3 + N (+ thr): 4 cycles for a plain copy.
   Outputs pad_en, pad_o, pad_oe [pads] (registered).
   Reads (combinational, from registers): level[E], fired[E], flags[F];
   lut[E]: each entry's L (combinational from pin_s, the sources' flops
   and the config: no register; bchip's nets, so a plain copy of a pin as
   a net is pin_s itself, p + 2; version 2); with [netf] (version 4, the
   package's "netf") a filtered entry with N > 1 gives its f instead, so
   a net read through it is glitch-filtered (I2C t_SP: N 3, the net at
   p + 2 + N); N = 1 stays L;
   rdata = rsel's stamp (rcnt = 0) or cnt (rcnt = 1), 0 if absent.
   Reset: every flop and latch 0 (all entries plain, LUT 0: out = 0).

   ==== 4. Uses (hw/test/test_cond.ml) ====
   I2C START / STOP with the 50 ns filter: e0 = SDA (N 3), e1 = SCL (N 3),
     e2 = fall e0 & e1, e3 = rise e0 & e1 (4 entries; 2 without filter).
   CAN bus idle: held(RX, thr = 11 P - 1): fires 11 bit times after the
     last dominant bit (C >= 13 for 125 kbit/s: 11 x 480 = 5280).
   eth10: e0 = held(rd, 11), e1 = held(~rd, 11) (carrier_lost = e0 | e1),
     busy = held(~(e0|e1), 26), quiet = held(e0|e1, 575 - hop), clear =
     held(~busy, 383 - hop).
   SPI target CS: fall CS (begin), rise CS (end), fired + stamp.
   Quadrature x4: a = A, b = B; e_up (count) with the up steps, e_dn
     (count) with the down ones; position = up - down (one SUB). Up to 1
     step per cycle at the synchronised pins.
   RC-5 carrier (36 kHz) and copies / MITM glue: out to a pad (a uo pin's
   pin_s is its own output: data AND carrier port).

   ==== 5. Parameters ====
   entries E (<= 8), srcs (1 or 2: LUT of 4^srcs bits), pins (<= 24),
   flags F (<= 8), counter bits C on entries < cnt_entries (0: none),
   their prescaler's bits tick (0: no tick select, u = 1), cascade and
   netf (above),
   stamps (tb bits) on entries < stamp_entries, filter field bits fb on
   entries < filt_entries (fb = 0: N = 1 only), pads (pad
   outputs 0..pads-1: the chip's uio 0-7 and uo 0-6 ports), ext external
   flags (<= 8, sources 40..), silicon (config in
   latches, stamps in gated flops, as tport.ml §6). Area / path: see
   docs/studies/cond-unit.md. *)
open! Base
open Hardcaml
open Signal

let version = 5
(* 3: the counters' tick select (ctl ts), restarted prescaler; 4: the
   counter cascade (ts 3) and the filtered nets, behind [cascade] / [netf];
   5: sources 40..47, the external flags (ext; 0 of them on a chip without
   the thresh token, which runs every version-4 config as before) *)

type params =
  { entries : int
  ; srcs : int
  ; pins : int
  ; flags : int
  ; cnt_bits : int
  ; cnt_entries : int
  ; tick : int
  ; stamp_entries : int
  ; tb : int
  ; filt_bits : int
  ; filt_entries : int
  ; pads : int
  ; ext : int
  ; silicon : bool
  ; cascade : bool (* tick select 3 counts the previous entry's wraps (version 4) *)
  ; netf : bool (* lut: a filtered entry's f when N > 1 (version 4) *)
  }

(* the recommended chip size (docs/studies/cond-unit.md) *)
let chip =
  { entries = 8
  ; srcs = 2
  ; pins = 20
  ; flags = 8
  ; cnt_bits = 12
  ; cnt_entries = 4
  ; tick = 8
  ; stamp_entries = 4
  ; tb = 16
  ; filt_bits = 3
  ; filt_entries = 4
  ; pads = 0
  ; ext = 0
  ; silicon = false
  ; cascade = false
  ; netf = false
  }
;;

(* sources *)
let src_pin = 0
let src_entry = 24
let src_flag = 32
let src_ext = 40
let sel_bits = 6

(* modes *)
let m_plain = 0
let m_held = 1
let m_count = 2
let m_count_to = 3

(* ops and fields *)
let op_cfg = 0
let op_clr = 1
let op_sflg = 2
let op_pad = 3
let f_src = 0
let f_lut = 1
let f_ctl = 2
let f_thr = 3

(* software side: field words *)
let src_word a b = a lor (b lsl 6)
let ctl_word ?(ts = 0) ~mode ~n () = mode lor ((n - 1) lsl 2) lor (ts lsl 5)

(* the cycles a count of tick select ts is, on a unit of prescaler bits tick *)
let tick_unit ~tick ts = if ts = 0 || tick = 0 then 1 else if ts = 1 then 1 lsl (tick / 2) else 1 lsl tick

(* The LUT of a function of a, a', b, b'. *)
let lut f =
  List.fold (List.init 16 ~f:Fn.id) ~init:0 ~f:(fun acc idx ->
    let b j = (idx lsr j) land 1 = 1 in
    if f ~a:(b 0) ~a':(b 1) ~b:(b 2) ~b':(b 3) then acc lor (1 lsl idx) else acc)
;;

module Make (P : sig
    val p : params
  end) =
struct
  let p = P.p
  let ne = p.entries
  let cb = p.cnt_bits
  let tb = p.tb
  let has_cnt e = cb > 0 && e < p.cnt_entries
  let has_tick e = has_cnt e && p.tick > 0
  let has_stamp e = e < p.stamp_entries
  let has_filt e = p.filt_bits > 0 && e < p.filt_entries

  (* entry e counts entry e - 1's wraps on ts 3 *)
  let casc e = p.cascade && e >= 1 && has_tick e && has_cnt (e - 1)

  module I = struct
    type 'a t =
      { clock : 'a
      ; reset : 'a
      ; pin_s : 'a [@bits p.pins]
      ; tbase : 'a [@bits tb]
      ; wr : 'a
      ; op : 'a [@bits 2]
      ; k : 'a [@bits 3]
      ; fld : 'a [@bits 3]
      ; wd : 'a [@bits 16]
      ; wd_q : 'a [@bits 16]
      ; rsel : 'a [@bits 3]
      ; rcnt : 'a
      ; ext : 'a [@bits max 1 p.ext] (* sources 40..: external flags (none: 1 bit, unread) *)
      }
    [@@deriving hardcaml]
  end

  module O = struct
    type 'a t =
      { level : 'a [@bits ne]
      ; lut : 'a [@bits ne]
      ; fired : 'a [@bits ne]
      ; flags : 'a [@bits p.flags]
      ; rdata : 'a [@bits 16]
      ; pad_en : 'a [@bits max 1 p.pads]
      ; pad_o : 'a [@bits max 1 p.pads]
      ; pad_oe : 'a [@bits max 1 p.pads]
      }
    [@@deriving hardcaml]
  end

  (* internal state, for the proofs' induction helpers *)
  type entry_state =
    { pv : Signal.t list (* the sources' previous values *)
    ; f : Signal.t
    ; cf : Signal.t (* the filter's run of mismatches *)
    ; cnt : Signal.t
    ; pre : Signal.t (* the prescaler; gnd without a tick select *)
    ; out_prev : Signal.t
    ; stamp : Signal.t
    ; src_cfg : Signal.t (* a 5:0, b 11:6 *)
    ; lut_cfg : Signal.t
    ; mode_cfg : Signal.t (* empty without a counter *)
    ; nm1_cfg : Signal.t (* empty without a filter *)
    ; thr_cfg : Signal.t (* gnd without a counter *)
    ; ts_cfg : Signal.t (* empty without a tick select *)
    }

  let cell name inputs out =
    Map.find_exn
      (Instantiation.create () ~name:("sg13cmos5l_" ^ name) ~inputs ~outputs:[ out, 1 ])
      out
  ;;

  let build (i : Signal.t I.t) =
    let spec = Reg_spec.create ~clock:i.clock ~reset:i.reset () in
    let r ?enable x = reg spec ?enable x in
    let reset_b = lazy (~:(i.reset)) in
    (* clock gate, latch store and gated register: as tport.ml §6 *)
    let cgate en =
      let q = cell "dllrq_1" [ "D", en; "GATE_N", i.clock; "RESET_B", Lazy.force reset_b ] "Q" in
      cell "and2_1" [ "A", i.clock; "B", q ] "X"
    in
    let gr ~en x =
      if p.silicon then reg (Reg_spec.create ~clock:(cgate en) ~reset:i.reset ()) x else r ~enable:en x
    in
    let store ?(lo = 0) ~en n =
      if n = 0
      then empty
      else if p.silicon
      then (
        let g = cgate en in
        concat_lsb
          (List.init n ~f:(fun k ->
             cell "dlhrq_1" [ "D", bit i.wd_q (lo + k); "GATE", g; "RESET_B", Lazy.force reset_b ] "Q")))
      else r ~enable:en (select i.wd (lo + n - 1) lo)
    in
    let op_is k = i.wr &: (i.op ==:. k) in
    let w_cfg = op_is op_cfg
    and w_clr = op_is op_clr
    and w_sflg = op_is op_sflg in
    let cfgw e f = w_cfg &: (i.k ==:. e) &: (i.fld ==:. f) in
    (* soft flags *)
    let flags =
      List.init p.flags ~f:(fun j ->
        let fl = wire 1 in
        let set = w_sflg &: bit i.wd j
        and clr = w_sflg &: bit i.wd (8 + j) in
        fl <== r (set |: (fl &: ~:clr));
        fl)
    in
    let outs = List.init ne ~f:(fun _ -> wire 1) in
    (* the cascade: entry e's wrap pulse, and "entry e counts e - 1's
       wraps" (its ts = 3) *)
    let wraps = Array.init ne ~f:(fun e -> if e + 1 < ne && casc (e + 1) then Some (wire 1) else None) in
    let c3s = Array.init ne ~f:(fun e -> if casc e then Some (wire 1) else None) in
    let srcs =
      List.init (1 lsl sel_bits) ~f:(fun s ->
        if s < src_entry
        then if s < p.pins then bit i.pin_s s else gnd
        else if s < src_flag
        then if s - src_entry < ne then List.nth_exn outs (s - src_entry) else gnd
        else if s - src_flag < p.flags
        then List.nth_exn flags (s - src_flag)
        else if s >= src_ext && s - src_ext < p.ext
        then bit i.ext (s - src_ext)
        else gnd)
    in
    let entry e =
      (* sources, their previous values, the LUT *)
      let sc = store ~en:(cfgw e f_src) (sel_bits * p.srcs) in
      let sl =
        List.init p.srcs ~f:(fun j ->
          let v = mux (select sc ((sel_bits * j) + sel_bits - 1) (sel_bits * j)) srcs in
          v, r v)
      in
      let lut = store ~en:(cfgw e f_lut) (1 lsl (2 * p.srcs)) in
      let l = mux (concat_lsb (List.concat_map sl ~f:(fun (v, pv) -> [ v; pv ]))) (bits_lsb lut) in
      (* ctl: mode (counter entries only), nf *)
      let mode = if has_cnt e then store ~en:(cfgw e f_ctl) 2 else empty in
      let nm1 = if has_filt e then store ~lo:2 ~en:(cfgw e f_ctl) p.filt_bits else empty in
      let ts = if has_tick e then store ~lo:5 ~en:(cfgw e f_ctl) 2 else empty in
      (* filter *)
      let f = wire 1 in
      let cf =
        if not (has_filt e)
        then (
          f <== r l;
          gnd)
        else (
          let cf = wire p.filt_bits in
          let mism = l ^: f in
          let flip = mism &: (cf >=: nm1) in
          f <== r (mux2 flip l f);
          cf <== r (mux2 (mism &: ~:flip) (cf +:. 1) (zero p.filt_bits));
          cf)
      in
      (* modes and the counter *)
      let thr = if has_cnt e then store ~en:(cfgw e f_thr) cb else gnd in
      let zero_it = (w_clr &: bit i.wd (8 + e)) |: cfgw e f_ctl in
      (* the tick: a prescaler restarted as f's run starts *)
      let tk, pre =
        if not (has_tick e)
        then vdd, gnd
        else (
          let pre = wire p.tick in
          pre <== r (mux2 (zero_it |: ~:f) (zero p.tick) (pre +:. 1));
          let s1 = Int.max 1 (p.tick / 2) in
          if casc e
          then mux ts [ vdd; sel_bottom pre s1 ==:. -1; pre ==:. -1; Option.value_exn wraps.(e - 1) ], pre
          else mux ts [ vdd; sel_bottom pre s1 ==:. -1; pre ==:. -1; pre ==:. -1 ], pre)
      in
      Option.iter c3s.(e) ~f:(fun c -> c <== (ts ==:. 3));
      let succ = e + 1 < ne && casc (e + 1) in
      let out, cnt =
        if not (has_cnt e)
        then f, gnd
        else (
          let cnt = wire cb in
          let all1 = cnt ==:. -1 in
          let inc = cnt +:. 1 in
          let ge = cnt >=: thr in
          let ftk = f &: tk in
          if not succ
          then (
            let next =
              mux
                mode
                [ zero cb
                ; mux2 f (mux2 (all1 |: ~:tk) cnt inc) (zero cb)
                ; mux2 ftk inc cnt
                ; mux2 (ftk &: ~:all1) inc cnt
                ]
            in
            cnt <== r (mux2 zero_it (zero cb) next))
          else (
            (* the next entry counts this one's wraps: restart at thr,
               and held wraps instead of saturating *)
            let sc = Option.value_exn c3s.(e + 1) in
            let rv = thr &: repeat sc cb in
            let next =
              mux
                mode
                [ zero cb
                ; mux2 f (mux2 ((all1 &: ~:sc) |: ~:tk) cnt inc) rv
                ; mux2 ftk inc cnt
                ; mux2 (ftk &: ~:all1) inc cnt
                ]
            in
            Option.value_exn wraps.(e) <== (ftk &: all1);
            cnt <== r (mux2 zero_it rv next));
          mux mode [ f; f &: ge; f; ge ], cnt)
      in
      List.nth_exn outs e <== out;
      let out_prev = r out in
      let rise = out &: ~:out_prev in
      let fired = wire 1 in
      fired <== r (rise |: (fired &: ~:(w_clr &: bit i.wd e)));
      let stamp = if has_stamp e then gr ~en:rise i.tbase else gnd in
      (* the nets: a filtered entry's f when N > 1 (netf) *)
      let net = if p.netf && has_filt e then mux2 (nm1 ==:. 0) l f else l in
      ( (fired, net)
      , { pv = List.map sl ~f:snd
        ; f
        ; cf
        ; cnt
        ; pre
        ; out_prev
        ; stamp
        ; src_cfg = sc
        ; lut_cfg = lut
        ; mode_cfg = mode
        ; nm1_cfg = nm1
        ; thr_cfg = thr
        ; ts_cfg = ts
        } )
    in
    let es = List.init ne ~f:entry in
    let read e =
      let _, st = List.nth_exn es e in
      let c = if has_cnt e then uresize st.cnt 16 else zero 16 in
      let s = if has_stamp e then uresize st.stamp 16 else zero 16 in
      mux2 i.rcnt c s
    in
    let rdata = mux i.rsel (List.init 8 ~f:(fun e -> if e < ne then read e else zero 16)) in
    (* pad outputs *)
    let w_pad = op_is op_pad in
    let pads =
      List.init p.pads ~f:(fun d ->
        let c = store ~lo:5 ~en:(w_pad &: (select i.wd 4 0 ==:. d)) 5 in
        let lv = mux (select c 2 0) (List.init 8 ~f:(fun e -> if e < ne then List.nth_exn outs e else gnd)) in
        let en = bit c 3
        and od = bit c 4 in
        (r en, r (lv &: ~:od), r (~:od |: ~:lv)), c)
    in
    let pad_cfg = List.map pads ~f:snd in
    let pads = List.map pads ~f:fst in
    let vec f = if p.pads = 0 then gnd else concat_lsb (List.map pads ~f) in
    let o =
      { O.level = concat_lsb outs
      ; lut = concat_lsb (List.map es ~f:(fun ((_, l), _) -> l))
      ; fired = concat_lsb (List.map es ~f:(fun ((f, _), _) -> f))
      ; flags = (if p.flags = 0 then empty else concat_lsb flags)
      ; rdata
      ; pad_en = vec (fun (a, _, _) -> a)
      ; pad_o = vec (fun (_, b, _) -> b)
      ; pad_oe = vec (fun (_, _, c) -> c)
      }
    in
    o, List.map es ~f:snd, pad_cfg
  ;;

  let create i =
    let o, _, _ = build i in
    o
end
