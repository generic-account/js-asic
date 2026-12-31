(* Properties of [Tport] (the timed port), on a small instance: 4-bit
   words, a 3-bit timer, 4 nets, every feature of the class but lanes. All
   inputs are free; [ok] must hold in every cycle after the first
   ([clear], the port's reset, is held in cycle 0); [legal] is assumed
   (the thread's side of the contract, see below).

   The ghost is the port's contract itself: hw/src/port_spec.ml's cycle
   machine (Port_spec.Make (Signal), at Port_spec.rtl's rules: tport 6,
   the result register apart from the queue), stepped on the same bus,
   pin, nets and coder bank (a free input: the same rows to both, any
   value each cycle) as the RTL. There is no second cycle machine here;
   the coder's step is Linecoder.Step in both. [ok]
   says:
   1. Events exactly when the spec makes them: the RTL's E_change and
      E_read are the spec's ([Port_spec.ev]: pech, perd).
   2. Outputs exactly the spec's ([Port_spec.outputs]): txr, rxv, the
      result while valid, flags, pin_o / pin_oe, ck_o / ck_oe; and the
      pin's level and drive. With odr (the default props and the C / R5
      classes) pin_oe is the RTL's flop of the next state, against the
      spec's function of the state.
   3. The spec's closed-form event times ([Port_spec.Times], what cv and
      isa_exec read) against the spec's own events, plain timer: E_read a
      after the E_change, E_change b after the read, an item's start from
      idle at write + accept (or the due change), txr again the cycle
      after the item leaves the buffer, a result valid the cycle after its
      last read, an es word's hunt from. The ages and helpers of this
      part are the only hand-written state: a check of the closed forms,
      not a definition.
   4. Helpers, for induction: the port's registers equal the ghost's
      (queue places, the reads' register, counts, timer, config), and a
      few invariants of the ghost's reachable states.

   [legal] (the thread's side, Port_spec's legal use): config only while
   not busy, only bits the class has (an absent feature is not used); at
   most one of ck, stamp, co; rsy and es only without them; hs not with
   es; mon / arb not with ck or stamp; no items in stamp mode; a repeating
   TX word of n = d, without keep or arb; ck: no sample edge within the
   hold; the coder (x15) not with ck, stamp or co. Every feature of the
   class is covered (the coder, until, follow, raw words, the hunt) but
   lanes (by simulation: test_port_spec's lanes run). *)
open! Base
open Hardcaml
open Signal

(* Parametric in the features (Make): the props of the chip package's
   ports (hw/pkg/pkg.ml) are this module at its classes' features
   (gen.ml: tport for the default chip's uio class, and per package class
   tport_<cls> when the package's classes differ), scaled to d = 4, w = 3,
   4 nets, tick 2; lanes are not covered. *)
module Make (F : sig
    val name : string
    val feat : Tport.features
  end) =
struct
let name = F.name
let d = 4
let w = 3
let tk = 2 (* the tick select: every cycle, every 2nd, every 4th *)

let p =
  { Tport.d
  ; w
  ; nets = 4
  ; feat = { F.feat with lanes = false; tick = (if F.feat.tick > 0 then tk else 0) }
  ; silicon = false
  ; rows = 8
  }
;;

module T = Tport.Make (struct
    let p = p
  end)

(* the port's contract (the one definition, hw/src/port_spec.ml) at
   Signal, times relative to now *)
module K = struct
  include Port_spec.Make (Signal)

  include Times (struct
      let signed = true
    end)
end

let pp = { Port_spec.rtl with d; w; tk = p.feat.tick; sb = T.sb; rows = p.rows }

module I = struct
  type 'a t =
    { clock : 'a
    ; clear : 'a
    ; tbase : 'a [@bits 4]
    ; pin_s : 'a
    ; nets : 'a [@bits 4]
    ; bank : 'a [@bits 8 * Linecoder.row_w ~sb:3]
    ; wr : 'a
    ; op : 'a [@bits 2]
    ; f : 'a [@bits Tport.f_width]
    ; wd : 'a [@bits 16]
    ; rd : 'a
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t =
    { ok : 'a
    ; legal : 'a
    }
  [@@deriving hardcaml]
end

let create (i : _ I.t) =
  (* the coder bank: free (the same rows to both); its per-row flags as
     the chip computes them (Linecoder.Step.flags, bchip) *)
  let bank = List.init p.rows ~f:(fun r -> select i.bank (((r + 1) * T.row_w) - 1) (r * T.row_w)) in
  let module Cs = Linecoder.Step (Signal) in
  let bank_f = concat_lsb (List.map bank ~f:(Cs.flags ~sb:T.sb)) in
  let ti =
    { T.I.clock = i.clock
    ; reset = i.clear
    ; tbase = uresize i.tbase 16
    ; pin_s = i.pin_s
    ; lane_s = zero 3
    ; nets = i.nets
    ; bank = i.bank
    ; bank_f
    ; wr = i.wr
    ; op = i.op
    ; f = i.f
    ; wd = i.wd
    ; wd_q = zero 16
    ; f_q = zero Tport.f_width
    ; rd = i.rd
    }
  in
  let o, m = T.build ti in
  let spec = Reg_spec.create ~clock:i.clock ~reset:i.clear () in
  let ( ==> ) a b = ~:a |: b in
  let eq a b = a ==: b in
  (* ---------------- the ghost: Port_spec's cycle machine ---------------- *)
  let reset = K.reset pp in
  let g = K.map (fun x -> wire (width x)) reset in
  let gi =
    { K.wr = i.wr
    ; op = i.op
    ; f = i.f
    ; wd = i.wd
    ; rd = i.rd
    ; pin_s = i.pin_s
    ; lane_s = zero 3
    ; nets = i.nets
    ; tbase = uresize i.tbase 16
    ; bank
    }
  in
  let g', ev = K.step_ev pp g gi in
  let regd = K.map2 (fun n r0 -> reg (Reg_spec.override spec ~reset_to:r0) n) g' reset in
  ignore (K.map2 (fun x r -> x <== r; x) g regd : K.state);
  let go = K.outputs pp g in
  let gm k = bit g.mode k in
  let ck = gm Tport.m_ck
  and rsy = gm Tport.m_rsy
  and es = gm Tport.m_es
  and st = gm Tport.m_stamp
  and hs = gm Tport.m_hs in
  let un = bit g.xu Port_spec.xu_on in
  let co = K.co g
  and cpol = K.cpol g in
  let gst k = g.gph ==:. k in
  let g_off = gst Tport.ph_off
  and g_ch = gst Tport.ph_ch
  and g_rd = gst Tport.ph_rd
  and g_rw = gst Tport.ph_rw
  and g_cw = gst Tport.ph_cw in
  let ck_lvl = K.ck_lvl g in
  (* the bus *)
  let op_is k = i.wr &: (i.op ==:. k) in
  let w_item = op_is Tport.op_item
  and w_cfg = op_is Tport.op_cfg in
  let cfgw k = w_cfg &: (sel_bottom i.f 2 ==:. k) in
  let cfgx x = cfgw Tport.r_ext &: (select i.f 8 2 ==:. x) in
  let f_n = sel_bottom i.f (K.lb pp)
  and fb k = bit i.f k in
  let f_tx = fb Tport.f_tx
  and f_keep = fb Tport.f_keep
  and f_rep = fb Tport.f_rep
  and f_seg = fb Tport.f_seg
  and f_mon = fb Tport.f_mon
  and f_arb = fb Tport.f_arb in
  (* ---------------- the contract's event times ----------------
     Ages of the spec's events (cycles since; 0: never, saturating), read
     as times relative to now; the contract's times (K) of the next event
     must be now (0) when the spec makes it. Plain timer (no ck, rsy):
     the cases the ISA-level provers use. *)
  let aw = 7
  and tw = 9 in
  let inc r = mux2 (r ==:. 0) r (mux2 (r ==:. (1 lsl aw) - 1) r (r +:. 1)) in
  let age ev =
    let r = wire aw in
    r <== reg spec (mux2 ev (of_int ~width:aw 1) (inc r));
    r
  in
  let rel a = mux2 (a ==:. 0) (of_int ~width:tw (-((1 lsl aw) - 1))) (negate (uresize a tw)) in
  let is_now t = t ==:. 0 in
  let plain = ~:ck &: ~:rsy in
  let phase c = K.phase ~w ~tick:p.feat.tick ~tsel:ev.tsel c in
  (* the head's pair (alt); the b a read loaded: its pair at that read *)
  let gbs = wire 1 in
  gbs <== reg spec (mux2 ev.perd ev.b_sel gbs);
  let pa = phase (K.a_cur g)
  and pb = phase (mux2 gbs g.b2 g.b) in
  let a_ech = age ev.word_ev
  and a_erd = age ev.perd
  and a_pop = age ev.pop0 in
  let a_w1 = age ev.push1 in
  let a_w0 = wire aw in
  a_w0
  <== reg spec
        (mux2 (ev.push0 |: (ev.lend &: ev.head_from_q1)) (of_int ~width:aw 1) (mux2 ev.head_from_q1 (inc a_w1) (inc a_w0)));
  (* a due E_change b after the last read (cleared by what ends it) *)
  let gdv = wire 1
  and gact = wire 1
  and gra = wire 1
  and gpk = wire 1 in
  let w_stop = ev.w_stop in
  (* an until end is an end to idle: what is queued starts as from idle *)
  let rearm_or_stop = w_stop |: ev.lend |: ev.idle |: ev.startseg |: ev.gpark |: ev.rearm in
  let flag ~set ~clr =
    let r = wire 1 in
    r <== reg spec (mux2 w_stop gnd (mux2 set vdd (mux2 clr gnd r)));
    r
  in
  gdv <== flag ~set:(plain &: ev.perd &: ~:(ev.rearm) &: ~:(ev.lend)) ~clr:(rearm_or_stop |: ev.word_ev);
  gact <== flag ~set:(ev.startseg |: ev.word_ev) ~clr:(ev.idle |: ev.lend |: ev.gpark |: ev.rearm);
  gra <== flag ~set:ev.rearm ~clr:(ev.idle |: ev.startseg |: ev.word_ev |: ev.gpark);
  gpk <== flag ~set:ev.gpark ~clr:(ev.idle |: ev.startseg |: ev.word_ev);
  let gib = reg spec ev.in_buffer
  and glost1 = reg spec ev.lost
  and gstop1 = reg spec w_stop
  and gres1 = reg spec g.gres in
  let waiting = g_off &: ev.elig &: ev.edge_wait in
  let gwait1 = reg spec waiting in
  let due = K.next_change ~read:(rel a_erd) ~b:pb in
  let timing =
    [ (* E_read a after its E_change *)
      (plain &: ev.perd) ==> is_now (K.read ~change:(rel a_ech) ~a:pa)
    ; (* a word's next E_change b after the read *)
      (plain &: ev.nextb) ==> is_now (K.next_change ~read:(rel a_erd) ~b:pb)
    ; (* a word starts at the later of its due change and its write +
         accept; from idle, at its write + accept *)
      (plain &: ev.startword &: ~:(ev.edge_wait) &: (gdv |: ~:gact))
      ==> is_now (mux2 gdv (K.start ~due ~write:(rel a_w0)) (K.start_idle ~write:(rel a_w0)))
    ; (* txr again (the buffer free) from the cycle after the item left it *)
      (gib &: ~:(ev.in_buffer) &: g.q0v &: ~:glost1 &: ~:gstop1)
      ==> is_now (K.ready ~left:(K.left ~write:(rel a_w0) ~pop:(rel a_pop)))
    ; (* a result is valid from the cycle after its deposit (the last read) *)
      (g.gres &: ~:gres1 &: reg spec (ev.lastr &: ev.keep))
      ==> is_now (K.valid_from ~deposit:(K.deposit ~last_read:(rel a_erd)))
    ; (* an es RX word hunts its edge from: after an RX word's last read
         + 1, from idle its start *)
      (plain &: waiting &: ~:gwait1 &: ~:gpk &: (gra |: ~:gact))
      ==> is_now (mux2 gra (K.hunt_from ~last_read:(rel a_erd)) (K.start_idle ~write:(rel a_w0)))
    ; (* helpers *)
      (plain &: g_rd) ==> (eq a_ech (uresize g.gcnt aw) &: eq g.gtgt (K.a_cur g))
    ; gdv ==> (plain &: g_ch &: ~:(g.gseg) &: eq a_erd (uresize g.gcnt aw) &: eq g.gtgt (mux2 gbs g.b2 g.b))
    ; (plain &: g_ch &: ~:(g.gseg)) ==> gdv
    ; ev.head_in_buf ==> (a_w0 ==:. 1)
    ; (g.q0v &: ~:(g.q0s) &: ~:(ev.head_in_buf)) ==> (a_w0 >=:. 2)
    ; (g_off &: g.q0v &: ~:(g.q0s) &: ~:gra &: ~:gpk)
      ==> ((ev.head_in_buf &: (a_w0 ==:. 1))
           |: (~:(ev.head_in_buf) &: (a_w0 ==:. 2) &: ~:gwait1)
           |: (~:(ev.head_in_buf) &: ev.edge_wait &: gwait1 &: (a_w0 >=:. 3)))
    ; ~:gact ==> g_off
    ; gra ==> (g_off &: g.q0v &: ~:(g.q0s) &: ev.edge_wait &: (gwait1 |: (a_erd ==:. 1)))
    ; gpk ==> (g_off &: g.q0v &: ~:(g.q0s) &: ev.edge_wait)
    ; g.q1v ==> (a_w1 >=:. 1)
    ; g.q0v ==> (a_w0 >=:. 1)
    ]
  in
  (* ---------------- the checks: the RTL is the spec ---------------- *)
  let lb = K.lb pp in
  let shifts = [ 0; p.feat.tick / 2; p.feat.tick; p.feat.tick ] in
  (* a TX word or a shadow word (the coder runs it as sent: Port_spec's txs) *)
  let txs0 = g.q0tx |: K.shadow ~mon:g.q0mon ~tx:g.q0tx ~seg:g.q0seg ~arb:g.q0arb in
  let checks =
    [ (* 1. events exactly when the spec makes them *)
      eq m.ech ev.pech
    ; eq m.erd ev.perd
    ; ev.perd ==> (g.q0v &: g.q0s &: ~:(g.q0seg))
    ; (* 2. outputs: ready, results, flags, the pin, the clock out *)
      eq o.txr go.txr
    ; eq o.rxv go.rxv
    ; eq o.q go.q
    ; eq o.flags go.flags
    ; eq m.lvl g.glvl
    ; eq m.drv g.gdrv
    ; eq o.pin_o go.pin_o
    ; eq o.pin_oe go.pin_oe
    ; eq o.ck_o go.ck_o
    ; eq o.ck_oe go.ck_oe
    ; (* 4. helpers: the port's registers are the ghost's *)
      eq m.cv (g.q0v &: ~:(ev.head_in_buf))
    ; eq m.full ev.in_buffer
    ; g.q1v ==> g.q0v
    ; m.cv ==> eq m.cs g.q0s
    ; m.cv
      ==> mux2
            (g.q0rep &: g.q0tx &: ~:(g.q0seg))
            (* a repeating TX word (n = d): its bits from bit gk, rotating
               (only the unsent ones while an item is pending: it will
               not repeat) *)
            (concat_lsb
               (List.init d ~f:(fun j ->
                  let jj = of_int ~width:(lb + 1) j in
                  (* all n = d bits taken (the coder's constant cells
                     follow): the register has turned once *)
                  let k = uresize (mux2 g.gfull (zero lb) g.gk) (lb + 1)
                  and n1 = uresize g.q0n (lb + 1) in
                  let s = jj +: k in
                  let s' = mux2 (s >: n1) (s -: n1 -:. 1) s in
                  (jj <=: n1)
                  &: (g.q1v ==> ((s <=: n1) &: ~:(g.gfull)))
                  ==> (bit m.sr j ==: mux (sel_bottom s' lb) (bits_lsb g.q0dat))))
             ==:. -1)
            (* until on: an RX word that may hunt has its pattern in the
               register until it starts, and while it hunts (the spec's
               accumulator is the 1 already) *)
            (mux2 (un &: ~:(g.q0tx) &: ~:(g.q0seg) &: hs &: (~:(g.q0s) |: g.ghunt)) (eq m.sr g.q0dat) (eq m.sr g.gacc))
    ; (g.q0v &: g.q0tx &: g.q0rep &: ~:(g.q0seg)) ==> (~:(g.q0arb) &: ~:(g.q0keep) &: (g.q0n ==:. d - 1))
    ; (g.q1v &: g.q1tx &: g.q1rep &: ~:(g.q1seg)) ==> (~:(g.q1arb) &: ~:(g.q1keep) &: (g.q1n ==:. d - 1))
    ; (* the last item accepted is the pending one, or else a repeating TX
         head (its n reloads from it) *)
      g.q1v ==> eq g.gn g.q1n
    ; (g.q0v &: ~:(g.q1v) &: g.q0tx &: g.q0rep &: ~:(g.q0seg)) ==> eq g.gn g.q0n
    ; (* a TX (or shadow) word that does not repeat: its unsent bits are
         in the reads' register below the reads (its data shifted by the
         reads done; with the coder, until all are taken) *)
      (g.q0v &: txs0 &: ~:(g.q0rep) &: ~:(g.gfull))
      ==> (concat_lsb
             (List.init d ~f:(fun j ->
                let s = uresize g.gk (lb + 1) +:. j in
                (s <:. d) ==> (bit g.gacc j ==: mux (sel_bottom s lb) (bits_lsb g.q0dat))))
           ==:. -1)
    ; m.cv
      ==> (eq m.k_tx g.q0tx
           &: eq m.k_keep g.q0keep
           &: eq m.k_last g.q0last
           &: eq m.k_rep g.q0rep
           &: eq m.k_seg g.q0seg
           &: eq m.k_mon g.q0mon
           &: eq m.k_arb g.q0arb
           &: eq m.k_raw g.q0raw
           &: eq m.k_as g.q0alt)
    ; (* the pair select, also between items (the idle ck timer) *)
      (m.cv |: ~:(g.q0v)) ==> eq m.k_alt g.gsel
    ; (ck |: co) ==> (~:(g.gsel) &: ~:(m.k_alt))
    ; m.cv ==> eq m.left (g.q0n -: g.gk)
    ; (if Tport.has_until p then m.cv ==> eq m.k_n g.q0n else vdd)
    ; (g.q0v &: g.q0s) ==> (~:(g.q0seg) &: (g.gk <=: g.q0n))
    ; (* the spec's "all bits taken" is the coder's dn (but in the cycle
         an item written to an empty queue waits in the buffer: the spec
         clears it at the write, the RTL when it leaves the buffer);
         without the coder a word ends at its last read *)
      (if p.feat.coder then (m.cv |: ~:(m.full)) ==> eq m.cx_dn g.gfull else g.gfull ==> ~:(g.q0v))
    ; (* all bits taken: of a word that has started; a coded TX word's
         cells after that are constant ones (next_stop: a data cell ends
         it; a raw word ends at its last cell) *)
      (g.gfull &: g.q0v) ==> (g.q0s &: (g.gk ==: g.q0n))
    ; (* a raw or uncoded TX word ends at the read that takes its last bit *)
      (g.gfull &: g.q0v &: txs0) ==> (K.con g &: ~:(g.q0raw))
    ; (g.gfull &: g.q0v &: txs0 &: ~:(g.q0raw) &: ~:(g.q0seg) &: K.con g)
      ==> (let module Cs = Linecoder.Step (Signal) in Cs.tconst ~sb:T.sb (mux g.cs bank))
    ; (* a started word has had its first change: the coder is not fresh *)
      (g.q0v &: g.q0s) ==> ~:(g.cfresh)
    ; eq m.cx_s g.cs
    ; eq m.cx_pl g.cpl
    ; eq m.xcoder g.xcd
    ; eq m.xuntil g.xu
    ; eq m.sfol g.gfol
    ; g.gfol ==> g.gseg
    ; (g.q0v &: g.q0fol) ==> (g.q0seg &: g.q0mon)
    ; (g.q1v &: g.q1fol) ==> (g.q1seg &: g.q1mon)
    ; (g.q0v &: g.q0seg &: g.q0mon) ==> g.q0fol
    ; (g.q1v &: g.q1seg &: g.q1mon) ==> g.q1fol
    ; eq m.rq g.gbuf
    ; m.full ==> eq m.buf (mux2 g.q1v g.q1dat g.q0dat)
    ; m.full
      ==> (eq m.b_tx (mux2 g.q1v g.q1tx g.q0tx)
           &: eq m.b_keep (mux2 g.q1v g.q1keep g.q0keep)
           &: eq m.b_last (mux2 g.q1v g.q1last g.q0last)
           &: eq m.b_rep (mux2 g.q1v g.q1rep g.q0rep)
           &: eq m.b_seg (mux2 g.q1v g.q1seg g.q0seg)
           &: eq m.b_mon (mux2 g.q1v g.q1mon g.q0mon)
           &: eq m.b_arb (mux2 g.q1v g.q1arb g.q0arb)
           &: eq m.b_raw (mux2 g.q1v g.q1raw g.q0raw)
           &: eq m.b_n (mux2 g.q1v g.q1n g.q0n)
           &: eq m.b_alt (mux2 g.q1v g.q1alt g.q0alt))
    ; eq m.b_n g.gn
    ; (~:(m.cv) &: ~:(m.ph ==:. Tport.ph_off)) ==> eq m.k_last g.glast
    ; eq m.ph g.gph
    ; eq m.sg g.gseg
    ; g.gseg ==> g_ch
    ; (* no word has started while a segment times *)
      g.gseg ==> ~:(g.q0v &: g.q0s)
    ; (* the timer and the prescaler: gcnt - 1 cycles since the load are
         (T - cnt) ticks and pre's low bits *)
      (g_ch |: g_rd)
      ==> (let gq = g.gcnt -:. 1 in
           let sh k = sel_bottom (srl gq k) w in
           let lowm k = if k = 0 then vdd else sel_bottom gq k ==: sel_bottom m.pre k in
           eq (mux ev.tsel (List.map shifts ~f:sh)) (g.gtgt -: m.cnt)
           &: mux ev.tsel (List.map shifts ~f:lowm)
           &: (g.gcnt >=:. 1)
           &: (g.gcnt <=: ev.tgt_sc))
    ; eq m.xtick g.xt
    ; g.gseg ==> eq m.sraw g.gsraw
    ; eq m.eprev ev.eprev
    ; eq m.mode g.mode
    ; eq m.xrnet g.xr
    ; eq m.xck g.xc
    ; eq m.cph (ck_lvl ^: cpol)
    ; co ==> ~:(ck |: st |: es |: rsy)
    ; ~:(hs &: es)
    ; (* the hunt's helpers *)
      eq m.hunt g.ghunt
    ; (g.q0v &: ~:(g.q0s) &: hs &: ~:(un &: ~:(g.q0tx) &: ~:(g.q0seg))) ==> eq g.gacc g.q0dat
    ; (* until: an RX word not started holds the 1 at the top (a shadow
         word not: Port_spec's acc0, its data as a sent word's) *)
      (g.q0v &: ~:(g.q0s) &: un &: ~:(g.q0tx) &: ~:(g.q0seg) &: ~:(K.shadow ~mon:g.q0mon ~tx:g.q0tx ~seg:g.q0seg ~arb:g.q0arb))
      ==> (g.gacc ==:. 1 lsl (d - 1))
    ; g.ghunt
      ==> (eq m.hh g.ghist
           &: (g.gk ==:. 0)
           &: ~:(g.gfull)
           &: hs
           &: mux2 un (g.gacc ==:. 1 lsl (d - 1)) (eq g.gacc g.q0dat)
           &: g.q0v
           &: g.q0s
           &: ~:(g.q0tx)
           &: g.q0keep
           &: ~:(g.q0seg))
    ; eq m.a g.a
    ; eq m.b g.b
    ; eq m.a2 g.a2
    ; eq m.b2 g.b2
    ; (if p.feat.alt then vdd else ~:(g.gsel) &: ~:(g.q0v &: g.q0alt) &: ~:(g.q1v &: g.q1alt))
    ; (* the legal items kept (for the induction): an alt item in plain
         timing, a shadow word without hs or rep; an alt item a word; mon
         and arb not with ck or stamp *)
      ((g.q0v &: g.q0alt) |: (g.q1v &: g.q1alt)) ==> ~:(ck |: co)
    ; ((g.q0v &: g.q0alt) ==> ~:(g.q0seg)) &: ((g.q1v &: g.q1alt) ==> ~:(g.q1seg))
    ; ((g.q0v &: (g.q0mon |: g.q0arb)) |: (g.q1v &: (g.q1mon |: g.q1arb))) ==> ~:(ck |: st)
    ; (let sh0 = g.q0v &: K.shadow ~mon:g.q0mon ~tx:g.q0tx ~seg:g.q0seg ~arb:g.q0arb
       and sh1 = g.q1v &: K.shadow ~mon:g.q1mon ~tx:g.q1tx ~seg:g.q1seg ~arb:g.q1arb in
       (sh0 ==> (~:hs &: ~:(g.q0rep))) &: (sh1 ==> (~:hs &: ~:(g.q1rep))))
    ; eq m.res g.gres
    ; (g_rd |: g_rw) ==> (g.q0v &: g.q0s &: ~:(g.q0seg))
    ; (g_cw &: g.q0v &: g.q0s) ==> ~:(g.q0seg)
    ; (g.q0v &: ~:(g.q0s)) ==> (g.gk ==:. 0)
    ; (g.q0v &: ~:(g.q0s) &: g.q0seg) ==> eq g.gacc g.q0dat
    ; g.gy ==> g.q0v
    ; st ==> (~:(g.q0v) &: g_off &: ~:(m.full))
    ; g_cw ==> ck
    ; g_rw ==> ck
    ; g_rd ==> ~:ck
    ; K.con g ==> ~:(ck |: st |: co)
    ]
  in
  (* ghost and monitor state, named for reading counterexample traces *)
  List.iter
    [ m.sr, "m_sr"; g.gacc, "g_acc"; g.gk, "g_k"; g.q0dat, "g_q0dat"; g.q0n, "g_q0n"; m.left, "m_left"
    ; g.q1v, "g_q1v"; m.full, "m_full"; g.q0tx, "g_q0tx"; m.cv, "m_cv"; g.gph, "g_ph"; g.gcnt, "g_cnt"
    ; g.gtgt, "g_tgt"; g.gseg, "g_seg"; m.cnt, "m_cnt"; m.pre, "m_pre"; m.ph, "m_ph"; ev.perd, "g_perd"
    ; ev.pech, "g_pech"; g.q0v, "g_q0v"; g.q0s, "g_q0s"; m.erd, "m_erd"; m.ech, "m_ech"; i.wr, "i_wr"
    ; i.op, "i_op"; m.hunt, "m_hunt"; g.ghunt, "g_hunt"; g.gfull, "g_full"; g.q0rep, "g_q0rep"; g.q0keep, "g_q0keep"
    ; m.lend, "m_lend"; ev.lend, "g_lend"; g.xu, "g_xu"; g.mode, "g_mode"; g.q0seg, "g_q0seg"; m.sfol, "m_sfol"; m.cx_pl, "m_cxpl"; g.cpl, "g_cpl"; g.cfresh, "g_cfresh"; g.q0raw, "g_q0raw"; m.cx_s, "m_cxs"; g.cs, "g_cs"; m.cx_dn, "m_cxdn"; g.glvl, "g_lvl"; g.gsel, "g_sel"; g.q0alt, "g_q0alt"; g.q1alt, "g_q1alt"; g.a, "g_a"; g.a2, "g_a2"; g.b, "g_b"; g.b2, "g_b2"; g.q0mon, "g_q0mon"; g.q0last, "g_q0last" ]
    ~f:(fun (x, n) -> ignore (x -- n : Signal.t));
  (* named, so a counterexample trace shows which check fails *)
  let checks =
    List.mapi checks ~f:(fun k c -> c -- Printf.sprintf "check_%d" k)
    @ List.mapi timing ~f:(fun k c -> c -- Printf.sprintf "timing_%d" k)
  in
  let ok = List.reduce_exn checks ~f:( &: ) in
  (* the thread's side *)
  let at_most_one l =
    List.fold l ~init:vdd ~f:(fun acc x ->
      acc &: (x ==> ~:(List.fold l ~init:gnd ~f:(fun o y -> if phys_equal x y then o else o |: y))))
  in
  (* only the bits the class has *)
  let only width present v =
    let absent = List.filter (List.init width ~f:Fn.id) ~f:(fun k -> not (present k)) in
    List.fold absent ~init:vdd ~f:(fun acc k -> acc &: ~:(bit v k))
  in
  (* a valid config: mode word [v] with clock out [c] and the coder [x] *)
  let valid v c x =
    let vb k = bit v k in
    let kinds = [ vb Tport.m_ck; vb Tport.m_stamp; c ] in
    let plain = ~:(List.reduce_exn kinds ~f:( |: )) in
    at_most_one kinds
    &: ((vb Tport.m_rsy |: vb Tport.m_es |: x) ==> plain)
    &: ~:(vb Tport.m_hs &: vb Tport.m_es)
  in
  let con = K.con g in
  let legal =
    (* the bank is the image's: written at the load, before any port runs
       (Bhost section 2), so constant here from the reset on *)
    (i.clear |: (i.bank ==: reg (Reg_spec.create ~clock:i.clock ()) i.bank))
    &: (w_cfg ==> ~:(o.busy))
    &: (cfgw Tport.r_mode ==> (only 16 T.mode_present i.wd &: valid i.wd co con))
    &: (cfgx Tport.x_rnet ==> only 16 T.xrnet_present i.wd)
    &: (cfgx Tport.x_ck ==> (only 16 T.xck_present i.wd &: valid g.mode (bit i.wd Tport.xc_co) con))
    &: (cfgx Tport.x_tick ==> only 16 T.xtick_present i.wd)
    &: (cfgx Tport.x_until ==> only 16 T.xuntil_present i.wd)
    (* the second pair: only on an alt port, its w bits *)
    &: ((cfgx Tport.x_a2 |: cfgx Tport.x_b2) ==> (if p.feat.alt then only 16 (fun k -> k < w) i.wd else gnd))
    &: (cfgx Tport.x_coder ==> (only 16 T.xcoder_present i.wd &: valid g.mode co (bit i.wd Linecoder.xc_on)))
    (* item flags the class has *)
    &: (w_item ==> ((if p.feat.drive then vdd else ~:f_tx) &: (if p.feat.mon then vdd else ~:(f_mon |: f_arb)) &: (if p.feat.tick > 0 || p.feat.coder then vdd else ~:(fb Tport.f_raw))))
    &: (w_item ==> ~:st)
    (* an alt item only on an alt port, a word, in plain timing (the pair
       is a Rate's: not ck, co; tport section 1) *)
    &: ((w_item &: fb Tport.f_alt) ==> (if p.feat.alt then ~:(ck |: co) &: ~:f_seg else gnd))
    (* a shadow word (mon, no tx): only on a shadow port, without arb or
       rep, not in hs mode *)
    &: ((w_item &: f_mon &: ~:f_tx &: ~:f_seg) ==> (if p.feat.shadow then ~:f_arb &: ~:f_rep &: ~:hs else gnd))
    (* a repeating TX word: n = d, no keep, no arbitration *)
    &: ((w_item &: f_tx &: f_rep &: ~:f_seg) ==> (~:f_arb &: ~:f_keep &: (f_n ==:. d - 1)))
    (* ck (section 3): no sample edge within the hold, from a change
       edge to its E_change *)
    &: ((ck &: g_ch &: ~:(g.gseg)) ==> ~:(ev.ed))
    &: ((w_item &: (f_mon |: f_arb)) ==> ~:(ck |: st))
  in
  { O.ok; legal }
;;
end

include Make (struct
    let name = "tport_props"
    let feat = { Tport.all with hs = true; coder = true; odr = true; alt = true; shadow = true; ifol = true }
  end)
