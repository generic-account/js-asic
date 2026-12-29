(* Properties of [Tport] (the timed port), on a small instance: 4-bit
   words, a 3-bit timer, 2 nets, every feature but lanes. All inputs are
   free; [ok] must hold in every cycle after the first ([clear], the
   port's reset, is held in cycle 0); [legal] is assumed (the thread's
   side of the contract, see below).

   The contract is written again here as a ghost model, from the spec in
   hw/src/tport.ml's top comment, in its own terms: items in a 2-place
   queue, a count of reads per word, a shift register of the word, the
   result buffer, the flags, the pin's level and drive, and a timing
   machine that counts cycles up from each event to the next. The ghost
   decides when events are due; [ok] says the port makes exactly those
   events (E_change, E_read) and shows exactly the ghost's pin, ready,
   result and flags:
   1. Exact event times: E_read exactly a cycles after a word's E_change,
      E_change b after a read (a with a Manchester receive), dur after a
      segment's start; with resync, the read a after the re-timing edge,
      the change at it; clocked by a net: a read at each sample edge, a
      change at the change edge (or a after it); from idle, an item
      starts in the first cycle it is eligible (2 cycles after its write)
      and, if it waits for an edge, it is seen.
   2. No lost or duplicated bit while the thread keeps up: items start in
      the order written, each word gets exactly n reads, bit k of a sent
      word is on the pin from its k-th change, a word read is the bits
      read in order, a repeating word repeats (with the last length
      written), a pending item is taken at the head's end.
   3. Flags exactly: under at an E_change with no eligible item after an
      item not marked last; over at a result while one is unread and not
      being read; mis and lost at reads by the readback rule.
   4. Pin and oe: level and drive change only at the spec's events (or
      STOP); oe = drive and, open-drain, the level is 0 (exactly, in
      every cycle; with odr, R6', the port's oe is a flop loaded with that
      value of the next state, so the same check proves the flop equal to
      the gate it replaces: the per-class proofs of the mux packages have
      odr; hw/test/test_tport.ml checks that it is a register).
   5. Clock out (co): ck = cpol except in a word's bit, where it is cpol ^
      cpha from the E_change to the E_read and the opposite from the
      E_read to the next E_change (a function of the timing machine's
      state alone); a late item is a pause (no under); cod, ck_oe.
   6. The line-code table: phases of a or b cycles by the entries, 3
      phases with a sample at phase 0's end; levels (pin, aux = ck) by the
      entries' ops on the level before and the state; the state by the
      LUT; receive: the bit is the d whose expected levels are the samples
      (from the line before the bit), else a violation (mis) and the raw
      read. The model reads the table registers; it is written from the
      spec (section 7), not from the RTL's match registers.
   7. Hunt (hs): an RX word from idle drops reads until the last n read
      (idle_lvl before) equal its data, then has its n reads.
   8. Line features (tport.ml section 9; the instance [Line] below:
      stuff, nrzi, lend, pair, without the table): the bit after k equal
      bits / k ones is a stuff bit (sent as the complement / 0, checked
      on receive: mis), not a data bit; a word whose last data bit
      completes a run ends at that stuff bit; the run spans words and
      restarts at idle and segments; a hunt's matching read counts in it.
      NRZI: the sent level is (rel & the level before) ^ bit ^ inv; a
      read's bit is (rel ? read ^ the line before : read) ^ inv, the line
      before being the last read (idle_lvl while off, a segment's level
      after one). lend: a read of an RX word that sees net[esel] ends it:
      deposit of the bits so far, lost, the queue dropped (an item
      accepted then kept), the port idle. pair: aux = ~level, driven with
      the pin; a segment with mon drives aux = level.
   9. Lookahead (tport.ml section 10; the instance [Ahead], and the class
      proofs of a package with +ahead): ready is the queue's two places
      alone (no hold for a keep word's last bit or a held result); with
      x9 keep, a lend end leaves the pending item queued (and accepts an
      item written then), which starts as if written to the idle port in
      that cycle; a hunting read that sees the net is dropped and the hunt
      starts again from the idle line; a gated segment (seg + rep, F17)
      pending behind a repeating RX word with keep is not taken at the
      word's last read (the word repeats) and starts at the lend end.
   Also: reads from net[rsel] (rnet); mon / arb per item; STOP drops a
   held result.
   Helpers, for induction: the port's registers equal the ghost's (queue
   place, shift register, counts, timer, config).
   The ghost's own terms where the RTL has a trick (rev-tport): the bit
   sent is bit k of the item's data (k the reads done; a repeat restarts
   k), reads go to a register of their own (q's top n bits are the
   result); an edge is the selected source this cycle against that same
   source a cycle before (a mode write switches it); an es RX word waits
   for its edge after any item (from an RX word's last read, else from
   the item's end, released).

   [legal]: config writes only while the port is not busy, of a valid
   mode (at most one of Manchester, clocked, stamp, clock out; resync and
   chars only with none of them; the table not with Manchester, clocked,
   stamp or resync; hs not with chars); items with mon / arb only without
   Manchester, clocked, stamp; no items in stamp mode; a repeating TX
   word of n = d, without keep or arb; clocked: no sample edge within
   the hold (from a change edge to its E_change). [Line]: stuff and rel / inv only in a plain timer,
   pair not with clock out or open drain. Not covered (A/B
   flags, not built): psel, hs1; code_rx = false. *)
open! Base
open Hardcaml
open Signal

(* Parametric in the features (Make): the props of the chip package's
   ports (hw/pkg/pkg.ml) are this module at its classes' features
   (gen.ml: tport for the default chip's uio class, and per package class
   tport_<cls> when the package's classes differ), scaled to d = 4, w = 3,
   2 nets, tick 2; lanes are not covered. *)
module Make (F : sig
    val name : string
    val feat : Tport.features
  end) =
struct
let name = F.name
let d = 4
let w = 3
let lb = 2
let tk = 2 (* the tick select: every cycle, every 2nd, every 4th *)

let p =
  { Tport.d
  ; w
  ; nets = 2
  ; feat = { F.feat with lanes = false; tick = (if F.feat.tick > 0 then tk else 0) }
  ; silicon = false
  }
;;

module T = Tport.Make (struct
    let p = p
  end)

let ft = p.feat

module I = struct
  type 'a t =
    { clock : 'a
    ; clear : 'a
    ; tbase : 'a [@bits 4]
    ; pin_s : 'a
    ; nets : 'a [@bits 2]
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
  let ti =
    { T.I.clock = i.clock
    ; reset = i.clear
    ; tbase = uresize i.tbase 16
    ; pin_s = i.pin_s
    ; lane_s = zero 3
    ; nets = i.nets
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
  (* the bus *)
  let op_is k = i.wr &: (i.op ==:. k) in
  let w_item = op_is Tport.op_item
  and w_cfg = op_is Tport.op_cfg
  and w_stop = op_is Tport.op_stop
  and w_clr = op_is Tport.op_clr in
  let cfgw k = w_cfg &: (sel_bottom i.f 2 ==:. k) in
  let cfgx x = cfgw Tport.r_ext &: (select i.f 8 2 ==:. x) in
  (* the config, as written (absent bits: lanes 15, csel's 7, the
     generator's absent features) *)
  let mask width present =
    of_int ~width (List.fold (List.init width ~f:Fn.id) ~init:0 ~f:(fun acc k ->
      if present k then acc lor (1 lsl k) else acc))
  in
  let gmode = reg spec ~enable:(cfgw Tport.r_mode) (i.wd &: mask 16 T.mode_present) in
  let gxr = reg spec ~enable:(cfgx Tport.x_rnet) (sel_bottom i.wd 3 &: mask 3 T.xrnet_present) in
  let gxc = reg spec ~enable:(cfgx Tport.x_ck) (sel_bottom i.wd 4 &: mask 4 T.xck_present) in
  let gxt = reg spec ~enable:(cfgx Tport.x_tick) (sel_bottom i.wd 2 &: mask 2 T.xtick_present) in
  (* the line features' registers (section 9), as written *)
  let gxs = reg spec ~enable:(cfgx Tport.x_stuff) (sel_bottom i.wd 5 &: mask 5 (fun k -> ft.stuff && k < 5)) in
  let gxl = reg spec ~enable:(cfgx Tport.x_line) (sel_bottom i.wd 7 &: mask 7 T.xline_present) in
  let s_on = bit gxs Tport.xs_on
  and s_eq = bit gxs Tport.xs_eq
  and s_k = select gxs 4 2 in
  let rel = bit gxl Tport.xl_rel
  and inv = bit gxl Tport.xl_inv
  and e_on = bit gxl Tport.xl_end
  and e_sel = bit gxl Tport.xl_esel
  and pair = bit gxl Tport.xl_pair
  and lkeep = bit gxl Tport.xl_keep in
  let rn = bit gxr Tport.xr_rn
  and rsel = bit gxr Tport.xr_rsel
  and co = bit gxc Tport.xc_co
  and cpol = bit gxc Tport.xc_cpol
  and cpha = bit gxc Tport.xc_cpha
  and cod = bit gxc Tport.xc_cod in
  let ga = reg spec ~enable:(cfgw Tport.r_a) (sel_bottom i.wd w) in
  let gb = reg spec ~enable:(cfgw Tport.r_b) (sel_bottom i.wd w) in
  let gm k = bit gmode k in
  let idle_lvl = gm Tport.m_idle_lvl
  and idle_drv = gm Tport.m_idle_drv
  and od = gm Tport.m_od
  and manch = gm Tport.m_manch
  and ck = gm Tport.m_ck
  and nsel = gm Tport.m_nsel
  and csel = gm Tport.m_csel
  and er = gm Tport.m_erise
  and ef = gm Tport.m_efall
  and es = gm Tport.m_es
  and rsy = gm Tport.m_rsy
  and st = gm Tport.m_stamp in
  (* the line-code table, as written *)
  let gtab =
    List.init 3 ~f:(fun k ->
      reg spec ~enable:(cfgx (Tport.x_tab + k)) (sel_bottom i.wd (2 * Tport.e_width) &: mask (2 * Tport.e_width) T.xtab_present))
  in
  let gcode = reg spec ~enable:(cfgx Tport.x_code) (sel_bottom i.wd 6 &: mask 6 T.xcode_present) in
  let code = bit gcode Tport.xt_on
  and k3 = bit gcode Tport.xt_k3
  and glut = select gcode 5 2 in
  (* entry (c, k): phase k's entry for data value c *)
  let ent c k =
    let x = List.nth_exn gtab k in
    mux2 c (select x ((2 * Tport.e_width) - 1) Tport.e_width) (sel_bottom x Tport.e_width)
  in
  let ent_last c = mux2 k3 (ent c 2) (ent c 1) in
  (* a level from an op: (rel & cur) ^ v ^ (xs & s) *)
  let level e field cur s =
    let b k = bit e (field + k) in
    (b 1 &: cur) ^: b 0 ^: (b 2 &: s)
  in
  let len e = bit e Tport.e_len in
  let eq_ a b = a ==: b in
  (* what reads and edges see *)
  let net = mux2 csel (bit i.nets 1) (bit i.nets 0) in
  let netsel = nsel |: ck in
  let esrc = mux2 netsel net i.pin_s in
  let rx = mux2 rn (mux2 rsel (bit i.nets 1) (bit i.nets 0)) (mux2 (netsel &: ~:ck) net i.pin_s) in
  (* an edge: the source this cycle's mode selects, against its own
     level a cycle before (section 2, mode bits 8, 9) *)
  let gpin1 = reg spec i.pin_s
  and gnets1 = reg spec i.nets in
  let geprev = mux2 netsel (mux2 csel (bit gnets1 1) (bit gnets1 0)) gpin1 in
  let rise = esrc &: ~:geprev
  and fall = ~:esrc &: geprev in
  let ed = (er &: rise) |: (ef &: fall)
  and ed_n = (er &: fall) |: (ef &: rise) in
  (* the queue: head (0) and pending (1) *)
  let q0v = wire 1
  and q0s = wire 1
  and q0dat = wire d
  and q0n = wire lb
  and q0tx = wire 1
  and q0keep = wire 1
  and q0last = wire 1
  and q0rep = wire 1
  and q0seg = wire 1
  and q0mon = wire 1
  and q0arb = wire 1
  and q0raw = wire 1
  and q1v = wire 1
  and q1dat = wire d
  and q1n = wire lb
  and q1tx = wire 1
  and q1keep = wire 1
  and q1last = wire 1
  and q1rep = wire 1
  and q1seg = wire 1
  and q1mon = wire 1
  and q1arb = wire 1
  and q1raw = wire 1
  and gy = wire 1
  and gk = wire lb
  and gacc = wire d
  and gres = wire 1
  and gbuf = wire d
  and gn = wire lb
  and glast = wire 1
  and gfl = wire Tport.nflags
  and glvl = wire 1
  and gdrv = wire 1
  and gph = wire 3
  and gcnt = wire (w + 1 + tk)
  and gtgt = wire w
  and gseg = wire 1
  and gsraw = wire 1 (* the current segment counts cycles (f_raw) *)
  and gsp = wire 1 (* in the read phase: the second of two phases before the read *)
  and gs = wire 1 (* the code's state *)
  and gaux = wire 1 (* the aux level (the clock out), in a word *)
  and gpre = wire 1 (* receive: the line level before the bit *)
  and gsm0 = wire 1 (* receive: the line at the end of phase 0 of 3 *)
  and ghunt = wire 1 (* the head RX word is hunting its pattern *)
  and ghist = wire d (* the bits read while hunting, newest at bit 0 *)
  and gline = wire 1 (* nrzi: the line before the next read *)
  and grun = wire 3 (* stuff: the run of equal bits / ones so far *)
  and gpv = wire 1 (* stuff: the last bit (sent or read) *)
  and gstf = wire 1 (* stuff: the head word's current bit is a stuff bit *)
  and gtrl = wire 1 (* stuff: ... the one after its last data bit *)
  and gsame = wire 1 (* pair: the segment drives aux = level *) in
  let gst k = gph ==:. k in
  let g_off = gst Tport.ph_off
  and g_ch = gst Tport.ph_ch
  and g_rd = gst Tport.ph_rd
  and g_rw = gst Tport.ph_rw
  and g_cw = gst Tport.ph_cw in
  let head_in_buf = q0v &: ~:q0s &: gy &: ~:q1v in
  let elig = q0v &: ~:q0s &: ~:head_in_buf in
  (* a keep word in its last bit (not while hunting: no result is near) *)
  let blk = q0v &: q0s &: q0keep &: (gk ==: q0n) &: ~:ghunt in
  (* ahead (section 10): the result has a register of its own, so only
     the queue's places decide ready *)
  let txr = ~:(q1v |: head_in_buf) &: (if ft.ahead then vdd else ~:gres &: ~:blk) in
  let edge_wait = ~:q0seg &: ~:q0tx &: (es |: rsy) in
  let dom = gdrv &: (~:glvl |: (if ft.pair then pair else gnd)) in
  let mrx = manch &: ~:q0tx in
  (* timing: a count of cycles since the event; due at the target times
     the tick (x8: 1, 2^(tk/2), 2^tk; 1 in a raw segment) *)
  let tgt_ext = mux2 (gtgt ==:. 0) (of_int ~width:(w + 1) (1 lsl w)) (uresize gtgt (w + 1)) in
  let tsel = mux2 (gseg &: gsraw) (zero 2) gxt in
  let shifts = [ 0; tk / 2; tk; tk ] in
  let scaled x = mux tsel (List.map shifts ~f:(fun k -> sll (uresize x (w + 1 + tk)) k)) in
  let tgt_sc = scaled tgt_ext in
  let fire = (g_ch |: g_rd) &: (gcnt ==: tgt_sc) in
  let rs = rsy &: ~:ck &: ed &: ~:dom &: ((g_ch &: ~:gseg) |: g_rd) in
  (* es: an RX word after a TX word or a segment waits for its edge from
     that item's end, the pin released *)
  let gpark = g_ch &: fire &: ~:ed &: elig &: ~:q0seg &: ~:q0tx &: es in
  let pech =
    (g_off &: elig &: ~:st &: (~:edge_wait |: ed))
    |: (g_ch &: (fire |: rs) &: ~:gpark)
    |: (g_cw &: ed_n &: (ga ==:. 0))
  in
  (* the table: 3 phases a bit: phase 0's end is a sample, not the read *)
  let gsub = code &: k3 &: g_rd &: fire &: ~:gsp in
  let perd = (g_rd &: fire &: ~:gsub) |: (g_rw &: mux2 ck ed (rise |: fall)) in
  let start = pech &: elig in
  let startseg = start &: q0seg
  and startword = start &: ~:q0seg in
  let nextb = pech &: q0v &: q0s in
  let idle = pech &: ~:elig &: ~:(q0v &: q0s) in
  (* reads *)
  let lost = q0arb &: perd &: q0tx &: gdrv &: glvl &: ~:rx in
  let mis = q0mon &: perd &: q0tx &: gdrv &: (rx ^: glvl) &: ~:(q0arb &: glvl &: ~:rx) in
  let tx' = q0tx &: ~:lost
  and keep' = q0keep |: lost
  and rep' = q0rep |: lost
  and last' = q0last &: ~:lost in
  let q1v' = q1v &: ~:lost in
  (* receive with the table: the bit is the d whose levels (from the level
     before the bit) are the samples; neither: a violation (the raw read) *)
  let fits c =
    let l0 = level (ent c 0) Tport.e_pin gpre gs in
    mux2 k3 (eq_ gsm0 l0 &: eq_ rx (level (ent c 1) Tport.e_pin gsm0 gs)) (eq_ rx l0)
  in
  let fit0 = fits gnd
  and fit1 = fits vdd in
  let gdec = mux2 (fit0 ^: fit1) fit1 rx in
  let gviol = code &: ~:fit0 &: ~:fit1 in
  let mis = mis |: (perd &: q0keep &: gviol) in
  let rxbit0 = mux2 code gdec rx in
  let rxbit = if ft.nrzi then mux2 rel (rx ^: gline) rx ^: inv else rxbit0 in
  (* stuffing: the bit of this bit time (sent, or read), the run after it *)
  let stc = if ft.stuff then s_on else gnd in
  let stf = stc &: gstf in
  let sval = s_eq &: ~:gpv in
  let bit_tx = mux2 stf sval (mux gk (bits_lsb q0dat)) in
  let b_now = mux2 q0tx bit_tx rxbit in
  let run' =
    let inc = mux2 (grun ==:. 7) grun (grun +:. 1) in
    mux2 s_eq (mux2 (b_now ==: gpv) inc (of_int ~width:3 1)) (mux2 b_now inc (zero 3))
  in
  (* lend: the read ends the RX word *)
  let glend = if ft.lend then e_on &: perd &: ~:q0tx &: q0keep &: mux2 e_sel (bit i.nets 1) (bit i.nets 0) else gnd in
  (* ahead with x9 keep (section 10): a read of a hunting word that sees
     the net is no end: the hunt starts again, as from idle *)
  let kp = if ft.ahead && ft.lend then lkeep else gnd in
  let grst = kp &: glend &: ghunt in
  let glend = glend &: ~:grst in
  (* ... and the end keeps the queue *)
  let gdrop = glend &: ~:kp in
  let mis = mis |: (perd &: stf &: ~:q0tx &: (rxbit ^: sval) &: ~:glend) in
  (* the bits read, shifted in at the top (bisa.ml IN: the word in
     q[d-1:d-n]); the bit sent is bit gk of the item's data (a repeat
     sends the same n bits again: gk restarts) *)
  let acc_sh = rxbit @: select gacc (d - 1) 1 in
  (* hunt: reads are not the word's until the last n read (the line before
     the hunt counts as idle_lvl) are the word's data, newest at bit 0 *)
  let hist_new = select ghist (d - 2) 0 @: rxbit in
  let found =
    mux q0n (List.init d ~f:(fun j -> eq_ (sel_bottom hist_new (j + 1)) (sel_bottom q0dat (j + 1))))
  in
  let gmatch = ghunt &: perd &: found &: ~:glend &: ~:grst in
  let perd_d = perd &: ~:ghunt &: ~:stf &: ~:glend in
  (* the last data bit's read ends the word unless a stuff bit is due
     after it (then that stuff bit's read does) *)
  let pend = stc &: (run' ==: s_k) in
  let lastr = (perd_d &: (gk ==: q0n) &: ~:pend) |: (perd &: stf &: gtrl &: ~:glend) in
  (* ahead (F17): a gated segment (seg with rep) behind a repeating RX
     word, with x9 keep, is not taken at the word's last read (it repeats);
     it starts at the lend end, as the pending item there *)
  let ggate = kp &: q1seg &: q1rep &: q0rep &: q0keep &: ~:q0tx &: ~:q0seg in
  let take = lastr &: q1v' &: ~:ggate in
  let rpt = lastr &: ~:take &: rep' in
  (* es (section 3): an RX word after an RX word waits for its edge from
     that word's last read (a repeat, or the pending RX word) *)
  let rearm = lastr &: es &: ~:tx' &: mux2 take (~:q1tx &: ~:q1seg) rep' in
  let tail = lastr &: ~:take &: ~:rep' in
  let stamp_ev = st &: ed in
  let deposit = (lastr &: keep') |: stamp_ev |: glend in
  let over = deposit &: gres &: ~:(i.rd) in
  (* the bus: an item is accepted when ready *)
  (* an item written as lend ends the word goes with the dropped queue *)
  let acc = w_item &: txr &: ~:lost &: ~:gdrop in
  let f_n = sel_bottom i.f lb
  and f_tx = bit i.f Tport.f_tx
  and f_keep = bit i.f Tport.f_keep
  and f_last = bit i.f Tport.f_last
  and f_rep = bit i.f Tport.f_rep
  and f_seg = bit i.f Tport.f_seg
  and f_mon = bit i.f Tport.f_mon
  and f_arb = bit i.f Tport.f_arb
  and f_raw = bit i.f Tport.f_raw
  and f_dat = sel_bottom i.wd d in
  (* the queue after this cycle: the head leaves (a segment as it starts,
     a word at its last read unless it repeats); the pending one moves up;
     an accepted item goes in the first free place *)
  let q1v' = q1v' &: ~:gdrop in
  let pop0 = startseg |: take |: tail |: glend in
  let q0v_a = mux2 pop0 q1v' q0v in
  let q1v_a = q1v' &: ~:pop0 in
  let push0 = acc &: ~:q0v_a
  and push1 = acc &: q0v_a in
  q0v <== reg spec (mux2 w_stop gnd (q0v_a |: push0));
  q1v <== reg spec (mux2 w_stop gnd (q1v_a |: push1));
  (* the head sits in the buffer for a cycle: an item just accepted, or
     (keep) the pending one at a lend end, which starts as if written to
     the idle port then *)
  gy <== reg spec (acc |: (glend &: q1v' &: ~:w_stop));
  (* head fields: from the pending one, from the bus, or updated by a read *)
  let head_from_q1 = pop0 &: q1v' in
  let hsel ~q1 ~bus ~cur = mux2 head_from_q1 q1 (mux2 push0 bus cur) in
  q0dat <== reg spec (hsel ~q1:q1dat ~bus:f_dat ~cur:q0dat);
  q0n <== reg spec (hsel ~q1:q1n ~bus:f_n ~cur:(mux2 rpt gn q0n));
  q0tx <== reg spec (hsel ~q1:q1tx ~bus:f_tx ~cur:(mux2 perd tx' q0tx));
  q0keep <== reg spec (hsel ~q1:q1keep ~bus:f_keep ~cur:(mux2 perd keep' q0keep));
  q0last <== reg spec (hsel ~q1:q1last ~bus:f_last ~cur:(mux2 perd last' q0last));
  q0rep <== reg spec (hsel ~q1:q1rep ~bus:f_rep ~cur:(mux2 perd rep' q0rep));
  q0seg <== reg spec (hsel ~q1:q1seg ~bus:f_seg ~cur:q0seg);
  q0mon <== reg spec (hsel ~q1:q1mon ~bus:f_mon ~cur:q0mon);
  q0arb <== reg spec (hsel ~q1:q1arb ~bus:f_arb ~cur:q0arb);
  q0raw <== reg spec (hsel ~q1:q1raw ~bus:f_raw ~cur:q0raw);
  q0s
  <== reg
        spec
        (mux2 (head_from_q1 |: push0) gnd (mux2 rearm gnd (mux2 startword vdd q0s)));
  let p1 x bus = reg spec ~enable:push1 bus |> fun r -> x <== r in
  p1 q1dat f_dat;
  p1 q1n f_n;
  p1 q1tx f_tx;
  p1 q1keep f_keep;
  p1 q1last f_last;
  p1 q1rep f_rep;
  p1 q1seg f_seg;
  p1 q1mon f_mon;
  p1 q1arb f_arb;
  p1 q1raw f_raw;
  (* the word: reads done, its shift register *)
  gk
  <== reg
        spec
        (mux2
           (head_from_q1 |: push0 |: rpt)
           (zero lb)
           (mux2 (perd_d &: ~:((gk ==: q0n) &: pend)) (gk +:. 1) gk));
  gacc
  <== reg spec (mux2 head_from_q1 q1dat (mux2 push0 f_dat (mux2 perd_d acc_sh gacc)));
  let hs = gm Tport.m_hs in
  let gstart = startword &: hs &: ~:q0tx &: q0keep &: (g_off |: gseg) in
  ghunt <== reg spec (mux2 (w_stop |: gmatch |: glend) gnd (mux2 gstart vdd ghunt));
  (* before the hunt: idle_lvl bits as the line decodes them *)
  let hidle = if ft.nrzi then mux2 rel inv (idle_lvl ^: inv) else idle_lvl in
  ghist <== reg spec (mux2 (gstart |: grst) (repeat hidle d) (mux2 (ghunt &: perd) hist_new ghist));
  gn <== reg spec (mux2 acc f_n gn);
  glast
  <== reg spec (mux2 startseg q0last (mux2 tail last' glast));
  (* results *)
  (* a word ending at a stuff bit or on lend: the data bits so far *)
  let dep_v = mux2 (stf |: glend) gacc acc_sh in
  gbuf <== reg spec (mux2 (deposit &: ~:over) (mux2 stamp_ev (sel_bottom i.tbase d) dep_v) gbuf);
  gres <== reg spec (mux2 w_stop gnd (mux2 (deposit &: ~:over) vdd (mux2 i.rd gnd gres)));
  (* flags *)
  let late = acc &: bit i.f Tport.f_late in
  let set = concat_lsb [ idle &: ~:glast &: ~:co; over; mis; lost |: glend; late ] in
  let clr = mux2 w_clr (sel_bottom i.f Tport.nflags) (zero Tport.nflags) in
  gfl <== reg spec (set |: (gfl &: ~:clr));
  (* the pin *)
  let word_ev = startword |: nextb in
  (* the bit that a bit time starting now sends: a stuff bit when the run
     is complete *)
  let stf_next = stc &: (grun ==: s_k) in
  let bit0 = mux2 stf_next sval (mux gk (bits_lsb q0dat)) in
  let dg = q0tx &: bit0 in
  let cell = if ft.nrzi then (rel &: glvl) ^: bit0 ^: inv else bit0 in
  glvl
  <== reg
        spec
        (priority_select_with_default
           ~default:glvl
           [ { With_valid.valid = w_stop |: (idle &: ~:gseg) |: glend |: gpark; value = idle_lvl }
           ; { valid = startseg; value = q0keep }
           ; { valid = word_ev
             ; value =
                 mux2 q0tx (mux2 code (level (ent dg 0) Tport.e_pin glvl gs) (cell ^: manch)) idle_lvl
             }
           ; { valid = perd &: manch &: q0tx; value = bit0 }
           ; { valid = gsub &: q0tx; value = level (ent dg 1) Tport.e_pin glvl gs }
           ; { valid = perd &: code &: q0tx; value = level (ent_last dg) Tport.e_pin glvl gs }
           ]);
  gdrv
  <== reg
        spec
        (priority_select_with_default
           ~default:gdrv
           [ { With_valid.valid = w_stop |: (idle &: ~:gseg) |: glend; value = idle_drv }
           ; { valid = gpark; value = gnd }
           ; { valid = start |: nextb; value = q0tx }
           ]);
  (* the timing machine *)
  let phc k = of_int ~width:3 k in
  let one = of_int ~width:(w + 1 + tk) 1 in
  let ab e = mux2 (len e) gb ga in
  let cw_load = g_cw &: ed_n &: ~:(ga ==:. 0) in
  let rd_restart = g_rd &: rs &: ~:fire in
  gph
  <== reg
        spec
        (priority_select_with_default
           ~default:gph
           [ { With_valid.valid = w_stop |: glend |: gpark; value = phc Tport.ph_off }
           ; { valid = startseg; value = phc Tport.ph_ch }
           ; { valid = word_ev; value = mux2 (ck |: mrx) (phc Tport.ph_rw) (phc Tport.ph_rd) }
           ; { valid = idle; value = phc Tport.ph_off }
           ; { valid = cw_load; value = phc Tport.ph_ch }
           ; { valid = perd
             ; value =
                 mux2 rearm (phc Tport.ph_off) (mux2 ck (phc Tport.ph_cw) (phc Tport.ph_ch))
             }
           ]);
  gcnt
  <== reg
        spec
        (mux2
           (startseg |: word_ev |: cw_load |: perd |: rd_restart |: gsub)
           one
           (mux2 (g_ch |: g_rd) (gcnt +:. 1) gcnt));
  gtgt
  <== reg
        spec
        (priority_select_with_default
           ~default:gtgt
           [ { With_valid.valid = startseg; value = sel_bottom q0dat w }
           ; { valid = word_ev; value = mux2 code (ab (ent dg 0)) ga }
           ; { valid = cw_load |: rd_restart; value = ga }
           ; { valid = gsub; value = ab (ent dg 1) }
           ; { valid = perd; value = mux2 code (ab (ent_last dg)) (mux2 mrx ga gb) }
           ]);
  gseg <== reg spec (mux2 (w_stop |: gpark) gnd (mux2 pech startseg gseg));
  gsraw <== reg spec (mux2 pech (startseg &: q0raw) gsraw);
  gsp <== reg spec (mux2 (word_ev |: perd |: w_stop) gnd (mux2 gsub vdd gsp));
  (* the clock's level: cpol outside a word's bits; in them the table's aux
     (code), or by the timing machine's state alone (co) *)
  let in_bit = g_rd |: (g_ch &: ~:gseg) in
  let ck_lvl =
    mux2 in_bit (mux2 code gaux (cpol ^: (co &: ((g_rd &: cpha) |: (g_ch &: ~:gseg &: ~:cpha))))) cpol
  in
  gaux
  <== reg
        spec
        (priority_select_with_default
           ~default:gaux
           [ { With_valid.valid = word_ev; value = level (ent dg 0) Tport.e_aux ck_lvl gs }
           ; { valid = gsub; value = level (ent dg 1) Tport.e_aux ck_lvl gs }
           ; { valid = perd; value = level (ent_last dg) Tport.e_aux ck_lvl gs }
           ]);
  gs
  <== reg
        spec
        (mux2
           (w_stop |: (idle &: ~:gseg))
           gnd
           (mux2 (code &: perd) (mux (mux2 q0tx bit0 gdec @: gs) (bits_lsb glut)) gs));
  gpre
  <== reg
        spec
        (priority_select_with_default
           ~default:gpre
           [ { With_valid.valid = startword &: (g_off |: gseg); value = rx }
           ; { valid = perd; value = level (ent_last gdec) Tport.e_pin rx gs }
           ]);
  gsm0 <== reg spec (mux2 gsub rx gsm0);
  (* the line features' state *)
  let idle_ev = w_stop |: (idle &: ~:gseg) |: glend in
  let counted = perd &: (~:ghunt |: gmatch) in
  gline <== (if ft.nrzi then reg spec (mux2 grst idle_lvl (mux2 perd rx (mux2 g_off idle_lvl (mux2 startseg q0keep gline)))) else gnd);
  grun <== reg spec (mux2 (idle_ev |: startseg) (zero 3) (mux2 (stc &: counted) run' grun));
  gpv <== (if ft.stuff then reg spec (mux2 counted b_now gpv) else gnd);
  gstf <== reg spec (mux2 (idle_ev |: startseg) gnd (mux2 word_ev stf_next gstf));
  gtrl
  <== reg
        spec
        (mux2 idle_ev gnd (mux2 perd (perd_d &: (gk ==: q0n) &: pend) (mux2 (head_from_q1 |: push0) gnd gtrl)));
  gsame <== (if ft.pair then reg spec (mux2 (w_stop |: glend) gnd (mux2 pech (startseg &: q0mon) gsame)) else gnd);
  (* ---------------- the checks ---------------- *)
  let eq a b = a ==: b in
  let checks =
    [ (* 1. events exactly when due *)
      eq m.ech pech
    ; eq m.erd perd
    ; perd ==> (q0v &: q0s &: ~:q0seg)
    ; (* 2, 3: ready, results, flags *)
      eq o.txr txr
    ; eq o.rxv gres
    ; gres ==> eq o.q gbuf
    ; eq o.flags gfl
    ; (* 4. the pin *)
      eq m.lvl glvl
    ; eq m.drv gdrv
    ; eq o.pin_o (glvl &: ~:od)
    ; eq o.pin_oe (gdrv &: ~:(od &: glvl))
    ; (* 5. the clock out: cpol except in a word's bit (co): cpha from its
         E_change to its E_read, ~cpha from the E_read to the next E_change *)
      eq o.ck_o (if ft.pair then mux2 pair (glvl ^: ~:(gseg &: gsame)) (ck_lvl &: ~:cod) else ck_lvl &: ~:cod)
    ; eq o.ck_oe (if ft.pair then mux2 pair gdrv ((co |: code) &: ~:(cod &: ck_lvl)) else (co |: code) &: ~:(cod &: ck_lvl))
    ; (* 8. the line features' helpers *)
      eq m.xline gxl
    ; eq m.xstuff gxs
    ; eq m.rprev gline
    ; eq m.run grun
    ; eq m.prv gpv
    ; eq m.stf gstf
    ; eq m.trl gtrl
    ; gtrl ==> (q0v &: q0s &: (gk ==: q0n) &: (grun ==: s_k))
    ; (* the trailing stuff bit's bit time is a stuff bit's *)
      (gtrl &: g_rd) ==> gstf
    ; ghunt ==> ~:gtrl
    ; (q0v &: q0s &: ~:stc) ==> ~:(gstf |: gtrl)
    ; eq m.same gsame
    ; (if ft.ahead then vdd else ~:(m.full &: m.res))
    ; eq m.hrst grst
    ; (* helpers: the port's registers are the ghost's *)
      eq m.cv (q0v &: ~:head_in_buf)
    ; eq m.full (q1v |: head_in_buf)
    ; q1v ==> q0v
    ; m.cv ==> eq m.cs q0s
    ; (* a repeating TX word with its trailing stuff bit pending: its bits
         all sent, the register rotated back to its data (none pending:
         else it will not repeat) *)
      (gtrl &: q0tx &: q0rep &: ~:q1v) ==> eq m.sr q0dat
    ; (m.cv &: ~:(gtrl &: q0tx &: q0rep))
      ==> mux2
            (q0rep &: q0tx &: ~:q0seg)
            (* a repeating TX word (n = d): its bits from bit gk, rotating
               (only the unsent ones while an item is pending: it will
               not repeat) *)
            (concat_lsb
               (List.init d ~f:(fun j ->
                  let jj = of_int ~width:(lb + 1) j in
                  let k = uresize gk (lb + 1)
                  and n1 = uresize q0n (lb + 1) in
                  let s = jj +: k in
                  let s' = mux2 (s >: n1) (s -: n1 -:. 1) s in
                  let low =
                    (jj <=: n1)
                    &: (q1v ==> (s <=: n1))
                    ==> (bit m.sr j ==: mux (sel_bottom s' lb) (bits_lsb q0dat))
                  in
                  low))
             ==:. -1)
            (eq m.sr gacc)
    ; (q0v &: q0tx &: q0rep &: ~:q0seg) ==> (~:q0arb &: ~:q0keep &: (q0n ==:. d - 1))
    ; (q1v &: q1tx &: q1rep &: ~:q1seg) ==> (~:q1arb &: ~:q1keep &: (q1n ==:. d - 1))
    ; (* the last item accepted is the pending one, or else a repeating TX
         head (its n reloads from it) *)
      q1v ==> eq gn q1n
    ; (q0v &: ~:q1v &: q0tx &: q0rep &: ~:q0seg) ==> eq gn q0n
    ; (* a TX word that does not repeat: its unsent bits are in the reads'
         register below the reads (its data shifted by the reads done; a
         trailing stuff bit pending: all sent, k stays at n) *)
      (q0v &: q0tx &: ~:q0rep &: ~:gtrl)
      ==> (concat_lsb
             (List.init d ~f:(fun j ->
                let s = uresize gk (lb + 1) +:. j in
                (s <:. d) ==> (bit gacc j ==: mux (sel_bottom s lb) (bits_lsb q0dat))))
           ==:. -1)
    ; m.cv
      ==> (eq m.k_tx q0tx
           &: eq m.k_keep q0keep
           &: eq m.k_last q0last
           &: eq m.k_rep q0rep
           &: eq m.k_seg q0seg
           &: eq m.k_mon q0mon
           &: eq m.k_arb q0arb
           &: eq m.k_raw q0raw)
    ; m.cv ==> eq m.left (q0n -: gk)
    ; (q0v &: q0s) ==> (~:q0seg &: (gk <=: q0n))
    ; m.full ==> eq m.buf (mux2 q1v q1dat q0dat)
    ; m.full
      ==> (eq m.b_tx (mux2 q1v q1tx q0tx)
           &: eq m.b_keep (mux2 q1v q1keep q0keep)
           &: eq m.b_last (mux2 q1v q1last q0last)
           &: eq m.b_rep (mux2 q1v q1rep q0rep)
           &: eq m.b_seg (mux2 q1v q1seg q0seg)
           &: eq m.b_mon (mux2 q1v q1mon q0mon)
           &: eq m.b_arb (mux2 q1v q1arb q0arb)
           &: eq m.b_raw (mux2 q1v q1raw q0raw)
           &: eq m.b_n (mux2 q1v q1n q0n))
    ; eq m.b_n gn
    ; (~:(m.cv) &: ~:(m.ph ==:. Tport.ph_off)) ==> eq m.k_last glast
    ; gres ==> eq m.qr gbuf
    ; eq m.ph gph
    ; eq m.sg gseg
    ; gseg ==> g_ch
    ; (* no word has started while a segment times (a segment can now
         outlast the induction depth: with the tick, 4 x 8 cycles) *)
      gseg ==> ~:(q0v &: q0s)
    ; (* the timer and the prescaler: gcnt - 1 cycles since the load are
         (T - cnt) ticks and pre's low bits *)
      (g_ch |: g_rd)
      ==> (let gq = gcnt -:. 1 in
           let sh k = sel_bottom (srl gq k) w in
           let lowm k = if k = 0 then vdd else sel_bottom gq k ==: sel_bottom m.pre k in
           eq (mux tsel (List.map shifts ~f:sh)) (gtgt -: m.cnt)
           &: mux tsel (List.map shifts ~f:lowm)
           &: (gcnt >=:. 1)
           &: (gcnt <=: tgt_sc))
    ; eq m.xtick gxt
    ; gseg ==> eq m.sraw gsraw
    ; eq m.eprev geprev
    ; eq m.mode gmode
    ; eq m.xrnet gxr
    ; eq m.xck gxc
    ; eq m.cph (ck_lvl ^: cpol)
    ; co ==> ~:(manch |: ck |: st |: es |: rsy)
    ; (let xs = uresize gxs 16 and xl = uresize gxl 16 in
       ((bit xs Tport.xs_on |: bit xl Tport.xl_rel |: bit xl Tport.xl_inv) ==> ~:(manch |: ck |: st))
       &: (bit xs Tport.xs_on ==> (select xs (Tport.xs_k + 2) Tport.xs_k <>:. 0))
       &: (bit xl Tport.xl_pair ==> ~:(co |: gm Tport.m_od)))
    ; code ==> ~:(manch |: ck |: st |: rsy)
    ; ~:(gm Tport.m_hs &: es)
    ; (* 6. the table's helpers *)
      eq m.sp gsp
    ; gsp ==> (g_rd &: code &: k3)
    ; eq m.cst gs
    ; (code &: in_bit) ==> eq m.rl (mux2 (g_rd &: gsp) gsm0 gpre)
    ; (code &: g_rd &: ~:gsp) ==> (m.m0 &: m.m1)
    ; (code &: g_rd &: gsp)
      ==> (eq m.m0 (eq_ gsm0 (level (ent gnd 0) Tport.e_pin gpre gs))
           &: eq m.m1 (eq_ gsm0 (level (ent vdd 0) Tport.e_pin gpre gs)))
    ; concat_lsb m.xtab ==: concat_lsb gtab
    ; (* 7. the hunt's helpers *)
      eq m.hunt ghunt
    ; (q0v &: ~:q0s &: gm Tport.m_hs) ==> eq gacc q0dat
    ; ghunt
      ==> (eq m.hh ghist
           &: (gk ==:. 0)
           &: eq gacc q0dat
           &: q0v
           &: q0s
           &: ~:q0tx
           &: q0keep
           &: ~:q0seg)
    ; eq m.xcode gcode
    ; eq m.a ga
    ; eq m.b gb
    ; eq m.res gres
    ; (g_rd |: g_rw) ==> (q0v &: q0s &: ~:q0seg)
    ; (g_cw &: q0v &: q0s) ==> ~:q0seg
    ; (q0v &: ~:q0s) ==> (gk ==:. 0)
    ; (q0v &: ~:q0s &: q0seg) ==> eq gacc q0dat
    ; gy ==> q0v
    ; st ==> (~:q0v &: g_off &: ~:(m.full))
    ; g_cw ==> ck
    ; g_rw ==> (ck |: mrx)
    ; g_rd ==> ~:(ck |: mrx)
    ]
  in
  (* ghost and monitor state, named for reading counterexample traces *)
  List.iter
    [ m.sr, "m_sr"; gacc, "g_acc"; gk, "g_k"; q0dat, "g_q0dat"; q0n, "g_q0n"; m.left, "m_left"; q1v, "g_q1v"; m.full, "m_full"; q0tx, "g_q0tx"; m.k_tx, "m_k_tx"; q0keep, "g_q0keep"; m.k_keep, "m_k_keep"; q0last, "g_q0last"; m.k_last, "m_k_last"; q0rep, "g_q0rep"; m.k_rep, "m_k_rep"; q0seg, "g_q0seg"; m.k_seg, "m_k_seg"; q0mon, "g_q0mon"; m.k_mon, "m_k_mon"; q0arb, "g_q0arb"; m.k_arb, "m_k_arb"; q0raw, "g_q0raw"; m.k_raw, "m_k_raw"; m.cv, "m_cv"; m.lost_now, "m_lost"; gpre, "g_pre"; gsm0, "g_sm0"; gsp, "g_sp"; gph, "g_ph"; gcnt, "g_cnt"; gtgt, "g_tgt"; gseg, "g_seg"; tsel, "g_tsel"; m.rl, "m_rl"; m.cnt, "m_cnt"; m.pre, "m_pre"; m.ph, "m_ph"; m.sp, "m_sp"; code, "g_code"; k3, "g_k3"; perd, "g_perd"; pech, "g_pech"; gsub, "g_sub"; m.esub, "m_esub"; rx, "g_rx"; q0v, "g_q0v"; q0s, "g_q0s"; m.erd, "m_erd"; m.ech, "m_ech"; i.wr, "i_wr"; i.op, "i_op"; gtrl, "g_trl"; gstf, "g_stf"; m.trl, "m_trl"; m.stf, "m_stf"; grun, "g_run"; m.run, "m_run"; gfl, "g_fl"; o.flags, "o_flags"; glend, "g_lend"; m.lend_now, "m_lend"; pend, "g_pend"; w_stop, "g_wstop"; take, "g_take"; tail, "g_tail"; startseg, "g_startseg"; lastr, "g_lastr"; glvl, "g_lvl"; m.lvl, "m_lvl"; gpv, "g_pv"; m.prv, "m_prv"; s_k, "g_sk"; s_eq, "g_seq"; stf_next, "g_stfn"; gdrv, "g_drv"; m.drv, "m_drv"; word_ev, "g_wordev"; manch, "g_manch"; code, "g_code2"; ghunt, "g_hunt"; m.hunt, "m_hunt" ]
    ~f:(fun (x, n) -> ignore (x -- n : Signal.t));
  (* named, so a counterexample trace shows which check fails *)
  let checks = List.mapi checks ~f:(fun k c -> c -- Printf.sprintf "check_%d" k) in
  let ok = List.reduce_exn checks ~f:( &: ) in
  (* the thread's side *)
  let at_most_one l =
    List.fold l ~init:vdd ~f:(fun acc x ->
      acc &: (x ==> ~:(List.fold l ~init:gnd ~f:(fun o y -> if phys_equal x y then o else o |: y))))
  in
  (* a valid config: mode word [v] with clock out [c] *)
  let valid v c t =
    let vb k = bit v k in
    let kinds = [ vb Tport.m_manch; vb Tport.m_ck; vb Tport.m_stamp; c ] in
    let plain = ~:(List.reduce_exn kinds ~f:( |: )) in
    at_most_one kinds
    &: ((vb Tport.m_rsy |: vb Tport.m_es) ==> plain)
    &: (t ==> ~:(vb Tport.m_manch |: vb Tport.m_ck |: vb Tport.m_stamp |: vb Tport.m_rsy))
    &: ~:(vb Tport.m_hs &: vb Tport.m_es)
  in
  (* the line features: stuff and rel / inv in a plain timer (clock out
     allowed); pair not with clock out or open drain *)
  let line_ok v c s l =
    let vb k = bit v k in
    ((bit s Tport.xs_on |: bit l Tport.xl_rel |: bit l Tport.xl_inv) ==> ~:(vb Tport.m_manch |: vb Tport.m_ck |: vb Tport.m_stamp))
    &: (bit s Tport.xs_on ==> (select s (Tport.xs_k + 2) Tport.xs_k <>:. 0))
    &: (bit l Tport.xl_pair ==> ~:(c |: vb Tport.m_od))
  in
  let wd_m width present = i.wd &: uresize (mask width present) 16 in
  let co_w = mux2 (cfgx Tport.x_ck) (bit (wd_m 4 T.xck_present) Tport.xc_co) co in
  let mode_w = mux2 (cfgw Tport.r_mode) i.wd gmode in
  let xs_w = mux2 (cfgx Tport.x_stuff) (wd_m 5 (fun k -> ft.stuff && k < 5)) (uresize gxs 16) in
  let xl_w = mux2 (cfgx Tport.x_line) (wd_m 6 T.xline_present) (uresize gxl 16) in
  let legal =
    (w_cfg ==> ~:(o.busy))
    &: (cfgw Tport.r_mode ==> valid i.wd co code)
    &: (cfgx Tport.x_ck ==> valid gmode (bit (i.wd &: uresize (mask 4 T.xck_present) 16) Tport.xc_co) code)
    &: (cfgx Tport.x_code ==> valid gmode co (bit (i.wd &: uresize (mask 6 T.xcode_present) 16) Tport.xt_on))
    &: (w_item ==> ~:st)
    (* a repeating TX word: n = d, no keep, no arbitration *)
    &: ((w_item &: f_tx &: f_rep &: ~:f_seg) ==> (~:f_arb &: ~:f_keep &: (f_n ==:. d - 1)))
    (* ck (section 3): no sample edge within the hold, from a change
       edge to its E_change *)
    &: ((ck &: g_ch &: ~:gseg) ==> ~:ed)
    &: ((w_item &: (f_mon |: f_arb)) ==> ~:(manch |: ck |: st))
    &: (w_cfg ==> line_ok mode_w co_w xs_w xl_w)
  in
  { O.ok; legal }
;;
end

include Make (struct
    let name = "tport_props"
    let feat = { Tport.all with code = true; hs = true }
  end)

(* ---- F2 line ---- *)
(* the line features (section 9) with everything else but lanes and the
   table *)
module Line = Make (struct
    let name = "tport_line_props"
    let feat = { Tport.all with hs = true; stuff = true; nrzi = true; lend = true; pair = true }
  end)
(* ---- end F2 ---- *)

(* ---- F8 + F9 ahead ---- *)
(* the lookahead (section 10: the result register, x9 keep) on the line
   instance's features *)
module Ahead = Make (struct
    let name = "tport_ahead_props"
    let feat = { Tport.all with hs = true; stuff = true; nrzi = true; lend = true; pair = true; ahead = true }
  end)
(* ---- end F8 + F9 ---- *)
