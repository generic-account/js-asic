(* A port's contract as a pure next-state function: the one executable
   definition of what a core port (core.ml: items on one pin under a
   coder) does, cycle by cycle. It is hw/src/tport.ml's sections 2-3 in
   the terms of the proofs' ghost (hw/src/tport_props.ml): a 2-place item
   queue, the reads done per word, the reads' register, the result
   buffer, the flags, the pin's level and drive, and a timing machine
   that counts cycles up from each event to the next.

   A functor over Hardcaml.Comb.S with no OCaml control flow on values:
   the interpreter runs it over Bits; over Signal it is a ghost the RTL
   port can be proved to refine (the later formal link: tport_props
   with this as its ghost).

   One [step] is one cycle. Inputs: the port's bus command of the cycle
   (tport.ml section 2: wr, op, f, wd; rd takes the result), the pin's
   synchronised level [pin_s] (the pad 2 cycles ago), the 4 nets
   (synchronised: other pins, or condition entry levels), the time base,
   and the coder bank (chip config). Outputs (functions of the state
   alone): pin_o, pin_oe, ck_o, ck_oe (the clock out, or the coder's aux
   pin), txr, rxv, q (the result), flags, busy.

   What it covers (at d = 16, w = 12, tick 8, 4 nets):
   - items: words (n, tx = drive, keep = read, mon / arb, rep, last, raw:
     with the coder, cells not bits) and segments (level, drive, count;
     raw: cycles whatever the tick); the queue (one current, one
     pending), txr, results (rxv, over), the flags under over mis lost
     late; STOP and CLR;
   - timing: plain (a, b, the tick select x8), ck (clocked by net[csel],
     the sample edge, a = the hold), co (the clock out: cpol, cpha, cod;
     a late item is a pause), stamp (each selected edge's tbase is a
     result), es (start on edge, re-armed), rsy (re-timing edges; with
     [rsy_new], an edge in the read's own cycle re-times that read:
     linecode-2.md section 6), hs (an RX word from idle hunts its
     pattern), rnet (reads from net[rsel]), od, idle level and drive;
   - until (x9, not in the RTL yet: F2 lend with F9 keep and F17): a
     repeating RX word ends at a read that sees net[esel] high (that read
     is no bit of it; its bits so far, if any, are deposited as a result,
     newest at q[d-1]); while it is current a queued item does not end it
     (the gated rule), and that item starts at the end as an item written
     to the idle port in the cycle of that read (its E_change 2 later);
     with nothing queued the port goes idle (pin to idle, as STOP);
   - a segment that follows net 3 (f[13], core Seg `Follow: net 3 is
     the entry's level): its level is the net's each cycle (a cycle later);
   - the coder (x15, Linecoder.Step: the one step): each E_change steps
     a cell (the pin's level, the aux on ck), each E_read takes or emits
     a bit; a word owns its constant cells after its last bit up to the
     next data cell or an end row (the step's [stop] of the next row);
     raw words bypass it; a violation read sets mis. x15 off: NRZ (the
     tport of today, which is what the RTL is compared on).
   Not covered: lanes, Manchester mode (manch: the coder replaces it),
   the code table x2..x5 (replaced by the coder), stuff, psel, ahead's
   result register. Bit order (msb) is the caller's (Bisa_sem's out_word
   and align).

   Legal use (the thread's side, tport.ml section 2): CFG only while not
   busy; at most one of ck, stamp, co; rsy and es only without them; hs
   not with es; mon / arb not with ck or stamp; no items in stamp mode;
   a repeating TX word has n = d, no keep, no arb. *)

module Tport = Js_asic.Tport

type params = {
  d : int; (* 16 *)
  w : int; (* the timer, 12 *)
  tk : int; (* the tick select's prescaler bits, 8 (0: none) *)
  sb : int; (* the coder's state bits (Linecoder.sb_of_rows) *)
  rows : int; (* the bank's rows *)
  rsy_new : bool; (* the resync rule of linecode-2.md section 6 (the RTL's since tport 4) *)
}

let default = { d = 16; w = 12; tk = 8; sb = 3; rows = 8; rsy_new = true }

(* the RTL's rule (Tport version 4: the new resync rule; version 3 had
   rsy_new = false, [v3]) *)
let rtl = default
let v3 = { default with rsy_new = false }

(* the until register (x9 here; tier2's x9 is the line register):
   bit 0 on, 2:1 esel *)
let x_until = 9
let xu_on = 0
let xu_esel = 1

(* the coder's port word (Linecoder.port_word) *)
let x_coder = 15

(* f[13], beyond the RTL's bus: a segment's level follows net 3 (core
   Seg `Follow) while it is current, and holds its last value after *)
let f_follow = 13

(* phases (tport.ml) *)
let ph_off = 0
let ph_ch = 1
let ph_rd = 2
let ph_cw = 4

module Make (C : Hardcaml.Comb.S) = struct
  open C

  type state = {
    (* config *)
    mode : t; (* 16 *)
    xr : t; (* 3: rn, rsel *)
    xc : t; (* 4: co, cpol, cpha, cod *)
    xt : t; (* 2: the tick select *)
    xu : t; (* 3: until on, esel *)
    xcd : t; (* 11: the coder's port word *)
    a : t; (* w *)
    b : t; (* w *)
    (* the queue: head (0), pending (1) *)
    q0v : t; q0s : t; q0dat : t; q0n : t; q0tx : t; q0keep : t; q0last : t; q0rep : t; q0seg : t; q0mon : t; q0arb : t; q0raw : t; q0fol : t;
    q1v : t; q1dat : t; q1n : t; q1tx : t; q1keep : t; q1last : t; q1rep : t; q1seg : t; q1mon : t; q1arb : t; q1raw : t; q1fol : t;
    gy : t; (* an item was accepted last cycle *)
    gk : t; (* the bits taken by the current word *)
    gfull : t; (* the current word has taken its n bits (its constant cells run) *)
    gacc : t; (* the reads, shifted in at the top *)
    gres : t; (* a result is held *)
    gbuf : t; (* the result *)
    gn : t; (* the n of the last item accepted (a repeat's) *)
    glast : t; (* the last item that ended had last *)
    gfl : t; (* flags, 5 *)
    glvl : t; gdrv : t; (* the pin *)
    gph : t; (* 3 *)
    gcnt : t; (* w + 1 + tk *)
    gtgt : t; (* w *)
    gseg : t; gsraw : t; gfol : t; (* the current segment follows net 3 *)
    ghunt : t; ghist : t;
    (* the coder: state, the previous cell's level, the aux, fresh *)
    cs : t; cpl : t; caux : t; cfresh : t;
    (* the edge history *)
    pin1 : t; nets1 : t;
  }

  type inputs = {
    wr : t; op : t; (* 2 *) f : t; (* 13 *) wd : t; (* 16 *) rd : t;
    pin_s : t; nets : t; (* 4 *) tbase : t; (* 16 *)
    bank : t list; (* rows x Linecoder.row_w ~sb *)
  }

  type outputs = { pin_o : t; pin_oe : t; ck_o : t; ck_oe : t; txr : t; rxv : t; q : t; flags : t; busy : t }

  let lb p = Base.Int.ceil_log2 p.d

  let reset p =
    let z n = zero n in
    let lb = lb p in
    { mode = z 16; xr = z 3; xc = z 4; xt = z 2; xu = z 3; xcd = z 11; a = z p.w; b = z p.w;
      q0v = gnd; q0s = gnd; q0dat = z p.d; q0n = z lb; q0tx = gnd; q0keep = gnd; q0last = gnd; q0rep = gnd; q0seg = gnd; q0mon = gnd; q0arb = gnd; q0raw = gnd; q0fol = gnd;
      q1v = gnd; q1dat = z p.d; q1n = z lb; q1tx = gnd; q1keep = gnd; q1last = gnd; q1rep = gnd; q1seg = gnd; q1mon = gnd; q1arb = gnd; q1raw = gnd; q1fol = gnd;
      gy = gnd; gk = z lb; gfull = gnd; gacc = z p.d; gres = gnd; gbuf = z p.d; gn = z lb; glast = gnd; gfl = z 5; glvl = gnd; gdrv = gnd;
      gph = z 3; gcnt = z (p.w + 1 + p.tk); gtgt = z p.w; gseg = gnd; gsraw = gnd; gfol = gnd; ghunt = gnd; ghist = z p.d;
      cs = z p.sb; cpl = gnd; caux = gnd; cfresh = vdd; pin1 = gnd; nets1 = z 4 }

  (* the first valid value, else [default] *)
  let prio ~default l = List.fold_right (fun (v, x) acc -> mux2 v x acc) l default

  let m s k = bit s.mode k
  let cod s = bit s.xc 3
  let cpol s = bit s.xc 1
  let co s = bit s.xc 0
  let con s = bit s.xcd Linecoder.xc_on

  (* the clock's (or aux's) level: cpol outside a word's bits; in them the
     coder's aux, or by the timing machine's state (co) *)
  let ck_lvl s =
    let g_rd = s.gph ==:. ph_rd and g_ch = s.gph ==:. ph_ch in
    let in_bit = g_rd |: (g_ch &: ~:(s.gseg)) in
    let cpha = bit s.xc 2 in
    mux2 in_bit (mux2 (con s) s.caux (cpol s ^: (co s &: ((g_rd &: cpha) |: (g_ch &: ~:(s.gseg) &: ~:cpha))))) (cpol s)

  let outputs s =
    let od = m s Tport.m_od in
    let ck = ck_lvl s in
    { pin_o = s.glvl &: ~:od;
      pin_oe = s.gdrv &: ~:(od &: s.glvl);
      ck_o = ck &: ~:(cod s);
      ck_oe = (co s |: (con s &: s.gdrv)) &: ~:(cod s &: ck);
      (* not while the buffer is full, a result is held, or a keep word
         is in its last bit (the result needs the buffer) *)
      txr =
        ~:(s.q1v |: (s.q0v &: ~:(s.q0s) &: s.gy &: ~:(s.q1v)))
        &: ~:(s.gres)
        &: ~:(s.q0v &: s.q0s &: s.q0keep &: ((s.gk ==: s.q0n) |: s.gfull) &: ~:(s.ghunt));
      rxv = s.gres;
      q = s.gbuf;
      flags = s.gfl;
      busy = s.q0v |: s.q1v |: ~:(s.gph ==:. ph_off) }

  module Step = Linecoder.Step (C)

  let step p (s : state) (i : inputs) : state =
    let d = p.d and w = p.w and tk = p.tk and lb = lb p in
    (* the bus *)
    let op_is k = i.wr &: (i.op ==:. k) in
    let w_item = op_is Tport.op_item and w_cfg = op_is Tport.op_cfg and w_stop = op_is Tport.op_stop and w_clr = op_is Tport.op_clr in
    let cfgw k = w_cfg &: (sel_bottom i.f 2 ==:. k) in
    let cfgx x = cfgw Tport.r_ext &: (select i.f 8 2 ==:. x) in
    (* the config this cycle (a write applies from the next) *)
    let idle_lvl = m s Tport.m_idle_lvl and idle_drv = m s Tport.m_idle_drv in
    let ck = m s Tport.m_ck and nsel = m s Tport.m_nsel and csel = select s.mode 7 6 in
    let er = m s Tport.m_erise and ef = m s Tport.m_efall in
    let es = m s Tport.m_es and rsy = m s Tport.m_rsy and st = m s Tport.m_stamp and hs = m s Tport.m_hs in
    let rn = bit s.xr 0 and rsel = select s.xr 2 1 in
    let co = co s in
    let con = con s in
    let un = bit s.xu xu_on and esel = select s.xu 2 1 in
    let netb k = mux k (bits_lsb i.nets) in
    (* what reads and edges see *)
    let net = netb csel in
    let netsel = nsel |: ck in
    let esrc = mux2 netsel net i.pin_s in
    let rx = mux2 rn (netb rsel) (mux2 (netsel &: ~:ck) net i.pin_s) in
    let eprev = mux2 netsel (mux csel (bits_lsb s.nets1)) s.pin1 in
    let rise = esrc &: ~:eprev and fall = ~:esrc &: eprev in
    let ed = (er &: rise) |: (ef &: fall) and ed_n = (er &: fall) |: (ef &: rise) in
    let g_off = s.gph ==:. ph_off and g_ch = s.gph ==:. ph_ch and g_rd = s.gph ==:. ph_rd and g_cw = s.gph ==:. ph_cw in
    let g_rw = s.gph ==:. 3 in
    let head_in_buf = s.q0v &: ~:(s.q0s) &: s.gy &: ~:(s.q1v) in
    let elig = s.q0v &: ~:(s.q0s) &: ~:head_in_buf in
    let o = outputs s in
    let txr = o.txr in
    let edge_wait = ~:(s.q0seg) &: ~:(s.q0tx) &: (es |: rsy) in
    let dom = s.gdrv &: ~:(s.glvl) in
    (* timing: cycles since the event; due at the target times the tick *)
    let cw = w + 1 + tk in
    let tgt_ext = mux2 (s.gtgt ==:. 0) (of_int ~width:(w + 1) (1 lsl w)) (uresize s.gtgt (w + 1)) in
    let tsel = mux2 (s.gseg &: s.gsraw) (zero 2) s.xt in
    let shifts = [ 0; tk / 2; tk; tk ] in
    let tgt_sc = mux tsel (List.map (fun k -> sll (uresize tgt_ext cw) k) shifts) in
    let fire = (g_ch |: g_rd) &: (s.gcnt ==: tgt_sc) in
    let rs = rsy &: ~:ck &: ed &: ~:dom &: ((g_ch &: ~:(s.gseg)) |: g_rd) in
    (* es: an RX word after a TX word or a segment waits for its edge from
       that item's end, the pin released *)
    let gpark = g_ch &: fire &: ~:ed &: elig &: ~:(s.q0seg) &: ~:(s.q0tx) &: es in
    let pech = (g_off &: elig &: ~:st &: (~:edge_wait |: ed)) |: (g_ch &: (fire |: rs) &: ~:gpark) |: (g_cw &: ed_n &: (s.a ==:. 0)) in
    let rd_cut = if p.rsy_new then g_rd &: rs else gnd in
    let perd = (g_rd &: fire &: ~:rd_cut) |: (g_rw &: ck &: ed) in
    let start = pech &: elig in
    let startseg = start &: s.q0seg and startword = start &: ~:(s.q0seg) in
    let nextb = pech &: s.q0v &: s.q0s in
    let idle = pech &: ~:elig &: ~:(s.q0v &: s.q0s) in
    (* the coder: the cell of this event (state fresh at a word from a
       fresh line) *)
    let base = select s.xcd (Linecoder.xc_base + p.sb - 1) Linecoder.xc_base in
    let word_ev = startword |: nextb in
    (* a word's first cell on a fresh line: the base state, the line's level *)
    (* fresh: a word from idle (also after an es re-arm) or after a segment (tport's cx_fresh) *)
    let fresh_now = word_ev &: (g_off |: s.gseg) in
    let cs_e = mux2 fresh_now base s.cs in
    (* the port's level (tport's lv0: idle_lvl from idle, the segment's
       after one) before inv: the line's idle level (core.ml) *)
    let pl_e = mux2 fresh_now (s.glvl ^: bit s.xcd Linecoder.xc_inv) s.cpl in
    let row k = mux k (List.filteri (fun j _ -> j < 1 lsl p.sb) i.bank) in
    let bit0 = mux s.gk (bits_lsb s.q0dat) in
    let cell =
      Step.step ~sb:p.sb ~row:(row cs_e) ~tx:s.q0tx ~bypass:s.q0raw ~d:bit0 ~c:rx ~pl:pl_e ~din:(bit s.xcd Linecoder.xc_din)
        ~dout:(bit s.xcd Linecoder.xc_dout) ~inv:(bit s.xcd Linecoder.xc_inv) ~base
    in
    let btake = mux2 con cell.take vdd in
    (* the word end (tport section 7): RX at its n-th bit; TX when its bits
       are taken and the next cell needs a bit, or (last) the next row has
       end; raw at its n-th cell *)
    let nrow = row cell.nxt in
    let nxt_need = Step.(mux2 (tconst ~sb:p.sb nrow) gnd vdd) and nxt_end = Step.row_end ~sb:p.sb nrow in
    let next_stop = mux2 (con &: s.q0tx) (s.q0raw |: nxt_need |: (s.q0last &: nxt_end)) vdd in
    (* reads: readback on the raw level *)
    (* arb's lost: with the coder only at a cell that takes a bit *)
    let lost = s.q0arb &: perd &: s.q0tx &: s.gdrv &: s.glvl &: ~:rx &: btake in
    let mis = s.q0mon &: perd &: s.q0tx &: s.gdrv &: (rx ^: s.glvl) &: ~:(s.q0arb &: s.glvl &: ~:rx) in
    (* a violation: any coder read but a hunt's (tport: keep or not) *)
    let mis = mis |: (perd &: ~:(s.ghunt) &: con &: cell.mis) in
    let tx' = s.q0tx &: ~:lost and keep' = s.q0keep |: lost and rep' = s.q0rep |: lost and last' = s.q0last &: ~:lost in
    let q1v' = s.q1v &: ~:lost in
    let rxbit = mux2 (con &: ~:(s.q0tx)) cell.bit rx in
    let acc_sh = rxbit @: select s.gacc (d - 1) 1 in
    (* hunt: reads are not the word's until the last n (idle_lvl before)
       are its data, newest at bit 0 *)
    (* with the coder the hunt compares the cells c' (after inv and dout),
       every read (tport section 7) *)
    let hist_new = select s.ghist (d - 2) 0 @: mux2 con cell.cr rxbit in
    let found = mux s.q0n (List.init d (fun j -> sel_bottom hist_new (j + 1) ==: sel_bottom s.q0dat (j + 1))) in
    let gmatch = s.ghunt &: perd &: found in
    (* until: a repeating RX word ends at a read that sees the net *)
    let uword = un &: s.q0keep &: ~:(s.q0tx) &: s.q0rep in
    let lend = uword &: perd &: ~:(s.ghunt) &: netb esel in
    let perd_d = perd &: ~:(s.ghunt) &: ~:lend in
    (* a coder RX word ends at a read that takes its last bit (tport: take
       and left = 0; after an arb loss that is the next take); each take
       shifts (also a constant cell that takes, after the word's bits) *)
    let rx_c = con &: ~:(s.q0tx) in
    let bit_in = perd_d &: btake &: (~:(s.gfull) |: con) in
    let full_after = s.gfull |: (btake &: (s.gk ==: s.q0n)) in
    let lastr = perd_d &: mux2 rx_c (btake &: ((s.gk ==: s.q0n) |: s.gfull)) (full_after &: next_stop) in
    let take = lastr &: q1v' &: ~:uword in
    let rpt = lastr &: ~:take &: rep' in
    let rearm = lastr &: es &: ~:tx' &: mux2 take (~:(s.q1tx) &: ~:(s.q1seg)) rep' in
    let tail = lastr &: ~:take &: ~:rep' in
    let stamp_ev = st &: ed in
    let ldep = lend &: ((s.gk <>:. 0) |: s.gfull) in
    let deposit = (lastr &: keep') |: stamp_ev |: ldep in
    let over = deposit &: s.gres &: ~:(i.rd) in
    (* the bus: an item is accepted when ready *)
    let acc = w_item &: txr &: ~:lost in
    let f_n = sel_bottom i.f lb in
    let fb k = bit i.f k in
    let f_tx = fb Tport.f_tx and f_keep = fb Tport.f_keep and f_last = fb Tport.f_last and f_rep = fb Tport.f_rep and f_seg = fb Tport.f_seg in
    let f_mon = fb Tport.f_mon and f_arb = fb Tport.f_arb and f_raw = fb Tport.f_raw in
    (* f[13] (not on the RTL's bus): a segment whose level follows net 3 *)
    let f_fol = if width i.f > f_follow then fb f_follow else gnd in
    let f_dat = sel_bottom i.wd d in
    (* the queue after this cycle *)
    let pop0 = startseg |: take |: tail |: lend in
    let q0v_a = mux2 pop0 q1v' s.q0v in
    let q1v_a = q1v' &: ~:pop0 in
    let push0 = acc &: ~:q0v_a and push1 = acc &: q0v_a in
    let head_from_q1 = pop0 &: q1v' in
    let hsel ~q1 ~bus ~cur = mux2 head_from_q1 q1 (mux2 push0 bus cur) in
    let p1 cur bus = mux2 push1 bus cur in
    let stop_like = w_stop |: lend in
    let gstart = startword &: hs &: ~:(s.q0tx) &: s.q0keep &: (g_off |: s.gseg) in
    let phc k = of_int ~width:3 k in
    let one = of_int ~width:cw 1 in
    let cw_load = g_cw &: ed_n &: ~:(s.a ==:. 0) in
    let rd_restart = if p.rsy_new then g_rd &: rs else g_rd &: rs &: ~:fire in
    let late = acc &: fb Tport.f_late in
    let set = concat_lsb [ idle &: ~:(s.glast) &: ~:co; over; mis; lost; late ] in
    let clr = mux2 w_clr (sel_bottom i.f 5) (zero 5) in
    let word_lvl = mux2 s.q0tx (mux2 con cell.lvl bit0) idle_lvl in
    let mask_mode v =
      (* the bits this port has (no manch 3, no lanes 15, 13 free) *)
      v &: of_int ~width:16 (0xFFFF land lnot ((1 lsl 3) lor (1 lsl 13) lor (1 lsl 15)))
    in
    {
      mode = mux2 (cfgw Tport.r_mode) (mask_mode i.wd) s.mode;
      xr = mux2 (cfgx Tport.x_rnet) (sel_bottom i.wd 3) s.xr;
      xc = mux2 (cfgx Tport.x_ck) (sel_bottom i.wd 4) s.xc;
      xt = (if tk > 0 then mux2 (cfgx Tport.x_tick) (sel_bottom i.wd 2) s.xt else s.xt);
      xu = mux2 (cfgx x_until) (sel_bottom i.wd 3) s.xu;
      xcd = mux2 (cfgx x_coder) (sel_bottom i.wd 11) s.xcd;
      a = mux2 (cfgw Tport.r_a) (sel_bottom i.wd w) s.a;
      b = mux2 (cfgw Tport.r_b) (sel_bottom i.wd w) s.b;
      q0v = mux2 w_stop gnd (q0v_a |: push0);
      q1v = mux2 w_stop gnd (q1v_a |: push1);
      gy = acc |: (lend &: q1v') |: (lend &: push0);
      q0dat = hsel ~q1:s.q1dat ~bus:f_dat ~cur:s.q0dat;
      q0n = hsel ~q1:s.q1n ~bus:f_n ~cur:(mux2 rpt s.gn s.q0n);
      q0tx = hsel ~q1:s.q1tx ~bus:f_tx ~cur:(mux2 perd tx' s.q0tx);
      q0keep = hsel ~q1:s.q1keep ~bus:f_keep ~cur:(mux2 perd keep' s.q0keep);
      q0last = hsel ~q1:s.q1last ~bus:f_last ~cur:(mux2 perd last' s.q0last);
      q0rep = hsel ~q1:s.q1rep ~bus:f_rep ~cur:(mux2 perd rep' s.q0rep);
      q0seg = hsel ~q1:s.q1seg ~bus:f_seg ~cur:s.q0seg;
      q0mon = hsel ~q1:s.q1mon ~bus:f_mon ~cur:s.q0mon;
      q0arb = hsel ~q1:s.q1arb ~bus:f_arb ~cur:s.q0arb;
      q0raw = hsel ~q1:s.q1raw ~bus:f_raw ~cur:s.q0raw;
      q0fol = hsel ~q1:s.q1fol ~bus:f_fol ~cur:s.q0fol;
      q0s = mux2 (head_from_q1 |: push0) gnd (mux2 rearm gnd (mux2 startword vdd s.q0s));
      q1dat = p1 s.q1dat f_dat; q1n = p1 s.q1n f_n; q1tx = p1 s.q1tx f_tx; q1keep = p1 s.q1keep f_keep; q1last = p1 s.q1last f_last;
      q1rep = p1 s.q1rep f_rep; q1seg = p1 s.q1seg f_seg; q1mon = p1 s.q1mon f_mon; q1arb = p1 s.q1arb f_arb; q1raw = p1 s.q1raw f_raw; q1fol = p1 s.q1fol f_fol;
      gk = mux2 (head_from_q1 |: push0 |: rpt |: lend) (zero lb) (mux2 (bit_in &: ~:(s.gk ==: s.q0n)) (s.gk +:. 1) s.gk);
      gfull = mux2 (head_from_q1 |: push0 |: rpt |: lend |: w_stop) gnd (mux2 (perd_d &: full_after) vdd s.gfull);
      gacc = mux2 head_from_q1 s.q1dat (mux2 push0 f_dat (mux2 bit_in acc_sh s.gacc));
      ghunt = mux2 (w_stop |: gmatch) gnd (mux2 gstart vdd s.ghunt);
      ghist = mux2 gstart (repeat idle_lvl d) (mux2 (s.ghunt &: perd) hist_new s.ghist);
      gn = mux2 acc f_n s.gn;
      glast = mux2 startseg s.q0last (mux2 tail last' s.glast);
      (* a word that ends at a read that takes no bit (the coder's constant
         cells after its last) deposits its bits as they are *)
      gbuf = mux2 (deposit &: ~:over) (mux2 stamp_ev (sel_bottom i.tbase d) (mux2 (lend |: ~:bit_in) s.gacc acc_sh)) s.gbuf;
      gres = mux2 w_stop gnd (mux2 (deposit &: ~:over) vdd (mux2 i.rd gnd s.gres));
      gfl = set |: (s.gfl &: ~:clr);
      glvl =
        prio ~default:(mux2 (s.gseg &: s.gfol &: g_ch) (bit i.nets 3) s.glvl)
          [ (stop_like |: (idle &: ~:(s.gseg)) |: gpark, idle_lvl); (startseg, mux2 s.q0fol (bit i.nets 3) s.q0keep); (word_ev, word_lvl) ];
      gdrv = prio ~default:s.gdrv [ (stop_like |: (idle &: ~:(s.gseg)), idle_drv); (gpark, gnd); (start |: nextb, s.q0tx) ];
      gph =
        prio ~default:s.gph
          [ (stop_like |: gpark, phc ph_off); (startseg, phc ph_ch); (word_ev, mux2 ck (phc 3) (phc ph_rd)); (idle, phc ph_off);
            (cw_load, phc ph_ch); (perd, mux2 rearm (phc ph_off) (mux2 ck (phc ph_cw) (phc ph_ch))) ];
      gcnt = mux2 (startseg |: word_ev |: cw_load |: perd |: rd_restart) one (mux2 (g_ch |: g_rd) (s.gcnt +:. 1) s.gcnt);
      gtgt = prio ~default:s.gtgt [ (startseg, sel_bottom s.q0dat w); (word_ev, s.a); (cw_load |: rd_restart, s.a); (perd, s.b) ];
      gseg = mux2 (stop_like |: gpark) gnd (mux2 pech startseg s.gseg);
      gsraw = mux2 pech (startseg &: s.q0raw) s.gsraw;
      gfol = mux2 (stop_like |: gpark) gnd (mux2 pech (startseg &: s.q0fol) s.gfol);
      (* the coder's state: stepped at each read; fresh after idle, a
         segment, a raw word *)
      (* while hunting s stays (the base), pl follows the line *)
      cs = prio ~default:s.cs [ (perd &: ~:(s.ghunt), mux2 s.q0raw base cell.nxt); (fresh_now, base) ];
      cpl = prio ~default:s.cpl [ (perd, cell.pl_n); (fresh_now, pl_e) ];
      (* the aux: a TX word's (RX: cpol) *)
      caux = mux2 word_ev (mux2 s.q0tx cell.aux (cpol s)) s.caux;
      cfresh = prio ~default:s.cfresh [ (stop_like |: idle |: startseg, vdd); (word_ev, gnd) ];
      pin1 = i.pin_s;
      nets1 = i.nets;
    }

  (* the barrel's AT (barrel.ml W, the @T guard H3) for an item exact at
     [t] (its first level on the pad at t), written in cycle [now]: the
     delay segment (f, wd), holding the pin's level [lvl] and drive [drv];
     marked late unless 5 <= t - now <= 4098 on an idle port. [t] and
     [now] are 16-bit. The item itself is the next command (by t - 3). *)
  let at_seg ~t ~now ~busy ~lvl ~drv =
    let delay = t -: now -:. 3 in
    let d_past = msb delay |: (select delay 15 1 ==:. 0) in
    let d_far = ~:(msb delay) &: (select delay 14 12 <>:. 0) in
    let late = d_past |: d_far |: busy in
    let delay = mux2 d_past (of_int ~width:16 1) (mux2 d_far (of_int ~width:16 4095) delay) in
    let fb k = of_int ~width:Tport.f_width (1 lsl k) in
    let z = zero Tport.f_width in
    let f = fb Tport.f_seg |: fb Tport.f_raw |: mux2 lvl (fb Tport.f_keep) z |: mux2 drv (fb Tport.f_tx) z |: mux2 late (fb Tport.f_late) z in
    (f, delay)

  (* the pin's level and drive (for [at_seg]) *)
  let lvl s = s.glvl
  let drv s = s.gdrv
end
