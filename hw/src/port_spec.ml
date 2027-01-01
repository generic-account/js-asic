(* A port's contract: the one executable definition of what a port (core
   items on one pin under a coder, core.ml; the RTL port hw/src/tport.ml
   sections 2-3) does, written once over Hardcaml.Comb.S. It has three
   parts, one definition each:

   - the rules (section "the contract" below): a phase's duration (the
     timer: a, b, a segment's count, the tick), txr, over, the readback's
     mis and lost, what a loss does to the word and the queue, the PSTAT
     word. The cycle machine ([step]) is built from them, and so are the
     proofs' ghost (hw/src/tport_props.ml at Signal: make formal proves
     the RTL against them), Bisa_step's PSTAT, and the ISA-level provers'
     port model (verif/tv/isa_exec.ml, verif/cert/cc.ml, at Smt_comb);
   - the event times ([Times]): the closed forms of the timer (bit j's
     change at start + j bt, its read a later, an item from idle at its
     write + [accept], a result valid the cycle after its last read, ...),
     the cycle machine's recurrences summed: tport_props checks each of
     them against the RTL; cc reads them as its event times. Times are
     values of one width: absolute cycles (cc: signed differences) or cycles
     relative to now (the props: an event k cycles ago is -k, signed);
     [later] is the max in that order;
   - the cycle machine ([state], [step], [outputs]): a pure next-state
     function, no OCaml control flow on values: the interpreter
     (dsl/core/core_interp.ml) runs it over Bits, one per port, and it is
     compared with the RTL on random streams (dsl/core/test/test_port_spec).
     It is the RTL's sections 2-3 in the terms of the proofs' ghost: a
     2-place item queue, the reads done per word, the reads' register, the
     result register, the flags, the pin's level and drive (and the 3
     lanes), and a timing machine that counts cycles up from each event to
     the next.

   One [step] is one cycle. Inputs: the port's bus command of the cycle
   (tport.ml section 2: wr, op, f, wd; rd takes the result), the pin's
   synchronised level [pin_s] (the pad 2 cycles ago), its 3 lane
   partners' [lane_s], the 4 nets
   (synchronised: other pins, or condition entry levels), the time base,
   and the coder bank (chip config). Outputs (functions of the state
   alone): pin_o, pin_oe, lane_o, lane_oe, ck_o, ck_oe (the clock out,
   or the coder's aux pin), txr, rxv, q (the result), flags, busy.
   pin_oe is drv & ~(od & lvl) of the state with or without the RTL's odr
   (tport 6: there a flop loaded with that value of the next state, the
   same value each cycle; no field here, tport_props proves the RTL's
   oe equal to [outputs]'s).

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
   - until (x9; tport 5: lend with F17): a repeating RX word ends at a
     read that sees net[esel] high (that read is no bit of it; its k bits
     so far, if any, are deposited as a result, newest at q[d-1], then a
     1, then 0s: with until on, each RX word's accumulator starts as 1 at
     q[d-1] (also at each repeat), so a result is the word whose bits
     after the k-th are 1 0 0 ..., and k is visible (core.ml "until
     count"); while it is current a queued item does not end it (the
     gated rule), and that item starts at the end as an item written to
     the idle port in the cycle of that read (its E_change 2 later); with
     nothing queued the port goes idle (pin to idle, as STOP);
   - a segment that follows net 3 (f[9], mon, on a segment: Tport.f_follow;
     core Seg `Follow: net 3 is the entry's level): its level is the
     net's each cycle (a cycle later);
   - the coder (x15, Linecoder.Step: the one step): each E_change steps
     a cell (the pin's level, the aux on ck), each E_read takes or emits
     a bit; a word owns its constant cells after its last bit up to the
     next data cell or an end row (the step's [stop] of the next row);
     raw words bypass it; a violation read sets mis. x15 off: NRZ, and
     the coder's state holds;
   - lanes (mode bit 15, [lanes]: tport's lead port): a cell is 4 bits,
     MSB nibble first: a TX word's nibble j is wd[d-1-4j : d-4-4j], the
     pin its bit 0 and lane_o[2:0] its bits 1..3; a read shifts
     {lane_s, pin_s} into the low nibble (n counts nibbles);
   - the result register apart from the queue (F8, docs/arch.md 7b;
     [f8]): txr is 1 whenever the queue has room (tport 5); without it
     (tport 4, [v4]) neither a held result nor a keep word in its last
     bit lets an item in (that RTL's one buffer held the result).
   Bit order (msb) is the caller's (Bisa_sem's out_word and align).

   Legal use (the thread's side, tport.ml section 2): CFG only while not
   busy; at most one of ck, stamp, co; rsy and es only without them; hs
   not with es; mon / arb not with ck or stamp; no items in stamp mode;
   a repeating TX word has n = d, no keep, no arb; lanes not with od,
   the coder, hs, mon / arb, until, ck or stamp (lanes: plain or co). *)

type params = {
  d : int; (* 16 *)
  w : int; (* the timer, 12 *)
  tk : int; (* the tick select's prescaler bits, 8 (0: none) *)
  sb : int; (* the coder's state bits (Linecoder.sb_of_rows) *)
  rows : int; (* the bank's rows *)
  rsy_new : bool; (* the resync rule of linecode-2.md section 6 (the RTL's since tport 4) *)
  lanes : bool; (* the port has lanes (mode bit 15) *)
  f8 : bool; (* the result register apart from the queue (F8): Put and Get uncoupled *)
  mutant : [ `None | `Early_switch | `Shadow_drives | `Ifol_late ];
    (* the checks' mutants of tport 7's rules (never the contract): the
       pair's b switched at any read with the next item queued (a read
       early); a shadow word driving the pin; ifol ignored (the idle
       level not following) *)
}

(* the core's port (core.ml): every feature, F8; the RTL's (Tport
   version 5) lead port *)
let default = { d = 16; w = 12; tk = 8; sb = 3; rows = 8; rsy_new = true; lanes = true; f8 = true; mutant = `None }

(* a uio port of the RTL (no lanes); the old rules as mutants the checks
   must catch: tport 4 (the result in the item buffer, [v4]), tport 3
   (the old resync rule, [v3]) *)
let rtl = { default with lanes = false }
let v4 = { rtl with f8 = false }
let v3 = { v4 with rsy_new = false }

(* an item written to an idle port has its E_change this many cycles
   later (the first in which it is eligible). Its one source is
   hw/pkg/pkg.ml, which Barrel_model (the compiler's and checker's
   timing) reads too; the props prove it of the RTL *)
let accept = Chip_pkg.Pkg.port_accept

(* a result deposited in cycle d is seen by an IN issued at or after d +
   [readable] (Pkg.port_sync: the port's result register and the barrel's
   X): the IN's earliest issue ([Times.readable]; the schedule check,
   compile/core/core_time.ml, and the validator, verif/cert/cc.ml) *)
let readable = Chip_pkg.Pkg.port_sync

(* the until register (x9): bit 0 on, 2:1 esel *)
let x_until = Tport.x_until
let xu_on = Tport.xu_on
let xu_esel = Tport.xu_esel

(* the coder's port word (Linecoder.port_word) *)
let x_coder = Tport.x_coder

(* on a segment, f[9]: its level follows net 3 (core Seg `Follow) while
   it is current, and holds its last value after *)
let f_follow = Tport.f_follow

(* phases (tport.ml) *)
let ph_off = 0
let ph_ch = 1
let ph_rd = 2
let ph_cw = 4

module Make (C : Hardcaml.Comb.S) = struct
  open C

  (* ==== the contract: durations and the per-cycle rules ==== *)

  (* a phase of count c (the w-bit a, b or a segment's count; 0 means
     2^w) at the tick select tsel (x8): c u cycles, u = 1, 2^(tick/2),
     2^tick, 2^tick; [tick] the port's prescaler width (0: none) *)
  let phase ~w ~tick ?tsel c =
    let c = sel_bottom c w in
    let ext = mux2 (c ==:. 0) (of_int ~width:(w + 1) (1 lsl w)) (uresize c (w + 1)) in
    let ext = uresize ext (w + 1 + tick) in
    match tsel with None -> ext | Some s -> mux s (List.map (fun k -> sll ext k) [ 0; tick / 2; tick; tick ])

  (* a bit of a word: its E_read a after its E_change, the next E_change
     b after the read *)
  let bit_time ~a ~b =
    let n = 1 + max (width a) (width b) in
    uresize a n +: uresize b n

  let times j d = List.fold_left (fun acc _ -> acc +: d) (zero (width d)) (List.init j Fun.id)

  (* an item is accepted this cycle (txr): none in the buffer (pending, or
     the head written last cycle); and, coupled (no F8: the RTL's one
     buffer holds the result), no result held and no keep word in its
     last bit *)
  let txr ~uncoupled ~in_buffer ~held ~keep_last = if uncoupled then ~:in_buffer else ~:in_buffer &: ~:held &: ~:keep_last

  (* a deposit while a result is held and not taken this cycle: over,
     the new word dropped *)
  let over ~deposit ~held ~taken = deposit &: held &: ~:taken

  (* readback at an E_read of a driven TX word: arb, a driven 1 read as
     0, loses; mon (or arb otherwise) a different level is a mismatch *)
  let lost ~arb ~tx ~drv ~lvl ~rx = arb &: tx &: drv &: lvl &: ~:rx
  let mis ~mon ~tx ~drv ~lvl ~rx ~arb = mon &: tx &: drv &: (rx ^: lvl) &: ~:(arb &: lvl &: ~:rx)

  (* a shadow word (tport 7, feature shadow): a word with mon that is not
     driven (no tx, not a segment, no arb: a word that lost arbitration
     is an RX word). The coder runs it as a TX word (its
     cells, stuff bits included, are the expected levels; its end is a TX
     word's), the pin is not driven, and each read compares the line with
     the expected level: a difference is mis. Its reads shift in as a TX
     readback's (raw cells), deposited if keep *)
  let shadow ~mon ~tx ~seg ~arb = mon &: ~:tx &: ~:seg &: ~:arb
  let mis_shadow ~sh ~lvl ~rx = sh &: (rx ^: lvl)

  (* the second rate pair (tport 7, feature alt; x10 a2, x11 b2, mode bit
     13 altr): an item's bits run at the pair it is given when it becomes
     the head item: [alt] (its select) and, with altr: behind an alt
     item ([palt]) that item's pair ([prev]), behind any other the read
     that ended it ([rb]: a 1 switches, CAN FD's BRS). From idle (or
     behind an until end) prev and rb are 0. The phase from the item before's last read to the new
     item's first change (its b) is already the new item's: the switch is
     at that read's sample point. Its reads re-time (rsy) with its own a.
     A stop or a config write puts the first pair back *)
  let pair ~alt ~altr ~palt ~prev ~rb = alt &: (~:altr |: mux2 palt prev rb)

  (* after a loss: the word is a repeating RX word, kept, not last; the
     pending item is dropped *)
  type kind = { tx : t; keep : t; rep : t; last : t }

  let after_loss ~lost k = { tx = k.tx &: ~:lost; keep = k.keep |: lost; rep = k.rep |: lost; last = k.last &: ~:lost }
  let pending_kept ~lost pending = pending &: ~:lost

  (* PSTAT rd, p: {late 7, busy 6, rxv 5, txr 4, flags[3:0]} (flags: 0
     under, 1 over, 2 mis, 3 lost; Tport.fl_* ) *)
  let pstat ~late ~busy ~rxv ~txr ~flags = uresize (late @: busy @: rxv @: txr @: sel_bottom flags 4) 16

  (* a word's end at a read (tport section 7), the one rule [step] and
     the validator's coded words (verif/cert/cc.ml) use: with the coder,
     RX at the take of its n-th bit ([at_n]: the bit count is at n),
     TX (or a shadow word, [txs]) when its bits are taken ([full_after])
     and the next row stops (needs a bit, an end row when [last]; raw:
     at once); without the coder at its n-th read. [nflags]: the next
     row's Linecoder.Step.flags. Returns (full_after, the read is the
     word's last) *)
  let word_last ~con ~txs ~raw ~last ~nflags ~btake ~at_n ~full =
    let nxt_need = bit nflags 1 and nxt_end = bit nflags 0 in
    let next_stop = mux2 (con &: txs) (raw |: nxt_need |: (last &: nxt_end)) vdd in
    let rx_c = con &: ~:txs in
    let full_after = full |: (btake &: at_n) in
    (full_after, mux2 rx_c (btake &: (at_n |: full)) (full_after &: next_stop))

  (* a word's first cell on a fresh line (from idle, after a segment):
     the coder's base state, the line's level [glvl] before inv as the
     previous cell's *)
  let coder_fresh ~sb ~xcd ~glvl = (select xcd (Linecoder.xc_base + sb - 1) Linecoder.xc_base, glvl ^: bit xcd Linecoder.xc_inv)

  (* the bit count after a read that takes a bit ([bit_in]) *)
  let gk_next ~bit_in ~at_n gk = mux2 (bit_in &: ~:at_n) (gk +:. 1) gk

  (* ==== event times: the timer's closed forms ==== *)
  module Times (O : sig
    val signed : bool (* times relative to now: signed; absolute: unsigned *)
  end) =
  struct
    let lt a b = if O.signed then a <+ b else a <: b
    let later a b = mux2 (lt a b) b a
    let after t d = t +: uresize d (width t)
    let after_n t k = t +: of_int ~width:(width t) k

    (* E_read of a bit whose E_change is [change] *)
    let read ~change ~a = after change a

    (* the next E_change after a bit read at [read] *)
    let next_change ~read ~b = after read b

    (* a word started at [start]: bit j's E_change, its E_read *)
    let change_j ~start ~bt j = after start (times j bt)

    let read_j ~start ~a ~bt j =
      let tj = times j bt in
      let n = 1 + max (width a) (width tj) in
      after start (uresize a n +: uresize tj n)

    (* an item written in cycle [write] to an idle port starts at *)
    let start_idle ~write = after_n write accept

    (* ... to a port whose next E_change is due at [due] (the last read of
       the item before + b): the later (a late item: the port idles at due) *)
    let start ~due ~write = later due (start_idle ~write)

    (* the item written in [write] leaves the buffer (becomes the head) at
       the later of write + 1 and the last pop of the head before it (a
       word's last read, a segment's start); txr is 1 from the cycle after
       (unless [txr] says no) *)
    let left ~write ~pop = later (after_n write 1) pop

    let ready ~left = after_n left 1

    (* an es RX word hunts its first selected edge from: after an RX word,
       the cycle after that word's last read; from idle, its start *)
    let hunt_from ~last_read = after_n last_read 1

    (* a result: deposited at the word's last read, valid (rxv) from the
       cycle after; it must be taken by the next deposit (that cycle counts) *)
    let deposit ~last_read = last_read
    let valid_from ~deposit = after_n deposit 1
    let readable ~deposit = after_n deposit readable

    (* the time reading of [over]: a result held until [take] (rd) is lost
       to a deposit before it *)
    let overrun ~deposit ~take = lt deposit take
  end

  (* ==== the cycle machine ==== *)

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
    a2 : t; (* w: the second pair (x10, x11) *)
    b2 : t; (* w *)
    (* the queue: head (0), pending (1) *)
    q0v : t; q0s : t; q0dat : t; q0n : t; q0tx : t; q0keep : t; q0last : t; q0rep : t; q0seg : t; q0mon : t; q0arb : t; q0raw : t; q0fol : t; q0alt : t;
    q1v : t; q1dat : t; q1n : t; q1tx : t; q1keep : t; q1last : t; q1rep : t; q1seg : t; q1mon : t; q1arb : t; q1raw : t; q1fol : t; q1alt : t;
    gsel : t; (* the pair the head item runs at (1: a2, b2) *)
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
    glane : t; (* 3: the lanes' levels (io1..io3) *)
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

  (* field by field (a ghost's registers: [map2 (fun w n -> w <== reg n) ...]) *)
  let map2 f (a : state) (b : state) : state =
    { mode = f a.mode b.mode; xr = f a.xr b.xr; xc = f a.xc b.xc; xt = f a.xt b.xt; xu = f a.xu b.xu; xcd = f a.xcd b.xcd; a = f a.a b.a; b = f a.b b.b; a2 = f a.a2 b.a2; b2 = f a.b2 b.b2; q0v = f a.q0v b.q0v; q0s = f a.q0s b.q0s; q0dat = f a.q0dat b.q0dat; q0n = f a.q0n b.q0n; q0tx = f a.q0tx b.q0tx; q0keep = f a.q0keep b.q0keep; q0last = f a.q0last b.q0last; q0rep = f a.q0rep b.q0rep; q0seg = f a.q0seg b.q0seg; q0mon = f a.q0mon b.q0mon; q0arb = f a.q0arb b.q0arb; q0raw = f a.q0raw b.q0raw; q0fol = f a.q0fol b.q0fol; q0alt = f a.q0alt b.q0alt; q1v = f a.q1v b.q1v; q1dat = f a.q1dat b.q1dat; q1n = f a.q1n b.q1n; q1tx = f a.q1tx b.q1tx; q1keep = f a.q1keep b.q1keep; q1last = f a.q1last b.q1last; q1rep = f a.q1rep b.q1rep; q1seg = f a.q1seg b.q1seg; q1mon = f a.q1mon b.q1mon; q1arb = f a.q1arb b.q1arb; q1raw = f a.q1raw b.q1raw; q1fol = f a.q1fol b.q1fol; q1alt = f a.q1alt b.q1alt; gsel = f a.gsel b.gsel; gy = f a.gy b.gy; gk = f a.gk b.gk; gfull = f a.gfull b.gfull; gacc = f a.gacc b.gacc; gres = f a.gres b.gres; gbuf = f a.gbuf b.gbuf; gn = f a.gn b.gn; glast = f a.glast b.glast; gfl = f a.gfl b.gfl; glvl = f a.glvl b.glvl; gdrv = f a.gdrv b.gdrv; glane = f a.glane b.glane; gph = f a.gph b.gph; gcnt = f a.gcnt b.gcnt; gtgt = f a.gtgt b.gtgt; gseg = f a.gseg b.gseg; gsraw = f a.gsraw b.gsraw; gfol = f a.gfol b.gfol; ghunt = f a.ghunt b.ghunt; ghist = f a.ghist b.ghist; cs = f a.cs b.cs; cpl = f a.cpl b.cpl; caux = f a.caux b.caux; cfresh = f a.cfresh b.cfresh; pin1 = f a.pin1 b.pin1; nets1 = f a.nets1 b.nets1 }

  let map f a = map2 (fun x _ -> f x) a a

  type inputs = {
    wr : t; op : t; (* 2 *) f : t; (* 13 *) wd : t; (* 16 *) rd : t;
    pin_s : t; lane_s : t; (* 3 *) nets : t; (* 4 *) tbase : t; (* 16 *)
    bank : t list; (* rows x Linecoder.row_w ~sb *)
  }

  type outputs = { pin_o : t; pin_oe : t; lane_o : t; lane_oe : t; ck_o : t; ck_oe : t; txr : t; rxv : t; q : t; flags : t; busy : t }

  let lb p = Base.Int.ceil_log2 p.d

  let reset p =
    let z n = zero n in
    let lb = lb p in
    { mode = z 16; xr = z 3; xc = z 4; xt = z 2; xu = z 3; xcd = z 11; a = z p.w; b = z p.w; a2 = z p.w; b2 = z p.w;
      q0v = gnd; q0s = gnd; q0dat = z p.d; q0n = z lb; q0tx = gnd; q0keep = gnd; q0last = gnd; q0rep = gnd; q0seg = gnd; q0mon = gnd; q0arb = gnd; q0raw = gnd; q0fol = gnd; q0alt = gnd;
      q1v = gnd; q1dat = z p.d; q1n = z lb; q1tx = gnd; q1keep = gnd; q1last = gnd; q1rep = gnd; q1seg = gnd; q1mon = gnd; q1arb = gnd; q1raw = gnd; q1fol = gnd; q1alt = gnd; gsel = gnd;
      gy = gnd; gk = z lb; gfull = gnd; gacc = z p.d; gres = gnd; gbuf = z p.d; gn = z lb; glast = gnd; gfl = z 5; glvl = gnd; gdrv = gnd; glane = z 3;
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

  let outputs p s =
    let od = m s Tport.m_od in
    let ck = ck_lvl s in
    { pin_o = s.glvl &: ~:od;
      pin_oe = s.gdrv &: ~:(od &: s.glvl);
      (* lanes are push-pull: with od (not legal with lanes) released *)
      lane_o = s.glane;
      lane_oe = s.gdrv &: m s Tport.m_lanes &: ~:od;
      ck_o = ck &: ~:(cod s);
      ck_oe = (co s |: (con s &: s.gdrv)) &: ~:(cod s &: ck);
      (* a keep word in its last bit (not while hunting: no result is near) *)
      txr =
        txr ~uncoupled:p.f8
          ~in_buffer:(s.q1v |: (s.q0v &: ~:(s.q0s) &: s.gy &: ~:(s.q1v)))
          ~held:s.gres
          ~keep_last:(s.q0v &: s.q0s &: s.q0keep &: ((s.gk ==: s.q0n) |: s.gfull) &: ~:(s.ghunt));
      rxv = s.gres;
      q = s.gbuf;
      flags = s.gfl;
      busy = s.q0v |: s.q1v |: ~:(s.gph ==:. ph_off) }

  (* the cycle's events, as [step] decides them (what the proofs observe:
     tport_props checks the RTL makes exactly these, and times them by
     [Times]) *)
  type ev = {
    pech : t; (* an E_change (or the end of a segment / an idle check) *)
    perd : t; (* an E_read *)
    start : t; startseg : t; startword : t; nextb : t; word_ev : t;
    idle : t; (* an E_change with nothing eligible *)
    gpark : t; (* es: the pin released to wait for the edge *)
    elig : t; edge_wait : t; head_in_buf : t; in_buffer : t;
    lost : t; lastr : t; keep : t; (* the word keeps its reads (after a loss) *)
    lend : t; (* until ended the current word *)
    rearm : t; pop0 : t; push0 : t; push1 : t; head_from_q1 : t;
    w_stop : t; fire : t; tsel : t; tgt_sc : t;
    b_sel : t; (* at a read: the pair of the b it loads (the head's after it) *)
    ed : t; eprev : t; (* a selected edge now; the edge source a cycle ago *)
  }

  module Step = Linecoder.Step (C)

  (* a CFG write's registers (the bus: [cfg] its strobe, f, wd): the one
     definition the cycle machine (step_ev) and the validator
     (verif/cert/cc.ml, the ISA's PCFG writes) use; the other fields of
     [s] are kept *)
  let cfg_write p (s : state) ~cfg ~f ~wd =
    let w = p.w and tk = p.tk in
    let cfgw k = cfg &: (sel_bottom f 2 ==:. k) in
    let cfgx x = cfgw Tport.r_ext &: (select f 8 2 ==:. x) in
    let mask_mode v =
      (* the bits this port has (lanes 15 if [lanes]) *)
      v &: of_int ~width:16 (0xFFFF land lnot (if p.lanes then 0 else 1 lsl 15))
    in
    { s with
      mode = mux2 (cfgw Tport.r_mode) (mask_mode wd) s.mode;
      xr = mux2 (cfgx Tport.x_rnet) (sel_bottom wd 3) s.xr;
      xc = mux2 (cfgx Tport.x_ck) (sel_bottom wd 4) s.xc;
      xt = (if tk > 0 then mux2 (cfgx Tport.x_tick) (sel_bottom wd 2) s.xt else s.xt);
      xu = mux2 (cfgx x_until) (sel_bottom wd 3) s.xu;
      xcd = mux2 (cfgx x_coder) (sel_bottom wd 11) s.xcd;
      a = mux2 (cfgw Tport.r_a) (sel_bottom wd w) s.a;
      b = mux2 (cfgw Tport.r_b) (sel_bottom wd w) s.b;
      a2 = mux2 (cfgx Tport.x_a2) (sel_bottom wd w) s.a2;
      b2 = mux2 (cfgx Tport.x_b2) (sel_bottom wd w) s.b2 }

  let step_ev p (s : state) (i : inputs) : state * ev =
    let d = p.d and w = p.w and tk = p.tk and lb = lb p in
    (* the bus *)
    let op_is k = i.wr &: (i.op ==:. k) in
    let w_item = op_is Tport.op_item and w_cfg = op_is Tport.op_cfg and w_stop = op_is Tport.op_stop and w_clr = op_is Tport.op_clr in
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
    let o = outputs p s in
    let txr = o.txr in
    let edge_wait = ~:(s.q0seg) &: ~:(s.q0tx) &: (es |: rsy) in
    let dom = s.gdrv &: ~:(s.glvl) in
    (* timing: cycles since the event; due at the target times the tick *)
    let cw = w + 1 + tk in
    let tsel = mux2 (s.gseg &: s.gsraw) (zero 2) s.xt in
    let tgt_sc = phase ~w ~tick:tk ~tsel s.gtgt in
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
    let base, pl_fresh = coder_fresh ~sb:p.sb ~xcd:s.xcd ~glvl:s.glvl in
    let word_ev = startword |: nextb in
    (* a word's first cell on a fresh line: the base state, the line's level *)
    (* fresh: a word from idle (also after an es re-arm) or after a segment (tport's cx_fresh) *)
    let fresh_now = word_ev &: (g_off |: s.gseg) in
    let cs_e = mux2 fresh_now base s.cs in
    (* the port's level (tport's lv0: idle_lvl from idle, the segment's
       after one) before inv: the line's idle level (core.ml) *)
    let pl_e = mux2 fresh_now pl_fresh s.cpl in
    let row k = mux k (List.filteri (fun j _ -> j < 1 lsl p.sb) i.bank) in
    let bit0 = mux s.gk (bits_lsb s.q0dat) in
    (* lanes: the current TX nibble (MSB nibble first) *)
    let ln = m s Tport.m_lanes in
    let tnib = match List.init (d / 4) (fun j -> select s.q0dat (d - 1 - (4 * j)) (d - 4 - (4 * j))) with [ x ] -> x | l -> mux s.gk l in
    let cell_as tx =
      Step.step ~sb:p.sb ~row:(row cs_e) ~tx ~bypass:s.q0raw ~d:bit0 ~c:rx ~pl:pl_e ~din:(bit s.xcd Linecoder.xc_din)
        ~dout:(bit s.xcd Linecoder.xc_dout) ~inv:(bit s.xcd Linecoder.xc_inv) ~base
    in
    (* a shadow word runs the coder as a TX word, undriven *)
    let sh = shadow ~mon:s.q0mon ~tx:s.q0tx ~seg:s.q0seg ~arb:s.q0arb in
    let txs = s.q0tx |: sh in
    let cell = cell_as txs in
    (* the reader's step of the same cell: after a lost cell the coder
       follows the bus (CAN: the stuff count of the bit read, not the 1
       driven) *)
    let cell_rx = cell_as gnd in
    let btake = mux2 con cell.take vdd in
    (* the word end (tport section 7): RX at its n-th bit; TX when its bits
       are taken and the next cell needs a bit, or (last) the next row has
       end; raw at its n-th cell *)
    let nrow = row cell.nxt in
    let nflags = Step.flags ~sb:p.sb nrow in
    (* reads: readback on the raw level *)
    (* arb's lost: with the coder only at a cell that takes a bit *)
    let lost = perd &: btake &: lost ~arb:s.q0arb ~tx:s.q0tx ~drv:s.gdrv ~lvl:s.glvl ~rx in
    let mis = perd &: (mis ~mon:s.q0mon ~tx:s.q0tx ~drv:s.gdrv ~lvl:s.glvl ~rx ~arb:s.q0arb |: mis_shadow ~sh ~lvl:s.glvl ~rx) in
    (* a violation: any coder read but a hunt's (tport: keep or not) *)
    let mis = mis |: (perd &: ~:(s.ghunt) &: con &: cell.mis) in
    let k' = after_loss ~lost { tx = s.q0tx; keep = s.q0keep; rep = s.q0rep; last = s.q0last } in
    let tx' = k'.tx and keep' = k'.keep and rep' = k'.rep and last' = k'.last in
    let q1v' = pending_kept ~lost s.q1v in
    let rxbit = mux2 (con &: ~:txs) cell.bit rx in
    (* lanes: a read shifts the 4 pins into the low nibble *)
    let acc_1 = rxbit @: select s.gacc (d - 1) 1 in
    (* (without lanes, mode bit 15 is masked: ln is 0) *)
    let acc_sh = if p.lanes then mux2 ln (select s.gacc (d - 5) 0 @: i.lane_s @: i.pin_s) acc_1 else acc_1 in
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
    let bit_in = perd_d &: btake &: (~:(s.gfull) |: con) in
    let full_after, word_last = word_last ~con ~txs ~raw:s.q0raw ~last:s.q0last ~nflags ~btake ~at_n:(s.gk ==: s.q0n) ~full:s.gfull in
    let lastr = perd_d &: word_last in
    let take = lastr &: q1v' &: ~:uword in
    let rpt = lastr &: ~:take &: rep' in
    let rearm = lastr &: es &: ~:tx' &: mux2 take (~:(s.q1tx) &: ~:(s.q1seg)) rep' in
    let tail = lastr &: ~:take &: ~:rep' in
    let stamp_ev = st &: ed in
    let ldep = lend &: ((s.gk <>:. 0) |: s.gfull) in
    let deposit = (lastr &: keep') |: stamp_ev |: ldep in
    let over = over ~deposit ~held:s.gres ~taken:i.rd in
    (* the bus: an item is accepted when ready *)
    let acc = w_item &: txr &: ~:lost in
    let f_n = sel_bottom i.f lb in
    let fb k = bit i.f k in
    let f_tx = fb Tport.f_tx and f_keep = fb Tport.f_keep and f_last = fb Tport.f_last and f_rep = fb Tport.f_rep and f_seg = fb Tport.f_seg in
    let f_mon = fb Tport.f_mon and f_arb = fb Tport.f_arb and f_raw = fb Tport.f_raw and f_alt = fb Tport.f_alt in
    (* a segment whose level follows net 3 *)
    let f_fol = fb f_follow &: f_seg in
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
    (* the idle level (tport 7, mode bit 3 ifol): net 3's while the port is
       off (no item, not a segment), each cycle, as a following segment's *)
    let ifol = match p.mutant with `Ifol_late -> gnd | _ -> m s Tport.m_ifol in
    let idle_l = mux2 ifol (bit i.nets 3) idle_lvl in
    (* the head's pair: behind a read (take: the bit it read), a segment's
       start, or from idle (an until end, an item into the empty queue) *)
    let altr = m s Tport.m_altr in
    let sel_take = pair ~alt:s.q1alt ~altr ~palt:s.q0alt ~prev:s.gsel ~rb:rxbit in
    let b_sel = match p.mutant with `Early_switch -> mux2 (q1v' &: ~:uword) sel_take s.gsel | _ -> mux2 take sel_take s.gsel in
    let a_of sel = mux2 sel s.a2 s.a in
    let gstart = startword &: hs &: ~:(s.q0tx) &: s.q0keep &: (g_off |: s.gseg) in
    (* the hunt's history starts as idle cells: the line's idle level, or
       with the coder the cell c' an idle line reads as (pl fresh = idle ^
       inv: (idle ^ inv) & ~dout) *)
    let idle_cell = mux2 con ((idle_lvl ^: bit s.xcd Linecoder.xc_inv) &: ~:(bit s.xcd Linecoder.xc_dout)) idle_lvl in
    let phc k = of_int ~width:3 k in
    let one = of_int ~width:cw 1 in
    let cw_load = g_cw &: ed_n &: ~:(s.a ==:. 0) in
    let rd_restart = if p.rsy_new then g_rd &: rs else g_rd &: rs &: ~:fire in
    let late = acc &: fb Tport.f_late in
    let set = concat_lsb [ idle &: ~:(s.glast) &: ~:co; over; mis; lost; late ] in
    let clr = mux2 w_clr (sel_bottom i.f 5) (zero 5) in
    let word_lvl1 = mux2 txs (mux2 con cell.lvl bit0) idle_lvl in
    let word_lvl = mux2 (ln &: s.q0tx) (lsb tnib) word_lvl1 in
    (* the lanes take the pin's level outside a lanes TX word (tport's rep4) *)
    let rep3 x = repeat x 3 in
    let word_lane = mux2 ln (mux2 s.q0tx (select tnib 3 1) (rep3 idle_lvl)) (rep3 word_lvl1) in
    let cr = cfg_write p s ~cfg:w_cfg ~f:i.f ~wd:i.wd in
    (* until on: each RX word's accumulator starts as 1 at the top (the
       count of a word ended by until); a TX word's (and a segment's) is
       its data *)
    let marker = of_int ~width:d (1 lsl (d - 1)) in
    (* (a shadow word's is its data, as a TX word's) *)
    let acc0 ~tx ~seg ~mon ~arb v = mux2 (un &: ~:tx &: ~:seg &: ~:(shadow ~mon ~tx ~seg ~arb)) marker v in
    ( {
      mode = cr.mode; xr = cr.xr; xc = cr.xc; xt = cr.xt; xu = cr.xu; xcd = cr.xcd; a = cr.a; b = cr.b; a2 = cr.a2; b2 = cr.b2;
      q0v = mux2 w_stop gnd (q0v_a |: push0);
      q1v = mux2 w_stop gnd (q1v_a |: push1);
      gy = acc |: (lend &: ~:w_stop &: (q1v' |: push0));
      gsel =
        prio ~default:s.gsel
          [ (w_stop |: w_cfg, gnd); (take, sel_take); (head_from_q1 &: startseg, pair ~alt:s.q1alt ~altr ~palt:s.q0alt ~prev:s.gsel ~rb:gnd);
            (head_from_q1, pair ~alt:s.q1alt ~altr ~palt:gnd ~prev:gnd ~rb:gnd); (push0, pair ~alt:f_alt ~altr ~palt:gnd ~prev:gnd ~rb:gnd) ];
      q0dat = hsel ~q1:s.q1dat ~bus:f_dat ~cur:s.q0dat;
      q0n = hsel ~q1:s.q1n ~bus:f_n ~cur:(mux2 (rpt &: ~:uword) s.gn s.q0n);
      q0tx = hsel ~q1:s.q1tx ~bus:f_tx ~cur:(mux2 perd tx' s.q0tx);
      q0keep = hsel ~q1:s.q1keep ~bus:f_keep ~cur:(mux2 perd keep' s.q0keep);
      q0last = hsel ~q1:s.q1last ~bus:f_last ~cur:(mux2 perd last' s.q0last);
      q0rep = hsel ~q1:s.q1rep ~bus:f_rep ~cur:(mux2 perd rep' s.q0rep);
      q0seg = hsel ~q1:s.q1seg ~bus:f_seg ~cur:s.q0seg;
      q0mon = hsel ~q1:s.q1mon ~bus:f_mon ~cur:s.q0mon;
      q0arb = hsel ~q1:s.q1arb ~bus:f_arb ~cur:s.q0arb;
      q0raw = hsel ~q1:s.q1raw ~bus:f_raw ~cur:s.q0raw;
      q0fol = hsel ~q1:s.q1fol ~bus:f_fol ~cur:s.q0fol;
      q0alt = hsel ~q1:s.q1alt ~bus:f_alt ~cur:s.q0alt;
      q0s = mux2 (head_from_q1 |: push0) gnd (mux2 rearm gnd (mux2 startword vdd s.q0s));
      q1dat = p1 s.q1dat f_dat; q1n = p1 s.q1n f_n; q1tx = p1 s.q1tx f_tx; q1keep = p1 s.q1keep f_keep; q1last = p1 s.q1last f_last;
      q1rep = p1 s.q1rep f_rep; q1seg = p1 s.q1seg f_seg; q1mon = p1 s.q1mon f_mon; q1arb = p1 s.q1arb f_arb; q1raw = p1 s.q1raw f_raw; q1fol = p1 s.q1fol f_fol; q1alt = p1 s.q1alt f_alt;
      gk = mux2 (head_from_q1 |: push0 |: rpt |: lend) (zero lb) (gk_next ~bit_in ~at_n:(s.gk ==: s.q0n) s.gk);
      gfull = mux2 (head_from_q1 |: push0 |: rpt |: lend |: w_stop) gnd (mux2 (perd_d &: full_after) vdd s.gfull);
      gacc = mux2 head_from_q1 (acc0 ~tx:s.q1tx ~seg:s.q1seg ~mon:s.q1mon ~arb:s.q1arb s.q1dat) (mux2 push0 (acc0 ~tx:f_tx ~seg:f_seg ~mon:f_mon ~arb:f_arb f_dat) (mux2 (rpt &: un &: ~:tx') marker (mux2 bit_in acc_sh s.gacc)));
      ghunt = mux2 (w_stop |: gmatch) gnd (mux2 gstart vdd s.ghunt);
      ghist = mux2 gstart (repeat idle_cell d) (mux2 (s.ghunt &: perd) hist_new s.ghist);
      gn = mux2 acc f_n s.gn;
      glast = mux2 startseg s.q0last (mux2 tail last' s.glast);
      (* a word that ends at a read that takes no bit (the coder's constant
         cells after its last) deposits its bits as they are *)
      gbuf = mux2 (deposit &: ~:over) (mux2 stamp_ev (sel_bottom i.tbase d) (mux2 (lend |: ~:bit_in) s.gacc acc_sh)) s.gbuf;
      gres = mux2 w_stop gnd (mux2 (deposit &: ~:over) vdd (mux2 i.rd gnd s.gres));
      gfl = set |: (s.gfl &: ~:clr);
      glvl =
        prio ~default:(mux2 (s.gseg &: s.gfol &: g_ch) (bit i.nets 3) (mux2 (ifol &: g_off &: ~:(s.gseg)) (bit i.nets 3) s.glvl))
          [ (stop_like |: (idle &: ~:(s.gseg)) |: gpark, idle_l); (startseg, mux2 s.q0fol (bit i.nets 3) s.q0keep); (word_ev, word_lvl) ];
      glane =
        prio ~default:(mux2 (s.gseg &: s.gfol &: g_ch) (rep3 (bit i.nets 3)) (mux2 (ifol &: g_off &: ~:(s.gseg)) (rep3 (bit i.nets 3)) s.glane))
          [ (stop_like |: (idle &: ~:(s.gseg)) |: gpark, rep3 idle_l); (startseg, rep3 (mux2 s.q0fol (bit i.nets 3) s.q0keep)); (word_ev, word_lane) ];
      gdrv = prio ~default:s.gdrv [ (stop_like |: (idle &: ~:(s.gseg)), idle_drv); (gpark, gnd); (start |: nextb, match p.mutant with `Shadow_drives -> txs | _ -> s.q0tx) ];
      gph =
        prio ~default:s.gph
          [ (stop_like |: gpark, phc ph_off); (startseg, phc ph_ch); (word_ev, mux2 ck (phc 3) (phc ph_rd)); (idle, phc ph_off);
            (cw_load, phc ph_ch); (perd, mux2 rearm (phc ph_off) (mux2 ck (phc ph_cw) (phc ph_ch))) ];
      gcnt = mux2 (startseg |: word_ev |: cw_load |: perd |: rd_restart) one (mux2 (g_ch |: g_rd) (s.gcnt +:. 1) s.gcnt);
      gtgt = prio ~default:s.gtgt [ (startseg, sel_bottom s.q0dat w); (word_ev, a_of s.gsel); (cw_load |: rd_restart, a_of s.gsel); (perd, mux2 b_sel s.b2 s.b) ];
      gseg = mux2 (stop_like |: gpark) gnd (mux2 pech startseg s.gseg);
      gsraw = mux2 pech (startseg &: s.q0raw) s.gsraw;
      gfol = mux2 (stop_like |: gpark) gnd (mux2 pech (startseg &: s.q0fol) s.gfol);
      (* the coder's state: stepped at each read (a lost cell: as read);
         fresh after idle, a segment, a raw word; it holds while the coder
         is off *)
      (* while hunting s stays (the base), pl follows the line *)
      cs = prio ~default:s.cs [ (perd &: ~:(s.ghunt) &: con, mux2 s.q0raw base (mux2 lost cell_rx.nxt cell.nxt)); (fresh_now &: con, base) ];
      cpl = prio ~default:s.cpl [ (perd &: con, mux2 lost cell_rx.pl_n cell.pl_n); (fresh_now &: con, pl_e) ];
      (* the aux: a TX word's (RX: cpol) *)
      caux = mux2 word_ev (mux2 s.q0tx cell.aux (cpol s)) s.caux;
      cfresh = prio ~default:s.cfresh [ (stop_like |: idle |: startseg, vdd); (word_ev, gnd) ];
      pin1 = i.pin_s;
      nets1 = i.nets;
    },
    { pech; perd; start; startseg; startword; nextb; word_ev; idle; gpark; elig; edge_wait; head_in_buf;
      in_buffer = s.q1v |: head_in_buf; lost; lastr; keep = keep'; lend; rearm; pop0; push0; push1; head_from_q1;
      w_stop; fire; tsel; tgt_sc; b_sel; ed; eprev } )

  let step p s i = fst (step_ev p s i)

  (* the barrel's AT (barrel.ml W, the @T guard H3) for an item exact at
     [t] (its first level on the pad at t), written in cycle [now]: the
     delay segment (f, wd), holding the pin's level [lvl] and drive [drv];
     marked late unless Pkg.at_min <= t - now <= Pkg.at_max (5..4098) on
     an idle port. [t] and [now] are 16-bit. The item itself is the next
     command (by t - 3). *)
  let at_seg ~t ~now ~busy ~lvl ~drv =
    let st = Chip_pkg.Pkg.port_start in
    let delay = t -: now -:. st in
    let d_past = msb delay |: (delay <:. Chip_pkg.Pkg.at_min - st) in
    let d_far = ~:(msb delay) &: (delay >:. Chip_pkg.Pkg.at_max - st) in
    let late = d_past |: d_far |: busy in
    let delay = mux2 d_past (of_int ~width:16 1) (mux2 d_far (of_int ~width:16 4095) delay) in
    let fb k = of_int ~width:Tport.f_width (1 lsl k) in
    let z = zero Tport.f_width in
    let f = fb Tport.f_seg |: fb Tport.f_raw |: mux2 lvl (fb Tport.f_keep) z |: mux2 drv (fb Tport.f_tx) z |: mux2 late (fb Tport.f_late) z in
    (f, delay)

  (* the head's phases a and b (its pair) *)
  let a_cur s = mux2 s.gsel s.a2 s.a
  let b_cur s = mux2 s.gsel s.b2 s.b

  (* the pin's level and drive (for [at_seg]) *)
  let lvl s = s.glvl
  let drv s = s.gdrv
end
