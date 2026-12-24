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
      STOP); oe = drive and, open-drain, the level is 0.
   Helpers, for induction: the port's registers equal the ghost's (queue
   place, shift register, counts, timer, config).

   [legal]: config writes only while the port is not busy, of a valid
   mode (at most one of Manchester, clocked, stamp; resync, chars,
   readback only on plain timer lines; arb with mon); no items in stamp
   mode. *)
open! Base
open Hardcaml
open Signal

let name = "tport_props"
let d = 4
let w = 3
let lb = 2

let p =
  { Tport.d
  ; w
  ; nets = 2
  ; feat = { Tport.all with lanes = false }
  ; silicon = false
  }
;;

module T = Tport.Make (struct
    let p = p
  end)

module I = struct
  type 'a t =
    { clock : 'a
    ; clear : 'a
    ; tbase : 'a [@bits 4]
    ; pin_s : 'a
    ; nets : 'a [@bits 2]
    ; wr : 'a
    ; op : 'a [@bits 2]
    ; f : 'a [@bits 9]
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
    ; f_q = zero 9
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
  (* the config, as written (absent bits: lanes 15, csel's 7) *)
  let present = of_int ~width:16 0x7f7f in
  let gmode = reg spec ~enable:(cfgw Tport.r_mode) (i.wd &: present) in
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
  and mon = gm Tport.m_mon
  and arb = gm Tport.m_arb
  and st = gm Tport.m_stamp in
  (* what reads and edges see *)
  let net = mux2 csel (bit i.nets 1) (bit i.nets 0) in
  let netsel = nsel |: ck in
  let esrc = mux2 netsel net i.pin_s in
  let rx = mux2 (netsel &: ~:ck) net i.pin_s in
  let geprev = reg spec esrc in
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
  and q1v = wire 1
  and q1dat = wire d
  and q1n = wire lb
  and q1tx = wire 1
  and q1keep = wire 1
  and q1last = wire 1
  and q1rep = wire 1
  and q1seg = wire 1
  and gy = wire 1
  and gk = wire lb
  and gacc = wire d
  and gres = wire 1
  and gbuf = wire d
  and gn = wire lb
  and glast = wire 1
  and gfl = wire 4
  and glvl = wire 1
  and gdrv = wire 1
  and gph = wire 3
  and gcnt = wire (w + 1)
  and gtgt = wire w
  and gseg = wire 1 in
  let gst k = gph ==:. k in
  let g_off = gst Tport.ph_off
  and g_ch = gst Tport.ph_ch
  and g_rd = gst Tport.ph_rd
  and g_rw = gst Tport.ph_rw
  and g_cw = gst Tport.ph_cw in
  let head_in_buf = q0v &: ~:q0s &: gy &: ~:q1v in
  let elig = q0v &: ~:q0s &: ~:head_in_buf in
  let blk = q0v &: q0s &: q0keep &: (gk ==: q0n) in
  let txr = ~:(q1v |: head_in_buf) &: ~:gres &: ~:blk in
  let edge_wait = ~:q0seg &: ~:q0tx &: (es |: rsy) in
  let dom = gdrv &: ~:glvl in
  let mrx = manch &: ~:q0tx in
  (* timing: a count of cycles since the event; due at the target *)
  let tgt_ext = mux2 (gtgt ==:. 0) (of_int ~width:(w + 1) (1 lsl w)) (uresize gtgt (w + 1)) in
  let fire = (g_ch |: g_rd) &: (gcnt ==: tgt_ext) in
  let rs = rsy &: ~:ck &: ed &: ~:dom &: ((g_ch &: ~:gseg) |: g_rd) in
  let pech =
    (g_off &: elig &: ~:st &: (~:edge_wait |: ed))
    |: (g_ch &: (fire |: rs))
    |: (g_cw &: ed_n &: (ga ==:. 0))
  in
  let perd = (g_rd &: fire) |: (g_rw &: mux2 ck ed (rise |: fall)) in
  let start = pech &: elig in
  let startseg = start &: q0seg
  and startword = start &: ~:q0seg in
  let nextb = pech &: q0v &: q0s in
  let idle = pech &: ~:elig &: ~:(q0v &: q0s) in
  (* reads *)
  let lastr = perd &: (gk ==: q0n) in
  let lost = arb &: perd &: q0tx &: gdrv &: glvl &: ~:rx in
  let mis = mon &: perd &: q0tx &: gdrv &: (rx ^: glvl) &: ~:(arb &: glvl &: ~:rx) in
  let tx' = q0tx &: ~:lost
  and keep' = q0keep |: lost
  and rep' = q0rep |: lost
  and last' = q0last &: ~:lost in
  let q1v' = q1v &: ~:lost in
  let rot = q0rep &: q0tx in
  let acc_sh = mux2 rot (lsb gacc) rx @: select gacc (d - 1) 1 in
  let take = lastr &: q1v' in
  let rpt = lastr &: ~:take &: rep' in
  let rearm = rpt &: es &: ~:tx' in
  let tail = lastr &: ~:take &: ~:rep' in
  let stamp_ev = st &: ed in
  let deposit = (lastr &: keep') |: stamp_ev in
  let over = deposit &: gres &: ~:(i.rd) in
  (* the bus: an item is accepted when ready *)
  let acc = w_item &: txr &: ~:lost in
  let f_n = sel_bottom i.f lb
  and f_tx = bit i.f Tport.f_tx
  and f_keep = bit i.f Tport.f_keep
  and f_last = bit i.f Tport.f_last
  and f_rep = bit i.f Tport.f_rep
  and f_seg = bit i.f Tport.f_seg
  and f_dat = sel_bottom i.wd d in
  (* the queue after this cycle: the head leaves (a segment as it starts,
     a word at its last read unless it repeats); the pending one moves up;
     an accepted item goes in the first free place *)
  let pop0 = startseg |: take |: tail in
  let q0v_a = mux2 pop0 q1v' q0v in
  let q1v_a = q1v' &: ~:pop0 in
  let push0 = acc &: ~:q0v_a
  and push1 = acc &: q0v_a in
  q0v <== reg spec (mux2 w_stop gnd (q0v_a |: push0));
  q1v <== reg spec (mux2 w_stop gnd (q1v_a |: push1));
  gy <== reg spec acc;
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
  (* the word: reads done, its shift register *)
  gk
  <== reg
        spec
        (mux2 (head_from_q1 |: push0 |: rpt) (zero lb) (mux2 perd (gk +:. 1) gk));
  gacc
  <== reg spec (mux2 head_from_q1 q1dat (mux2 push0 f_dat (mux2 perd acc_sh gacc)));
  gn <== reg spec (mux2 acc f_n gn);
  glast
  <== reg spec (mux2 startseg q0last (mux2 tail last' glast));
  (* results *)
  gbuf <== reg spec (mux2 (deposit &: ~:over) (mux2 stamp_ev (sel_bottom i.tbase d) acc_sh) gbuf);
  gres <== reg spec (mux2 (deposit &: ~:over) vdd (mux2 i.rd gnd gres));
  (* flags *)
  let set = concat_lsb [ idle &: ~:glast; over; mis; lost ] in
  let clr = mux2 w_clr (sel_bottom i.f 4) (zero 4) in
  gfl <== reg spec (set |: (gfl &: ~:clr));
  (* the pin *)
  let bit0 = lsb gacc in
  glvl
  <== reg
        spec
        (priority_select_with_default
           ~default:glvl
           [ { With_valid.valid = w_stop |: (idle &: ~:gseg); value = idle_lvl }
           ; { valid = startseg; value = q0keep }
           ; { valid = startword |: nextb; value = mux2 q0tx (bit0 ^: manch) idle_lvl }
           ; { valid = perd &: manch &: q0tx; value = bit0 }
           ]);
  gdrv
  <== reg
        spec
        (priority_select_with_default
           ~default:gdrv
           [ { With_valid.valid = w_stop |: (idle &: ~:gseg); value = idle_drv }
           ; { valid = start |: nextb; value = q0tx }
           ]);
  (* the timing machine *)
  let phc k = of_int ~width:3 k in
  let one = of_int ~width:(w + 1) 1 in
  let word_ev = startword |: nextb in
  let cw_load = g_cw &: ed_n &: ~:(ga ==:. 0) in
  let rd_restart = g_rd &: rs &: ~:fire in
  gph
  <== reg
        spec
        (priority_select_with_default
           ~default:gph
           [ { With_valid.valid = w_stop; value = phc Tport.ph_off }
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
           (startseg |: word_ev |: cw_load |: perd |: rd_restart)
           one
           (mux2 (g_ch |: g_rd) (gcnt +:. 1) gcnt));
  gtgt
  <== reg
        spec
        (priority_select_with_default
           ~default:gtgt
           [ { With_valid.valid = startseg; value = sel_bottom q0dat w }
           ; { valid = word_ev |: cw_load |: rd_restart; value = ga }
           ; { valid = perd; value = mux2 mrx ga gb }
           ]);
  gseg <== reg spec (mux2 w_stop gnd (mux2 pech startseg gseg));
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
    ; ~:(m.full &: m.res)
    ; (* helpers: the port's registers are the ghost's *)
      eq m.cv (q0v &: ~:head_in_buf)
    ; eq m.full (q1v |: head_in_buf)
    ; q1v ==> q0v
    ; m.cv ==> eq m.cs q0s
    ; m.cv ==> eq m.sr gacc
    ; m.cv
      ==> (eq m.k_tx q0tx
           &: eq m.k_keep q0keep
           &: eq m.k_last q0last
           &: eq m.k_rep q0rep
           &: eq m.k_seg q0seg)
    ; m.cv ==> eq m.left (q0n -: gk)
    ; (q0v &: q0s) ==> (~:q0seg &: (gk <=: q0n))
    ; m.full ==> eq m.buf (mux2 q1v q1dat q0dat)
    ; m.full
      ==> (eq m.b_tx (mux2 q1v q1tx q0tx)
           &: eq m.b_keep (mux2 q1v q1keep q0keep)
           &: eq m.b_last (mux2 q1v q1last q0last)
           &: eq m.b_rep (mux2 q1v q1rep q0rep)
           &: eq m.b_seg (mux2 q1v q1seg q0seg)
           &: eq m.b_n (mux2 q1v q1n q0n))
    ; eq m.b_n gn
    ; (~:(m.cv) &: ~:(m.ph ==:. Tport.ph_off)) ==> eq m.k_last glast
    ; gres ==> eq m.buf gbuf
    ; eq m.ph gph
    ; eq m.sg gseg
    ; gseg ==> g_ch
    ; (g_ch |: g_rd)
      ==> (eq (m.cnt +: sel_bottom gcnt w) (gtgt +:. 1)
           &: (gcnt >=:. 1)
           &: (gcnt <=: tgt_ext))
    ; eq m.eprev geprev
    ; eq m.mode gmode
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
  (* named, so a counterexample trace shows which check fails *)
  let checks = List.mapi checks ~f:(fun k c -> c -- Printf.sprintf "check_%d" k) in
  let ok = List.reduce_exn checks ~f:( &: ) in
  (* the thread's side *)
  let v = i.wd in
  let vb k = bit v k in
  let kinds = [ vb Tport.m_manch; vb Tport.m_ck; vb Tport.m_stamp ] in
  let at_most_one l =
    List.fold l ~init:vdd ~f:(fun acc x ->
      acc &: (x ==> ~:(List.fold l ~init:gnd ~f:(fun o y -> if phys_equal x y then o else o |: y))))
  in
  let plain = ~:(List.reduce_exn kinds ~f:( |: )) in
  let valid_mode =
    at_most_one kinds
    &: ((vb Tport.m_rsy |: vb Tport.m_es |: vb Tport.m_mon) ==> plain)
    &: (vb Tport.m_arb ==> vb Tport.m_mon)
  in
  let legal =
    (w_cfg ==> ~:(o.busy))
    &: (cfgw Tport.r_mode ==> valid_mode)
    &: (w_item ==> ~:st)
  in
  { O.ok; legal }
;;
