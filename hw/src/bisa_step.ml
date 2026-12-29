(* One step of one thread under ISA A (bisa.ml sections 1-3), at the
   barrel's bus: the reference the RTL is proven against per instruction
   (barrel_isa_props.ml, formal/barrel_isa.sby, docs/verification.md
   layer 1). The data semantics (ALU, cc, CRC, event sources) are
   Bisa_sem's, the one copy; this file adds the decode (Bisa.F's fields,
   Bisa's opcodes) and what each op does to the thread and asks of the
   outside: the data SRAM, the channels (bchan's request / t_ok), the
   ports (tport.ml section 2's bus) and the condition unit (cond.ml
   section 3's bus).

   The step is split where the outside answers: [exec] at X (the op sees
   the event levels, the ports' txr / rxv / busy / flags / q, the channel's
   t_ok and ring address, the cond unit's read data) and [finish] at W
   (the data SRAM's read data, the port's txr again: an item refused there
   is retried, Bisa section 2; the time and the pin's level / drive for
   AT's delay).

   Choices where the text is silent:
   - DONE / FAIL: the next pc is not checked (the thread stops).
   - A word the encoder cannot make (a port op on 20-23, a non-cond op on
     24-31, DRV level 3, a wide CRC on an odd rd, an RDP of port >= 20)
     is outside the spec: [encodable] is false and the proof assumes it
     away.
   - PCFG's f[8:2] (sub) is compared only for reg 3 (tport reads it only
     there).
   - OUTC's popped word, if the port refuses the item in W, is held (the
     RTL's stash) and sent by the retried OUTC without a second pop; any
     other op of the thread that completes first drops it (an ~on vector
     cutting the retry: a lost word, documented in barrel.ml). *)
open! Base
open Hardcaml
module B = Bisa

module Make (C : Comb.S) = struct
  open C
  module K = Tport_contract.Make (C) (struct let signed = false end)
  module D = Bisa_sem.Make (C)

  type flags = D.flags =
    { z : t
    ; c : t
    ; n : t
    ; p : t
    }

  type on =
    { armed : t
    ; src : t (* 7 *)
    ; vec : t (* 12 *)
    }

  (* the thread's architectural state *)
  type st =
    { regs : t list (* 8 x 16 *)
    ; fl : flags
    ; tt : t (* 16 *)
    ; lr : t (* 12 *)
    ; on : on list (* 4 *)
    ; running : t
    ; done_ : t
    ; failed : t
    ; err : t (* 8 *)
    ; stash_v : t (* an OUTC's popped word held for its retry *)
    ; stash_d : t
    }

  (* the outside at X; vectors over the 20 ports / 8 channels / 8 cond
     entries *)
  type env_x =
    { time : t
    ; treached : t
    ; txr : t
    ; rxv : t
    ; busy : t
    ; pflags : t list (* 20 x 5 *)
    ; q : t list (* 20 x 16 *)
    ; pin_low : t
    ; data : t
    ; room : t
    ; level : t
    ; fired : t
    ; c_q : t (* 16 *)
    ; t_ok : t
    ; t_addr : t (* 10 *)
    ; stash_other : t
    ; page : t (* 6 *)
    ; polys : t list (* 4 x 32 *)
    }

  type env_w =
    { time_w : t
    ; txr_w : t
    ; lvl_w : t
    ; drv_w : t
    ; busy_w : t
    ; mem_dout : t
    }

  (* the chip's ports (its package's, CHIP_PKG: 20 by default); a port op
     on another port number (but a cond pseudo-port) is not encodable *)
  let nports = Chip_pkg.Pkg.current.ports
  let event e = concat_lsb (List.map e.pflags ~f:(fun f -> f <>:. 0))

  let source e src =
    D.event_src ~txr:e.txr ~rxv:e.rxv ~event:(event e) ~pin_low:e.pin_low ~data:e.data ~room:e.room ~level:e.level
      ~fired:e.fired ~treached:e.treached src
  ;;

  (* [fires st levels]: the ~on entries that fire at an issue (armed and
     their source high), and which one does: the lowest *)
  let fire (st : st) ~source =
    let hits = List.map st.on ~f:(fun o -> o.armed &: source o.src) in
    let any = List.reduce_exn hits ~f:( |: ) in
    let k = List.foldi (List.rev hits) ~init:(zero 2) ~f:(fun j acc h -> mux2 h (of_int ~width:2 (List.length hits - 1 - j)) acc) in
    any, k, mux k (List.map st.on ~f:(fun o -> o.vec))
  ;;

  (* ---- decode (Bisa.F) ---- *)
  let fld w (hi, lo) = select w hi lo

  type x =
    { (* X: *)
      blocked : t
    ; item : t (* a port item: retried if txr falls by W *)
    ; next_pc : t
    ; st' : st (* with the X effects; W's register load below *)
    ; ld : t (* rd := the data SRAM's word at W (LD LDX POP) *)
    ; ld_rd : t
    ; nowait_empty : t
    ; mem_ren : t
    ; mem_wen : t
    ; mem_addr : t
    ; mem_din : t
    ; ch_push : t
    ; ch_pop : t
    ; ch_sel : t
    ; c_rd : t
    ; c_rsel : t
    ; c_rcnt : t
    ; (* W commands *)
      p_cmd : t
    ; p_port : t
    ; p_op : t
    ; p_f : t
    ; p_fmask : t
    ; p_wd : t
    ; p_wd_care : t
    ; p_wdmask : t (* the bits of wd the port reads (an item: the low n) *)
    ; p_rd : t
    ; outc : t (* the word is the popped one: OUTC *)
    ; outc_mine : t
    ; msb_n : t (* OUT / OUTC msb: n (5 bits), else 0 *)
    ; at : t
    ; c_cmd : t
    ; c_op : t
    ; c_k : t
    ; c_fld : t
    ; c_fld_care : t
    ; c_wd : t
    ; addr : t (* the op's own address *)
    ; tt_x : t
    ; stash_take : t (* if refused in W, the word goes to the stash *)
    }

  let fw = Tport.f_width
  let fbit k = of_int ~width:fw (1 lsl k)
  let onehot5 p = sel_bottom (binary_to_onehot p) nports

  (* the low n bits of v reversed (n 5 bits, 1..16) *)
  let brev_n v n = D.out_word ~msb:vdd ~n v

  (* [encodable w]: the words the spec covers (see the top) *)
  let encodable w =
    let op = fld w B.F.op
    and port = fld w B.F.port in
    let is k = op ==:. k in
    let any l = List.fold l ~init:gnd ~f:(fun a k -> a |: is k) in
    let cond = select port 4 3 ==:. 3 in
    let real = port <:. nports in
    let cond_ok = any [ B.op_pcfg; B.op_pcfgi; B.op_pstat; B.op_pabort; B.op_in ] in
    let port_op = any [ B.op_out; B.op_in; B.op_pcfg; B.op_pcfgi; B.op_pstat; B.op_pabort; B.op_drv; B.op_outc; B.op_inc; B.op_rdp ] in
    let crc_ok = ~:(is B.op_crc &: bit w B.F.c_wide &: bit w (snd B.F.rd)) in
    let drv_ok = ~:(is B.op_drv &: (sel_bottom (fld w B.F.aux) 2 ==:. 3)) (* level = aux 1:0; 3 undefined *) in
    (~:port_op |: real |: (cond &: cond_ok)) &: crc_ok &: drv_ok
  ;;

  (* the records muxed field by field *)
  let zip_flags m (a : flags) (b : flags) = { z = m a.z b.z; c = m a.c b.c; n = m a.n b.n; p = m a.p b.p }


  let zip_st m (a : st) (b : st) =
    { regs = List.map2_exn a.regs b.regs ~f:m
    ; fl = zip_flags m a.fl b.fl
    ; tt = m a.tt b.tt
    ; lr = m a.lr b.lr
    ; on =
        List.map2_exn a.on b.on ~f:(fun (x : on) (y : on) ->
          { armed = m x.armed y.armed; src = m x.src y.src; vec = m x.vec y.vec })
    ; running = m a.running b.running
    ; done_ = m a.done_ b.done_
    ; failed = m a.failed b.failed
    ; err = m a.err b.err
    ; stash_v = m a.stash_v b.stash_v
    ; stash_d = m a.stash_d b.stash_d
    }


  let zip_x m (a : x) (b : x) =
    { blocked = m a.blocked b.blocked; item = m a.item b.item; next_pc = m a.next_pc b.next_pc; st' = zip_st m a.st' b.st'
    ; ld = m a.ld b.ld; ld_rd = m a.ld_rd b.ld_rd; nowait_empty = m a.nowait_empty b.nowait_empty
    ; mem_ren = m a.mem_ren b.mem_ren; mem_wen = m a.mem_wen b.mem_wen; mem_addr = m a.mem_addr b.mem_addr
    ; mem_din = m a.mem_din b.mem_din; ch_push = m a.ch_push b.ch_push; ch_pop = m a.ch_pop b.ch_pop; ch_sel = m a.ch_sel b.ch_sel
    ; c_rd = m a.c_rd b.c_rd; c_rsel = m a.c_rsel b.c_rsel; c_rcnt = m a.c_rcnt b.c_rcnt; p_cmd = m a.p_cmd b.p_cmd
    ; p_port = m a.p_port b.p_port; p_op = m a.p_op b.p_op; p_f = m a.p_f b.p_f; p_fmask = m a.p_fmask b.p_fmask
    ; p_wd = m a.p_wd b.p_wd; p_wd_care = m a.p_wd_care b.p_wd_care; p_wdmask = m a.p_wdmask b.p_wdmask; p_rd = m a.p_rd b.p_rd; outc = m a.outc b.outc
    ; outc_mine = m a.outc_mine b.outc_mine; msb_n = m a.msb_n b.msb_n; at = m a.at b.at; c_cmd = m a.c_cmd b.c_cmd
    ; c_op = m a.c_op b.c_op; c_k = m a.c_k b.c_k; c_fld = m a.c_fld b.c_fld; c_fld_care = m a.c_fld_care b.c_fld_care
    ; c_wd = m a.c_wd b.c_wd; addr = m a.addr b.addr; tt_x = m a.tt_x b.tt_x; stash_take = m a.stash_take b.stash_take }
  ;;


  let mux2_st c = zip_st (mux2 c)
  let mux2_x c = zip_x (mux2 c)

  let exec ~(st : st) ~word:w ~addr ~(e : env_x) : x =
    let op = fld w B.F.op in
    let is k = op ==:. k in
    let rd = fld w B.F.rd
    and ra = fld w B.F.ra
    and rb = fld w B.F.rb
    and ib = bit w B.F.imm_bit
    and imm = fld w B.F.imm
    and imm8 = fld w B.F.imm8
    and target = fld w B.F.target
    and port = fld w B.F.port
    and pn = fld w B.F.n
    and pf = fld w B.F.pf
    and rs = fld w B.F.rs
    and aux = fld w B.F.aux in
    let reg i = mux i st.regs in
    let setr i v regs = List.mapi regs ~f:(fun j r -> mux2 (i ==:. j) v r) in
    let pc1 = addr +:. 1 in
    let defined = List.fold B.opcodes ~init:gnd ~f:(fun a k -> a |: is k) in
    let nop = w ==:. 0 in
    let undef = ~:defined &: ~:nop in
    let cond = select port 4 3 ==:. 3 in
    let ck = select port 2 0 in
    let pbit v = mux port (bits_lsb v @ List.init 12 ~f:(fun _ -> gnd)) in
    let pword l = mux port (l @ List.init 12 ~f:(fun _ -> zero (width (List.hd_exn l)))) in
    let src_val b = mux2 ib imm (reg b) in
    (* the default: nothing happens, the next op follows *)
    let base =
      { blocked = gnd; item = gnd; next_pc = pc1; st' = { st with stash_v = gnd }; ld = gnd; ld_rd = rd; nowait_empty = gnd
      ; mem_ren = gnd; mem_wen = gnd; mem_addr = zero 10; mem_din = zero 16; ch_push = gnd; ch_pop = gnd; ch_sel = zero 3
      ; c_rd = gnd; c_rsel = zero 3; c_rcnt = gnd; p_cmd = gnd; p_port = port; p_op = zero 2; p_f = zero fw; p_fmask = ones fw
      ; p_wd = zero 16; p_wd_care = gnd; p_wdmask = ones 16; p_rd = zero nports; outc = gnd; outc_mine = gnd; msb_n = zero 5; at = gnd
      ; c_cmd = gnd; c_op = zero 2; c_k = ck; c_fld = zero 3; c_fld_care = gnd; c_wd = zero 16; addr; tt_x = st.tt
      ; stash_take = gnd }
    in
    let wr i v x = { x with st' = { x.st' with regs = setr i v x.st'.regs } } in
    let flags f x = { x with st' = { x.st' with fl = f } } in
    let block c x =
      (* blocked: no effect but the retry (and a held stash stays) *)
      { x with blocked = c }
    in
    (* the count of OUT / IN: n field, or (nr) rs's register: 1..16 *)
    let count ~nr = mux2 nr (uresize (sel_bottom (reg rs) 4 -:. 1) 5 +:. 1) (uresize pn 5 +:. 1) in
    let align al_raw al_msb n qv = D.align ~msb:al_msb ~raw:al_raw ~n qv in
    let abit k = bit aux k in
    let cases =
      (* ALU, R and I *)
      List.map B.alu_ops ~f:(fun f ->
        let auxv = imm (* aux = word 15:0 in both forms (bisa.ml, r4-single) *) in
        let v, fl = D.alu f ~rd:(reg rd) ~a:(reg ra) ~b:(src_val rb) ~aux:auxv st.fl in
        ( is (B.alu_code f)
        , let x = flags fl base in
          match v with
          | Some v -> wr rd v x
          | None -> x ))
      @ [ (is B.op_ldi, wr rd imm base)
        ; ( is B.op_crc
          , let wide = bit imm B.F.c_wide in
            let pr = select rd 2 1 (* the pair rd = 2pr, 2pr+1 *) in
            let lo = reg (mux2 wide (pr @: gnd) rd)
            and hi = reg (pr @: vdd) in
            let l', h' =
              D.crc ~wide ~poly32:(mux (select imm 6 5) e.polys) ~rd:lo ~rd1:hi ~rb:(reg rb) ~nm1:(select imm 2 0)
                ~lsb:(bit imm B.F.c_lsb) ~hi:(bit imm B.F.c_hi)
            in
            let x = wr (mux2 wide (pr @: gnd) rd) l' base in
            { x with st' = { x.st' with regs = List.mapi x.st'.regs ~f:(fun j r -> mux2 (wide &: ((pr @: vdd) ==:. j)) h' r) } } )
        ]
      @
      let paddr = (e.page @: zero 4) +: sel_bottom imm 10 in
      let xaddr = sel_bottom (reg ra) 10 +: sel_bottom imm 10 in
      [ is B.op_ld, { base with ld = vdd; mem_ren = vdd; mem_addr = paddr }
      ; is B.op_st, { base with mem_wen = vdd; mem_addr = paddr; mem_din = reg rd }
      ; is B.op_ldx, { base with ld = vdd; mem_ren = vdd; mem_addr = xaddr }
      ; is B.op_stx, { base with mem_wen = vdd; mem_addr = xaddr; mem_din = reg rd }
      ; ( is B.op_push
        , block ~:(e.t_ok) { base with ch_push = vdd; ch_sel = rb; mem_wen = e.t_ok; mem_addr = e.t_addr; mem_din = reg rd } )
      ; ( is B.op_pop
        , let nowait = bit imm B.F.m_nowait in
          let x = { base with ch_pop = vdd; ch_sel = rb; mem_ren = e.t_ok; mem_addr = e.t_addr; ld = e.t_ok } in
          let x = { x with nowait_empty = nowait &: ~:(e.t_ok) } in
          let x = mux2_x nowait (flags { st.fl with p = ~:(e.t_ok) } x) x in
          block (~:nowait &: ~:(e.t_ok)) x )
      ; is B.op_chk, flags { st.fl with z = ~:(mux rb (bits_lsb e.data)); c = mux rb (bits_lsb e.room) } base
      ]
      @ (* ports *)
      let txr = pbit e.txr
      and rxv = pbit e.rxv in
      let item c x = block ~:txr { x with item = vdd; p_cmd = c } in
      let pfl = pword e.pflags in
      [ ( is B.op_out &: ~:(abit B.F.a_at)
        , let n = count ~nr:(abit B.F.a_nr) in
          let msb = abit B.F.a_msb in
          let v = reg rd in
          item vdd
            { base with
              p_op = of_int ~width:2 Tport.op_item
            ; p_f = uresize (pf @: sel_bottom (n -:. 1) 4) fw
            ; p_wd = D.out_word ~msb ~n v
              (* the word is used only by a tx, keep or seg item (Bisa.effects) *)
            ; p_wd_care = bit pf 0 |: bit pf 1 |: bit pf 4
            ; p_wdmask = D.mask16 n
            } )
      ; ( is B.op_out &: abit B.F.a_at
        , item vdd { base with p_op = of_int ~width:2 Tport.op_item; at = vdd; p_wd_care = vdd } )
      ; ( is B.op_drv
        , let lv = sel_bottom aux 2 in
          item
            vdd
            { base with
              p_op = of_int ~width:2 Tport.op_item
            ; p_f =
                fbit Tport.f_seg |: fbit Tport.f_raw |: fbit Tport.f_last
                |: mux2 (lv ==:. 1) (fbit Tport.f_keep) (zero fw)
                |: mux2 (lv ==:. 2) (zero fw) (fbit Tport.f_tx)
            ; p_wd = of_int ~width:16 1
            ; p_wd_care = vdd
            } )
      ; ( is B.op_in &: ~:cond
        , let n = count ~nr:(abit B.F.a_nr) in
          let v = align (abit B.F.a_raw) (abit B.F.a_msb) n (pword e.q) in
          let x = wr rd v (flags { st.fl with p = pbit (event e) } base) in
          block ~:rxv { x with p_rd = onehot5 port } )
      ; ( is B.op_in &: cond
        , let cnt = bit pf 1 in
          let x = wr rd e.c_q (flags { st.fl with p = gnd } base) in
          let x = { x with c_rd = vdd; c_rsel = ck; c_rcnt = cnt } in
          let x =
            mux2_x cnt x { x with c_cmd = vdd; c_op = of_int ~width:2 Cond.op_clr; c_wd = zero 8 @: binary_to_onehot ck }
          in
          block (~:cnt &: ~:(mux ck (bits_lsb e.fired))) x )
      ; ( (is B.op_pcfg |: is B.op_pcfgi) &: ~:cond
        , let i = is B.op_pcfgi in
          let reg3 = mux2 i (uresize (fld w B.F.ci_reg) 2) (sel_bottom aux 2) in
          let sub = mux2 i (mux2 (reg3 ==:. 3) (uresize (fld w B.F.ci_sub) 7) (zero 7)) pf in
          block
            (pbit e.busy)
            { base with
              p_cmd = vdd
            ; p_op = of_int ~width:2 Tport.op_cfg
            ; p_f = uresize (sub @: reg3) fw
            ; p_fmask = mux2 (reg3 ==:. 3) (ones fw) (uresize (ones 2) fw) |: (ones 4 @: zero 9)
            ; p_wd = mux2 i imm (reg rd)
            ; p_wd_care = vdd
            } )
      ; ( (is B.op_pcfg |: is B.op_pcfgi) &: cond
        , let i = is B.op_pcfgi in
          let a = mux2 i (fld w B.F.ci_sub @: fld w B.F.ci_reg) aux in
          let valid = (a <:. 4) |: (a ==:. B.ca_sflg) |: (a ==:. B.ca_pad) |: (a ==:. B.ca_clr) in
          { base with
            c_cmd = valid
          ; c_op =
              mux2 (a <:. 4) (of_int ~width:2 Cond.op_cfg)
                (mux2 (a ==:. B.ca_sflg) (of_int ~width:2 Cond.op_sflg)
                   (mux2 (a ==:. B.ca_pad) (of_int ~width:2 Cond.op_pad) (of_int ~width:2 Cond.op_clr)))
          ; c_fld = sel_bottom a 3
          ; c_fld_care = a <:. 4
          ; c_wd = mux2 i imm (reg rd)
          } )
      ; ( is B.op_pstat &: ~:cond
        , let v = K.pstat ~late:(bit pfl Tport.fl_late) ~busy:(pbit e.busy) ~rxv ~txr ~flags:pfl in
          wr rd v { base with p_cmd = vdd; p_op = of_int ~width:2 Tport.op_clr; p_f = uresize pfl fw; p_fmask = uresize (ones 5) fw } )
      ; ( is B.op_pstat &: cond
        , let fk = mux ck (bits_lsb e.fired)
          and lk = mux ck (bits_lsb e.level) in
          wr rd (uresize (fk @: lk @: zero 4) 16)
            { base with c_cmd = vdd; c_op = of_int ~width:2 Cond.op_clr; c_wd = zero 8 @: mux2 fk (binary_to_onehot ck) (zero 8) } )
      ; is B.op_pabort &: ~:cond, { base with p_cmd = vdd; p_op = of_int ~width:2 Tport.op_stop; p_fmask = zero fw }
      ; ( is B.op_pabort &: cond
        , { base with c_cmd = vdd; c_op = of_int ~width:2 Cond.op_clr; c_wd = binary_to_onehot ck @: binary_to_onehot ck } )
      ; ( is B.op_outc
        , let n = uresize pn 5 +:. 1 in
          let mine = st.stash_v in
          let pop = txr &: ~:mine &: ~:(e.stash_other) in
          let x =
            { base with
              p_op = of_int ~width:2 Tport.op_item
            ; p_f = uresize (pf @: pn) fw
            ; p_wd_care = vdd
            ; p_wdmask = D.mask16 n
            ; outc = vdd
            ; outc_mine = mine
            ; msb_n = mux2 (abit B.F.a_msb) n (zero 5)
            ; ch_pop = pop
            ; ch_sel = rd
            ; mem_ren = pop &: e.t_ok
            ; mem_addr = e.t_addr
            ; stash_take = vdd
            }
          in
          block (~:txr |: (~:mine &: (e.stash_other |: ~:(e.t_ok)))) { x with item = vdd; p_cmd = vdd } )
      ; ( is B.op_inc
        , let n = uresize pn 5 +:. 1 in
          let v = align (abit B.F.a_raw) (abit B.F.a_msb) n (pword e.q) in
          let x = flags { st.fl with p = pbit (event e) } base in
          block
            (~:rxv |: ~:(e.t_ok))
            { x with ch_push = rxv; ch_sel = rd; mem_wen = rxv &: e.t_ok; mem_addr = e.t_addr; mem_din = v; p_rd = onehot5 port } )
      ; is B.op_time, wr rd e.time base
      ; is B.op_sett, { base with st' = { base.st' with tt = reg ra } }
      ; ( is B.op_addt
        , { base with st' = { base.st' with tt = mux2 (lsb rd) e.time st.tt +: src_val rb } } )
      ; is B.op_rdp, wr rd (uresize ~:(pbit e.pin_low) 16) base
      ; is B.op_evt, wr rd (uresize (source e (select imm 6 0)) 16) base
      ]
      @ (* control *)
      let j c x = { x with next_pc = mux2 c target pc1 } in
      let a = reg rd in
      let i8 = uresize imm8 16 in
      [ is B.op_b, j (D.cc_code st.fl (fld w B.F.cc)) base
      ; is B.op_beqi, j (a ==: i8) base
      ; is B.op_bnei, j (a <>: i8) base
      ; is B.op_bltui, j (a <: i8) base
      ; is B.op_dbnz, j (a <>:. 1) (wr rd (a -:. 1) base)
      ; is B.op_jmp, j vdd base
      ; is B.op_call, j vdd { base with st' = { base.st' with lr = pc1 } }
      ; is B.op_ret, { base with next_pc = st.lr }
      ; is B.op_done, { base with st' = { base.st' with running = gnd; done_ = vdd } }
      ; ( is B.op_fail |: undef
        , { base with st' = { base.st' with running = gnd; failed = vdd; err = mux2 undef (of_int ~width:8 B.fail_undef) imm8 } } )
      ; ( is B.op_wait
        , let s0 = source e (fld w B.F.src0)
          and s1 = source e (fld w B.F.src1) in
          block (~:s0 &: ~:s1) { base with next_pc = mux2 s0 pc1 target } )
      ; ( is B.op_on
        , let k = fld w B.F.on_k in
          { base with
            st' =
              { base.st' with
                on =
                  List.mapi st.on ~f:(fun i o ->
                    let hit = k ==:. i in
                    { armed = hit |: o.armed; src = mux2 hit (fld w B.F.on_src) o.src; vec = mux2 hit target o.vec })
              }
          } )
      ; ( is B.op_off
        , { base with st' = { base.st' with on = List.mapi st.on ~f:(fun i o -> { o with armed = o.armed &: ~:(bit w i) }) } } )
      ]
    in
    let x = List.fold cases ~init:base ~f:(fun acc (c, x) -> mux2_x c x acc) in
    (* blocked: the state stays (pc = the op's own); requests already made *)
    let st_blk = st in
    let st' = mux2_st x.blocked st_blk x.st' in
    { x with
      st'
    ; next_pc = mux2 x.blocked addr x.next_pc
    ; mem_ren = x.mem_ren &: ~:(x.blocked)
    ; mem_wen = x.mem_wen &: ~:(x.blocked)
    ; ld = x.ld &: ~:(x.blocked)
    ; p_cmd = x.p_cmd &: ~:(x.blocked)
    ; p_rd = mux2 x.blocked (zero nports) x.p_rd
    ; c_cmd = x.c_cmd &: ~:(x.blocked)
    }
  ;;

  (* W: the item's acceptance, the loaded word, the command's late parts.
     Returns the final state, whether the op was retried, its next pc and
     the W command's word / flags *)
  type w =
    { st_f : st
    ; retry : t
    ; pc_f : t
    ; wd : t
    ; f : t
    }

  let finish ~(st0 : st) (x : x) (e : env_w) =
    let pbit v = mux x.p_port (bits_lsb v @ List.init 12 ~f:(fun _ -> gnd)) in
    let retry = x.item &: x.p_cmd &: ~:(pbit e.txr_w) in
    (* the word: OUTC's popped (or held) one *)
    let word = mux2 x.outc_mine st0.stash_d e.mem_dout in
    let wd_outc = D.out_word ~msb:(x.msb_n <>:. 0) ~n:(mux2 (x.msb_n ==:. 0) (of_int ~width:5 16) x.msb_n) word in
    (* AT: d = T - w - 3 (w the W cycle), guarded: exact for
       5 <= T - w <= 4098 (Bisa 5: T - w = 4, d = 1, is late) *)
    let d = x.tt_x -: e.time_w -:. 3 in
    let past = msb d |: (d <:. 2) in
    let far = ~:(msb d) &: (d >=:. 4096) in
    let late = past |: far |: pbit e.busy_w in
    let at_wd = mux2 past (of_int ~width:16 1) (mux2 far (of_int ~width:16 4095) d) in
    let at_f =
      fbit Tport.f_seg |: fbit Tport.f_raw
      |: mux2 (pbit e.lvl_w) (fbit Tport.f_keep) (zero fw)
      |: mux2 (pbit e.drv_w) (fbit Tport.f_tx) (zero fw)
      |: mux2 late (fbit Tport.f_late) (zero fw)
    in
    let wd = mux2 x.at at_wd (mux2 x.outc wd_outc x.p_wd) in
    let f = mux2 x.at at_f x.p_f in
    let ldv = mux2 x.nowait_empty (zero 16) e.mem_dout in
    let st_ok =
      { x.st' with
        regs = List.mapi x.st'.regs ~f:(fun j r -> mux2 ((x.ld |: x.nowait_empty) &: (x.ld_rd ==:. j)) ldv r)
      }
    in
    (* refused: the op did not happen; OUTC keeps its word *)
    let st_retry = { st0 with stash_v = mux2 x.outc vdd gnd; stash_d = mux2 x.outc word st0.stash_d } in
    { st_f = mux2_st retry st_retry st_ok; retry; pc_f = mux2 retry x.addr x.next_pc; wd; f }
  ;;
end
