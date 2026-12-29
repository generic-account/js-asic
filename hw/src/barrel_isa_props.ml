(* The barrel RTL refines ISA A, one instruction at a time (docs/
   verification.md layer 1; verif/hw/barrel_isa.sby, make formal-isa). Barrel.create_probed
   with every input free; a symbolic thread [c_tid] (anyconst in the
   harness: the proof holds for every thread). The reference is
   Bisa_step over Signal (its data semantics Bisa_sem's).

   Per instruction of thread T in X (live: not cancelled by a replay):
   - its address: if it came from an ~on vector (the RTL's fired bit),
     the vector of an armed entry whose source was high at its issue, the
     lowest such; else the next pc of T's previous instruction (a ghost:
     X's next pc, or a W retry's own address; the host's start pc);
   - the word: the program SRAM's output in its D cycle (free);
   - pre-state: T's context at X; its registers: the RF, with the W
     stage's write of this cycle (an older op of T) applied;
   - X: the data SRAM writes, channel and cond-read requests equal the
     spec's; every read the spec makes is made (an extra read has no
     effect: POP? on empty reads and drops the word);
   - X+1 (W): the port / cond commands, the result taken (p_rd), the
     retry (replay) equal the spec's; T's flags, T, LR, ~on entries,
     running / done / failed / err equal the spec's X part;
   - X+2: T's registers and its stash equal the spec's final state.
   Frame (every cycle): T's context changes only by T's X (or the host's
   start / stop of T), its registers only by T's W write, its stash only
   by T. Lemmas: T reached is the ISA's sticky (a ghost), the time base
   steps by 1, a cancelled op in W does nothing.

   Assumptions: the host starts / stops T only with nothing of T in F,
   D, X or W, and starts T only when it is not running (a restart of a
   running thread races its issue in that cycle: the old pc's word would
   still run); T's words are encodable (Bisa_step.encodable); t_ok only answers
   a request (bchan). Outputs: ok_<class> per instruction class, ok_infra
   for the rest; the harness asserts ok_infra and the classes picked by
   CHECK_<class> defines. *)
open! Base
open Hardcaml
open Signal
module B = Bisa
module S = Bisa_step.Make (Signal)

let name = "barrel_isa_props"

module I = struct
  type 'a t =
    { b : 'a Barrel.I.t [@rtlprefix ""]
    ; c_tid : 'a [@bits 3]
    }
  [@@deriving hardcaml]
end

(* the instruction classes: name, membership of a word *)
let classes : (string * (Signal.t -> Signal.t)) list =
  let op w = select w 31 26 in
  let is k w = op w ==:. k in
  let ib w = bit w B.F.imm_bit in
  let cond w = select w 22 21 ==:. 3 in
  let at w = bit w B.F.a_at in
  let defined w = List.fold B.opcodes ~init:gnd ~f:(fun a k -> a |: is k w) in
  List.concat_map B.alu_ops ~f:(fun f ->
    let n = B.alu_name f in
    [ n ^ "_r", (fun w -> is (B.alu_code f) w &: ~:(ib w)); n ^ "_i", fun w -> is (B.alu_code f) w &: ib w ])
  @ [ "LDI", is B.op_ldi
    ; "CRC", is B.op_crc
    ; "LD", is B.op_ld
    ; "ST", is B.op_st
    ; "LDX", is B.op_ldx
    ; "STX", is B.op_stx
    ; "PUSH", is B.op_push
    ; "POP", is B.op_pop
    ; "CHK", is B.op_chk
    ; "OUT", (fun w -> is B.op_out w &: ~:(at w))
    ; "AT", (fun w -> is B.op_out w &: at w)
    ; "DRV", is B.op_drv
    ; "IN", (fun w -> is B.op_in w &: ~:(cond w))
    ; "CIN", (fun w -> is B.op_in w &: cond w)
    ; "PCFG", (fun w -> is B.op_pcfg w &: ~:(cond w))
    ; "PCFGI", (fun w -> is B.op_pcfgi w &: ~:(cond w))
    ; "PCFG_C", (fun w -> (is B.op_pcfg w |: is B.op_pcfgi w) &: cond w)
    ; "PSTAT", (fun w -> is B.op_pstat w &: ~:(cond w))
    ; "PSTAT_C", (fun w -> is B.op_pstat w &: cond w)
    ; "PABORT", (fun w -> is B.op_pabort w &: ~:(cond w))
    ; "PABORT_C", (fun w -> is B.op_pabort w &: cond w)
    ; "OUTC", is B.op_outc
    ; "INC", is B.op_inc
    ; "TIME", is B.op_time
    ; "SETT", is B.op_sett
    ; "ADDT", is B.op_addt
    ; "RDP", is B.op_rdp
    ; "EVT", is B.op_evt
    ; "B", is B.op_b
    ; "BEQI", is B.op_beqi
    ; "BNEI", is B.op_bnei
    ; "BLTUI", is B.op_bltui
    ; "DBNZ", is B.op_dbnz
    ; "JMP", is B.op_jmp
    ; "CALL", is B.op_call
    ; "RET", is B.op_ret
    ; "DONE", is B.op_done
    ; "FAIL", is B.op_fail
    ; "WAIT", is B.op_wait
    ; "ON", is B.op_on
    ; "OFF", is B.op_off
    ; "NOP", (fun w -> w ==:. 0)
    ; "UNDEF", (fun w -> ~:(defined w) &: (w <>:. 0))
    ]
;;

module O = struct
  type 'a t =
    { ok_infra : 'a
    ; ok_cls : 'a list [@length List.length classes]
    ; reach_cls : 'a list [@length List.length classes] (* the class's r_ok is checked (cover: not vacuous) *)
    ; reach_dbg : 'a list [@length 7] (* T running, in F, D, X (live), W, X+2; host start *)
    ; ok_issue : 'a (* the issue rule (task ISSUE) *)
    ; reach_issue : 'a list [@length 2] (* an op checked and accepted; checked and held *)
    ; legal : 'a
    }
  [@@deriving hardcaml ~rtlmangle:false]
end

let create (i : _ I.t) : _ O.t =
  let bi = i.b in
  let o, pr = Barrel.create_probed bi in
  let spec = Reg_spec.create ~clock:bi.clock ~reset:bi.reset () in
  let r ?enable d = reg spec ?enable d in
  let tid = i.c_tid in
  let sel l = mux tid l in
  let implies a b = ~:a |: b in
  (* T's context *)
  let rf = List.init 8 ~f:(fun j -> sel (List.init Barrel.threads ~f:(fun t -> List.nth_exn pr.pr_regs ((8 * t) + j)))) in
  let fl4 = sel pr.pr_flags in
  let ctx_on =
    List.init Barrel.on_entries ~f:(fun k ->
      { S.armed = sel (List.nth_exn pr.pr_on_armed k)
      ; src = sel (List.nth_exn pr.pr_on_src k)
      ; vec = sel (List.nth_exn pr.pr_on_vec k)
      })
  in
  let stash_mine = pr.pr_stash_v &: (pr.pr_stash_tid ==: tid) in
  let arch regs : S.st =
    { regs
    ; fl = { z = bit fl4 0; c = bit fl4 1; n = bit fl4 2; p = bit fl4 3 }
    ; tt = sel pr.pr_tt
    ; lr = sel pr.pr_lr
    ; on = ctx_on
    ; running = sel pr.pr_running
    ; done_ = sel pr.pr_done
    ; failed = sel pr.pr_failed
    ; err = sel pr.pr_err
    ; stash_v = stash_mine
    ; stash_d = pr.pr_stash_d
    }
  in
  (* the RF with W's write of this cycle *)
  let regs_fwd =
    List.init 8 ~f:(fun j ->
      let hit = (if j land 1 = 1 then pr.pr_w_hi else pr.pr_w_lo) &: (pr.pr_w_pair ==: (tid @: of_int ~width:2 (j / 2))) in
      let d = if j land 1 = 1 then select pr.pr_w_data 31 16 else select pr.pr_w_data 15 0 in
      mux2 hit d (List.nth_exn rf j))
  in
  let st_now = arch rf in
  let st_x = arch regs_fwd in
  (* T reached: the ghost sticky *)
  let tt = st_now.tt in
  let now = ~:(msb (pr.pr_time -: tt)) in
  let g_tr = wire 1 in
  let treached = g_tr |: now in
  let split n v = split_lsb ~part_width:n v in
  let env : S.env_x =
    { time = pr.pr_time
    ; treached
    ; txr = bi.p_txr
    ; rxv = bi.p_rxv
    ; busy = bi.p_busy
    ; pflags = split Tport.nflags bi.p_flags
    ; q = split 16 bi.p_q
    ; pin_low = bi.p_watch
    ; data = bi.ch_has_data
    ; room = bi.ch_has_room
    ; level = bi.c_level
    ; fired = bi.c_fired
    ; c_q = bi.c_q
    ; t_ok = bi.ch_t_ok
    ; t_addr = bi.ch_t_addr
    ; stash_other = pr.pr_stash_other
    ; page = sel pr.pr_pages
    ; polys = pr.pr_polys
    }
  in
  let env_w : S.env_w =
    { time_w = pr.pr_time; txr_w = bi.p_txr; lvl_w = bi.p_lvl; drv_w = bi.p_drv; busy_w = bi.p_busy; mem_dout = bi.mem_dout }
  in
  let mine_f = pr.pr_issue &: (pr.pr_tid ==: tid) in
  let mine_x = pr.pr_vx_go &: (pr.pr_tidx ==: tid) in
  let mine_d = pr.pr_vd &: (pr.pr_tidd ==: tid) in
  let mine_w_any = pr.pr_vw &: (pr.pr_tidw ==: tid) in
  let mine_x_any = pr.pr_vx &: (pr.pr_tidx ==: tid) in
  (* ---- F: the ~on entries that may fire (soundness of a fire) *)
  let hits = List.map ctx_on ~f:(fun o -> o.armed &: S.source env o.src) in
  let hits_f = concat_lsb hits in
  let hits_x = r (r (mux2 mine_f hits_f (zero (width hits_f)))) in
  let word_x = r bi.instr in
  (* ---- X *)
  let firex = pr.pr_firex
  and kx = pr.pr_fire_kx in
  let st_pre =
    { st_x with
      on = List.mapi st_x.on ~f:(fun k o -> { o with armed = o.armed &: ~:(firex &: (kx ==:. k)) })
    }
  in
  let x = S.exec ~st:st_pre ~word:word_x ~addr:pr.pr_pcx ~e:env in
  let host_start = sel pr.pr_host_start
  and host_stop = sel pr.pr_host_stop in
  let g_next = wire 12 in
  let after_start = r host_start in
  let g_next_eff = mux2 after_start (sel pr.pr_pc) g_next in
  let lowest_k =
    let n = width hits_x in
    List.foldi (List.rev (bits_lsb hits_x)) ~init:(zero 2) ~f:(fun j acc h -> mux2 h (of_int ~width:2 (n - 1 - j)) acc)
  in
  let addr_ok =
    mux2
      firex
      ((hits_x <>:. 0) &: (kx ==: lowest_k) &: mux kx (List.map ctx_on ~f:(fun o -> o.armed))
       &: (pr.pr_pcx ==: mux kx (List.map ctx_on ~f:(fun o -> o.vec))))
      (pr.pr_pcx ==: g_next_eff)
  in
  let eqm m a b = (a &: m) ==: (b &: m) in
  let n name c = c -- ("h_" ^ name) in
  let x_ok =
    (* a read the spec does not make has no effect (POP? on empty reads
       and drops the word): only the spec's reads are required *)
    n "x_mem" (implies x.mem_ren o.mem_ren
    &: (o.mem_wen ==: x.mem_wen)
    &: implies (x.mem_ren |: x.mem_wen) (o.mem_addr ==: x.mem_addr)
    &: implies x.mem_wen (o.mem_din ==: x.mem_din))
    &: n "x_ch" ((o.ch_push ==: x.ch_push)
    &: (o.ch_pop ==: x.ch_pop)
    &: implies (x.ch_push |: x.ch_pop) (o.ch_sel ==: x.ch_sel))
    &: n "x_c" ((o.c_rd ==: x.c_rd)
    &: implies x.c_rd ((o.c_rsel ==: x.c_rsel) &: (o.c_rcnt ==: x.c_rcnt)))
  in
  ignore (n "mine_x" mine_x, n "word_x" word_x, n "spec_blocked" x.blocked, n "pcx" pr.pr_pcx, n "g_next" g_next_eff, n "firex" firex);
  (* ---- X+1 (W) *)
  let v1 = r mine_x in
  let x1 = S.zip_x (fun a _ -> r a) x x in
  let st0_1 = S.zip_st (fun a _ -> r a) st_pre st_pre in
  let word1 = r word_x in
  let fin = S.finish ~st0:st0_1 x1 env_w in
  let p_wr_spec = mux2 (x1.p_cmd &: (x1.p_port <:. Barrel.ports)) (sel_bottom (binary_to_onehot x1.p_port) Barrel.ports) (zero Barrel.ports) in
  let ctx_eq (a : S.st) (b : S.st) =
    (a.fl.z ==: b.fl.z) &: (a.fl.c ==: b.fl.c) &: (a.fl.n ==: b.fl.n) &: (a.fl.p ==: b.fl.p) &: (a.tt ==: b.tt)
    &: (a.lr ==: b.lr)
    &: List.fold2_exn a.on b.on ~init:vdd ~f:(fun acc (p : S.on) (q : S.on) ->
      acc &: (p.armed ==: q.armed) &: implies p.armed ((p.src ==: q.src) &: (p.vec ==: q.vec)))
    &: (a.running ==: b.running) &: (a.done_ ==: b.done_) &: (a.failed ==: b.failed)
    &: implies a.failed (a.err ==: b.err)
  in
  let w_ok =
    n "w_pwr" (o.p_wr ==: p_wr_spec)
    &: n "w_pcmd" (implies (o.p_wr <>:. 0)
         ((o.p_op ==: x1.p_op) &: eqm x1.p_fmask o.p_f fin.f &: implies x1.p_wd_care (eqm x1.p_wdmask o.p_wd fin.wd)))
    &: n "w_prd" (o.p_rd ==: x1.p_rd)
    &: n "w_c" ((o.c_wr ==: x1.c_cmd)
    &: implies o.c_wr
         ((o.c_op ==: x1.c_op) &: (o.c_k ==: x1.c_k) &: (o.p_wd ==: x1.c_wd) &: implies x1.c_fld_care (o.c_fld ==: x1.c_fld)))
    &: n "w_replay" (pr.pr_replay ==: fin.retry)
    &: n "w_ctx" (ctx_eq (arch rf) x1.st')
  in
  ignore (n "v1" v1, n "word1" word1, n "spec_wd" fin.wd, n "spec_f" fin.f, n "spec_retry" fin.retry);
  (* ---- X+2: registers and stash *)
  let v2 = r v1 in
  let fin2 = S.zip_st (fun a _ -> r a) fin.st_f fin.st_f in
  let word2 = r word1 in
  let r_ok =
    n "r_regs" (List.fold2_exn rf fin2.regs ~init:vdd ~f:(fun acc a b -> acc &: (a ==: b)))
    &: n "r_stash" ((stash_mine ==: fin2.stash_v)
    &: implies stash_mine (pr.pr_stash_d ==: fin2.stash_d))
  in
  List.iteri fin2.regs ~f:(fun j v -> ignore (n (Printf.sprintf "spec_r%d" j) v, n (Printf.sprintf "rtl_r%d" j) (List.nth_exn rf j)));
  ignore (n "v2" v2, n "word2" word2);
  (* ghosts *)
  let writes_t = mine_x &: ~:(x.blocked) &: (select word_x 31 26 ==:. B.op_sett |: (select word_x 31 26 ==:. B.op_addt)) in
  g_tr <== r (~:writes_t &: treached);
  g_next
  <== r
        (mux2 (v1 &: fin.retry) x1.addr (mux2 mine_x x.next_pc g_next_eff));
  (* frame: T's state changes only by T *)
  let ctx_now = arch rf in
  let ctx_prev = S.zip_st (fun a _ -> r a) ctx_now ctx_now in
  let host_prev = r (host_start |: host_stop) in
  let x_prev = r mine_x in
  let w_prev = r mine_w_any in
  let frame =
    implies (~:x_prev &: ~:host_prev) (ctx_eq ctx_now ctx_prev)
    &: implies (~:w_prev &: ~:host_prev)
         (List.fold2_exn ctx_now.regs ctx_prev.regs ~init:vdd ~f:(fun acc a b -> acc &: (a ==: b)))
    &: implies (~:x_prev &: ~:w_prev &: ~:host_prev)
         ((ctx_now.stash_v ==: ctx_prev.stash_v) &: implies ctx_now.stash_v (ctx_now.stash_d ==: ctx_prev.stash_d))
  in
  (* a cancelled op in W does nothing *)
  let cancelled_w = mine_w_any &: ~:v1 in
  let quiet_w =
    implies cancelled_w ((o.p_wr ==:. 0) &: ~:(o.c_wr) &: (o.p_rd ==:. 0) &: ~:(pr.pr_w_lo |: pr.pr_w_hi) &: ~:(pr.pr_replay))
  in
  let quiet_x = implies (mine_x_any &: ~:mine_x) (~:(o.mem_ren) &: ~:(o.mem_wen) &: ~:(o.ch_push) &: ~:(o.ch_pop) &: ~:(o.c_rd)) in
  let after_reset = r vdd in
  let time_ok = implies after_reset (pr.pr_time ==: r pr.pr_time +:. 1) in
  let tr_ok = sel pr.pr_treached ==: treached in
  (* the ghost pc against the RTL's: with nothing of T in D or X, the
     thread's pc register is its next instruction; a D op of T not from a
     vector (and nothing of T in X) is it *)
  let pc_inv =
    implies (~:mine_d &: ~:mine_x_any) (g_next_eff ==: sel pr.pr_pc)
    &: implies (mine_d &: ~:mine_x_any &: ~:(pr.pr_fired_d)) (pr.pr_pcd ==: g_next_eff)
  in
  ignore
    ( n "pc_t" (sel pr.pr_pc), n "mine_d" mine_d, n "mine_f" mine_f, n "mine_w" mine_w_any, n "mine_x_any" mine_x_any
    , n "pcd" pr.pr_pcd, n "fired_d" pr.pr_fired_d, n "after_start" after_start, n "host_start" host_start
    , n "retry1" (v1 &: fin.retry), n "replay" pr.pr_replay, n "running_t" (sel pr.pr_running) );
  let infra = n "i_pc" pc_inv &: n "i_frame" frame &: n "i_quiet_w" quiet_w &: n "i_quiet_x" quiet_x &: n "i_time" time_ok &: n "i_tr" tr_ok &: n "i_addr" (implies mine_x addr_ok) in
  let _infra = frame &: quiet_w &: quiet_x &: time_ok &: tr_ok &: implies mine_x addr_ok in
  (* per class *)
  let ok_cls =
    List.map classes ~f:(fun (_, inc) ->
      implies (mine_x &: inc word_x) x_ok &: implies (v1 &: inc word1) w_ok &: implies (v2 &: inc word2) r_ok)
  in
  let reach_cls = List.map classes ~f:(fun (_, inc) -> v2 &: inc word2) in
  let reach_dbg = [ sel pr.pr_running; mine_f; mine_d; mine_x; v1; v2; host_start ] in
  (* assumptions *)
  let busy_t = mine_f |: mine_d |: mine_x_any |: mine_w_any in
  let legal =
    (* T is one of the package's threads *)
    (if Barrel.threads < 8 then tid <:. Barrel.threads else vdd)
    &: implies (host_start |: host_stop) ~:busy_t
    &: implies host_start ~:(sel pr.pr_running)
    &: implies mine_x (S.encodable word_x)
    &: implies bi.ch_t_ok (o.ch_push |: o.ch_pop)
  in
  (* ---- the issue rule (hw/pkg/issue_rule.ml, the one definition; the
     checker's and compiler's Barrel_model.separation). A ghost history of
     T's last 3 accepted ops (as Barrel_model.issue keeps): each one's
     facts (Hz's, from the decoded word) and its age, the cycles since its
     fetch (F). An event that moves T other than by the rule (an op blocked
     in X and retried, a W replay, an ~on vector fetched or in D, the
     host's start / stop) forgets the history. Claim, at each D cycle whose
     F cycle was a slot of T (the RTL's slot table, cand) with T's newest
     op remembered: D accepts T's op fetched then iff, for every
     remembered op e, the fetch is at least separation (e, the op) cycles
     after e's. So every op of T issues at T's first slot at or after
     max (e's fetch + separation (e, it)) over the last 3, as
     Barrel_model.issue has it (there with the slots every [slot_gap]
     cycles); a blocked op is Barrel_model.issue_wait. *)
  let module Rs =
    Chip_pkg.Issue_rule.Make (struct
      type b = Signal.t
      type m = Signal.t
      type n = Signal.t

      let ( &: ) = ( &: )
      let ( |: ) = ( |: )
      let hit a b = (a &: b) <>:. 0
      let mux2 = mux2
      let n k = of_int ~width:3 k
    end)
  in
  let facts_of w : Rs.facts =
    let d = Bdecode.decode w in
    { reads = Barrel.Hz.reads d
    ; writes = Barrel.Hz.writes d
    ; late = Barrel.Hz.late d
    ; port_op = Barrel.Hz.port_op d
    ; port_user = Barrel.Hz.port_user d
    ; control = Barrel.Hz.control d
    }
  in
  let fpack (f : Rs.facts) = concat_msb [ f.reads; f.writes; f.late; f.port_op; f.port_user; f.control ] in
  let funpack v : Rs.facts =
    { reads = select v 19 12; writes = select v 11 4; late = bit v 3; port_op = bit v 2; port_user = bit v 1; control = bit v 0 }
  in
  let dist =
    (pr.pr_blocked_x &: (pr.pr_tidx ==: tid))
    |: (pr.pr_replay &: (pr.pr_tidw ==: tid))
    |: (pr.pr_fire_f &: (pr.pr_tid ==: tid))
    |: (pr.pr_fired_d &: (pr.pr_tidd ==: tid))
    |: host_start |: host_stop
  in
  let acc = mine_d &: pr.pr_accept_d in
  let f_d = facts_of bi.instr in
  let hist = List.init 3 ~f:(fun _ -> wire 1, wire 3, wire 20) in
  let sat a = mux2 (a ==:. 7) a (a +:. 1) in
  List.iteri hist ~f:(fun k (v, a, f) ->
    let pv, pa, pf = if k = 0 then (vdd, of_int ~width:3 1, fpack f_d) else List.nth_exn hist (k - 1) in
    v <== r (~:dist &: mux2 acc pv v);
    a <== r (mux2 acc (sat pa) (sat a));
    f <== r (mux2 acc pf f));
  let v0, a0, _ = List.hd_exn hist in
  let slot_c = r (pr.pr_cand &: (pr.pr_tid ==: tid)) in
  let chk = slot_c &: v0 &: ~:dist in
  let due =
    List.fold hist ~init:vdd ~f:(fun acc_ (v, a, f) -> acc_ &: implies v (a >: Rs.separation (funpack f) f_d))
  in
  (* lemmas: T's op in X is the newest remembered, fetched 2 cycles ago *)
  let lem = implies (mine_x_any &: v0) ((a0 ==:. 2) &: (fpack (facts_of word_x) ==: (let _, _, f = List.hd_exn hist in f))) in
  let ok_issue = n "issue_rule" (implies chk (acc ==: due)) &: n "issue_lem" lem in
  ignore (n "issue_chk" chk, n "issue_acc" acc, n "issue_due" due, n "issue_dist" dist, n "issue_a0" a0);
  let reach_issue = [ chk &: acc; chk &: ~:acc ] in
  { ok_infra = infra; ok_cls; reach_cls; reach_dbg; ok_issue; reach_issue; legal }
;;
