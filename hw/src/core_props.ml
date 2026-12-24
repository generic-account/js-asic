(* Properties of [Core] (isa.ml sections 1, 3-5), for a small engine
   ([params] below). Every input is free, the host's bus and the bit unit
   included; the program store is a free word that stays the same while
   its address does (an over-approximation of any program). [ok] must be 1
   in every cycle after the first ([clear] is held in cycle 0). The word's
   fields are decoded here again from [Isa.layout].

   1. Priority, in each cycle: a stop that is cuttable is taken; else a
      fired or pending ~on that is cuttable, to the target of its first
      entry; else a bit unit event, to its vector; else the word's own end
      (by NX, a TIMED's end, an ITEM's push); at most one of them. The
      next cycle is the end, or the PC is the target.
   2. A run's drives never commit before the step ends: a commit in a run
      cycle follows no DRV of that run, and in a run cycle without one the
      core's drives (value and enable of every pin) do not change.
   3. The PC only changes as the spec allows: while a word stays (stalled,
      DL, a TIMED counting, the end waiting) the PC stays; a word that
      ends goes to PC+1, T or LR as its NX and format say; LR changes only
      by CALL, to the CALL word's PC+1.
   4. DL padding exact: a RUN/IMM word acts 1 + DL cycles: its op
      executes in the first, it ends by NX in the (1+DL)-th, and in that
      cycle something ends it (NX, a cut, an event, the end).
   5. PD (retirement table): drives commit only at a timed step's S (a
      TIMED that is not CONT, a START, a waiting POP's S) or as a cut's
      target acts; while running, outside a commit and X, the core's
      drives do not change.
   6. A cut never happens mid-run: in a run cycle a cut comes only in the
      last cycle of a word whose NX is not SEQ.
   One per row of the retirement table checkable here:
   7. MID: AS changes only in a reached word's cycle with MID <> 0 (to
      ARM[MID]) or after X (to none); BF := AS & v each cycle.
   8. reached, R: a word S1 holds (RUN/IMM with INF = 0, TIMED but CONT,
      START, UNTIL header) acts, and its MID is in force, only when the
      bit unit is not active (R + 1), or as a cut's target.
   9. release: a word S2 holds (TIMED but CONT, fresh START, pure end
      word) acts only when released (or as a cut's target); the end after
      a DONE/FAIL word's op comes only when released.
   10. acts: an ITEM acts only when the queue has room (an UNTIL header
       aside); the word after an HS item does not act before that item
       completes (hs_done), and acts at the earliest the cycle after; an
       ITEM enters the queue only as it acts, in a cycle no cut or event
       takes.
   11. S: a TIMED that is not CONT, in the cycle it acts (S), ends by its
       condition iff the condition is true in that cycle; later, iff it
       was true in the cycle before.
   12. E, EC: EC = 1 in the cycle after a timed step's E (a TIMED's end
       not into a CONT word, a waiting POP's E, an event, the bit unit's
       E, a cut in the timed domain) and after a start; else EC + 1,
       saturating. ~elapsed is stored only at a TIMED's end, never in a
       cut cycle.
   13. domain: a live word that has not acted is in the timed domain
       (cuttable at once); a run cycle is a RUN/IMM word with INF = 0 (or
       an UNTIL header) acting or acted. *)
open! Base
open Hardcaml
open Signal

let name = "core_props"

let params =
  let p =
    { Isa.reg_bits = 0
    ; rf_words = 2
    ; pc_bits = 8
    ; flags = 21 (* 33 sources: cond_bits 7, for MUX's PR >= k *)
    ; pins = 2
    ; lines = 1
    ; slots = 1
    ; stables = 1
    ; on_entries = 2
    ; on_sets = 3
    ; channels = 1
    ; contexts = 1
    ; transactions = 1
    ; crc_configs = 1
    ; copies = 1
    ; queue = 1
    ; timer_bits = 4
    ; elapsed_bits = 4
    ; stable_bits = 4
    ; crc_bits = 8
    ; fifo_words = 4
    }
  in
  { p with reg_bits = Isa.clog2 (p.rf_words + Isa.specials p) }
;;

module K = Core.Make (struct
    let p = params
    let base = 0
  end)

let p = params
let pcb = p.pc_bits

module I = struct
  type 'a t =
    { clock : 'a
    ; clear : 'a
    ; bus : 'a Reg_bus.Master.t [@rtlprefix "bus_"]
    ; pin_level : 'a [@bits p.pins]
    ; chan_count : 'a list [@length p.channels] [@bits K.count_bits]
    ; chan_entry : 'a [@bits 16]
    ; chan_ovf : 'a [@bits p.channels]
    ; chan_unf : 'a [@bits p.channels]
    ; bit : 'a K.Port.Of_bit.t [@rtlprefix "bit_"]
    ; word_in : 'a [@bits Isa.word_bits]
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t = { ok : 'a } [@@deriving hardcaml]
end

let create (i : _ I.t) : _ O.t =
  let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
  let rg d = reg spec d in
  (* the program store: a free word, kept while the address is *)
  let ram (port : Prog_store.port) =
    let addr = rg port.a_addr in
    let reading = rg (port.a_men &: port.a_ren) in
    reg_fb spec ~width:Isa.word_bits ~f:(fun dout ->
      mux2 (port.a_men &: port.a_ren &: reading &: (port.a_addr ==: addr)) dout i.word_in)
  in
  let o, (m : K.monitor) =
    K.create_with_monitor
      ram
      { K.I.clock = i.clock
      ; clear = i.clear
      ; bus = i.bus
      ; pin_level = i.pin_level
      ; chan_count = i.chan_count
      ; chan_entry = i.chan_entry
      ; chan_ovf = i.chan_ovf
      ; chan_unf = i.chan_unf
      ; bit = i.bit
      }
  in
  (* names for counterexample traces *)
  let m =
    let nm s n = s -- ("m_" ^ n) in
    { m with
      pc = nm m.pc "pc"
    ; word = nm m.word "word"
    ; running = nm m.running "running"
    ; x = nm m.x "x"
    ; live = nm m.live "live"
    ; act = nm m.act "act"
    ; acting = nm m.acting "acting"
    ; endw = nm m.endw "endw"
    ; run = nm m.run "run"
    ; cut = nm m.cut "cut"
    ; event_now = nm m.event_now "event_now"
    ; advance = nm m.advance "advance"
    ; next_pc = nm m.next_pc "next_pc"
    ; lr = nm m.lr "lr"
    ; exec = nm m.exec "exec"
    ; k = nm m.k "k"
    ; commit = nm m.commit "commit"
    ; cut_first = nm m.cut_first "cut_first"
    ; pop_s = nm m.pop_s "pop_s"
    ; armed = nm m.armed "armed"
    ; armed_before = nm m.armed_before "armed_before"
    ; ec = nm m.ec "ec"
    ; popst = nm m.popst "popst"
    }
  in
  let fld shape name =
    let f = Isa.field p shape name in
    select m.word (f.lo + f.width - 1) f.lo
  in
  let u = fld (Run_op 0) "u" in
  let nx = fld (Run_op 0) "nx" in
  let t = fld (Run_op 0) "t" in
  let mid = fld (Run_op 0) "mid" in
  let rw = u <=:. Isa.u_imm in
  let is_run = u ==:. Isa.u_run in
  let is_timed = u ==:. Isa.u_timed in
  let is_item = u ==:. Isa.u_item in
  let opc = fld (Run_op 0) "op" in
  let inf = rw &: mux2 is_run (fld (Run_op 0) "inf") (fld (Imm_op 1) "inf") in
  let is_header = is_item &: (fld (Item_kind 0) "kind" ==:. 4) &: fld (Item_kind 4) "hd" in
  let is_start = is_item &: (fld (Item_kind 0) "st" <>:. 0) &: ~:is_header in
  let cont = is_timed &: fld Timed_word "cont" in
  let dl = mux2 is_run (fld (Run_op 0) "dl") (fld (Imm_op 1) "dl") in
  let nx_is c = nx ==:. Isa.code Isa.nx_codes c in
  let nx_end = nx_is Done |: nx_is Fail in
  let pure_end = is_run &: (opc ==:. 0) &: (dl ==:. 0) &: ~:inf &: nx_end in
  let s1_kind = (rw &: ~:inf) |: (is_timed &: ~:cont) |: is_start |: is_header in
  (* one cycle back *)
  let valid = rg vdd in
  let past x = rg x in
  let pc1 = past (m.pc +:. 1) in
  let was_t = past t in
  let was_lr = past m.lr in
  let was nx_c = past (nx_is nx_c) in
  let ok = ref [] in
  (* each check is named ok_<n> (in order) for counterexample traces *)
  let check x = ok := (x -- Printf.sprintf "ok_%d" (List.length !ok)) :: !ok in
  let implies a b = ~:a |: b in
  let after a b = implies (valid &: past a) b in
  (* n = cycles the current word has acted (the props' own count) *)
  let leaves = m.cut |: m.event_now |: m.advance |: ~:(m.live) in
  let n = reg_fb spec ~width:3 ~f:(fun n -> mux2 (leaves |: m.x) (zero 3) (mux2 (m.acting &: (n <>:. 7)) (n +:. 1) n)) in
  check (n ==: m.k) (* the core's own count: a strengthening for induction *);
  (* a waiting POP's state only while that POP is current, not acted *)
  let pop_op = Isa.op_code (Pop { d = Reg Zero; ch = 0; j = 0; last = false; wait = false; k = 0; w = 0 }) in
  let is_pop_wait = is_run &: (opc ==:. pop_op) &: fld (Run_op pop_op) "wait" in
  check (implies (m.popst <>:. 0) (is_pop_wait &: m.live &: (n ==:. 0) &: ~:(m.endw)));
  (* 1. priority *)
  let any_on = m.on_hit <>:. 0 in
  let ends = [ m.stop_now; m.on_now; m.event_now; m.advance ] in
  check
    (List.fold ends ~init:vdd ~f:(fun acc a ->
       acc &: implies a (List.fold ends ~init:vdd ~f:(fun acc b -> if phys_equal a b then acc else acc &: ~:b))));
  check (implies (m.live &: m.cuttable &: m.stop_req) m.stop_now);
  check (implies (m.live &: m.cuttable &: any_on &: ~:(m.stop_req)) m.on_now);
  check (implies (m.live &: i.bit.event &: ~:(m.cut)) m.event_now);
  check (implies m.advance (m.live &: ~:(i.bit.event)));
  check (after m.stop_now m.x);
  let first_target =
    List.foldi (List.rev m.on_targets) ~init:(zero pcb) ~f:(fun j acc tg -> mux2 (bit m.on_hit (p.on_entries - 1 - j)) tg acc)
  in
  check (after m.on_now (m.pc ==: past first_target));
  check (after m.event_now (m.pc ==: past i.bit.vector));
  (* 2. drives: [drove] = a DRV executed earlier in the current run *)
  let is_drv = is_run &: (opc ==:. Isa.op_code (Drv { pin = 0; level = Low })) in
  let drove = reg_fb spec ~width:1 ~f:(fun d -> m.run &: ~:(m.cut) &: (d |: (m.exec &: is_drv))) in
  check (implies (m.commit &: m.run) ~:drove);
  let same_drives = (m.drive_value ==: past m.drive_value) &: (m.drive_enable ==: past m.drive_enable) in
  check (implies (valid &: m.run &: ~:(m.commit) &: ~:(m.x) &: (i.bit.pin_rel ==:. 0)) same_drives) (* X: the pins rest *);
  (* 3. PC *)
  let stays = m.live &: ~:(m.cut) &: ~:(m.event_now) &: ~:(m.advance) in
  check (after stays (m.pc ==: past m.pc));
  let adv = valid &: past m.advance in
  let by_rw =
    (was Seq |: was Next) &: (m.pc ==: pc1)
    |: ((was Jmp |: was Call) &: (m.pc ==: was_t))
    |: (was Br &: ((m.pc ==: pc1) |: (m.pc ==: was_t)))
    |: (was Ret &: (m.pc ==: was_lr))
  in
  let by_timed =
    (was Seq |: was Br) &: ((m.pc ==: pc1) |: (m.pc ==: was_t))
    |: ((was Jmp |: was Call) &: (m.pc ==: was_t))
    |: (was Ret &: (m.pc ==: was_lr))
  in
  let by_item =
    (was Seq |: was Next) &: (m.pc ==: pc1)
    |: ((was Jmp |: was Br |: was Call) &: (m.pc ==: was_t))
    |: (was Ret &: (m.pc ==: was_lr))
  in
  (* what NX each format allows (Isa.check_word); others are not constrained *)
  let legal =
    let any l = reduce ~f:( |: ) (List.map l ~f:nx_is) in
    mux u [ vdd; ~:(nx_is Br); any [ Seq; Br; Jmp; Call; Ret ]; any [ Seq; Next; Br; Jmp; Call; Ret ] ]
  in
  check (implies (adv &: past legal) (mux2 (past is_timed) by_timed (mux2 (past is_item) by_item by_rw)));
  (* any word coded CALL *)
  let called = past (m.advance &: nx_is Call) in
  check (implies (valid &: ~:called) (m.lr ==: was_lr));
  check (implies (valid &: called) (m.lr ==: pc1));
  (* 4. DL padding *)
  check (implies m.exec (n ==:. 0));
  check (implies (m.advance &: rw) (n ==: dl));
  check (implies (m.acting &: rw &: (n ==: dl) &: ~:(m.x)) (leaves |: nx_end));
  check (implies (m.acting &: rw) (n <=: dl));
  (* 5. PD: drives commit only at a timed step's S, or a cut target's act *)
  let first_of_step = (is_timed &: ~:cont) |: is_start in
  check (implies m.commit ((m.act &: (first_of_step |: m.cut_first)) |: m.pop_s));
  check
    (implies
       (valid &: m.running &: past (m.running &: ~:(m.x)) &: ~:(m.x) &: ~:(m.commit) &: (i.bit.pin_rel ==:. 0))
       same_drives);
  (* 6. a cut never happens mid-run *)
  check (implies (m.run &: m.cut) (~:(nx_is Seq) &: (is_header |: (n ==: dl))));
  (* 7. MID *)
  check (implies (m.armed <>: m.armed_before) (m.mid_now &: (mid <>:. 0)));
  check (implies (valid &: ~:(past m.x)) (m.armed_before ==: past m.armed));
  check (implies (valid &: past m.x) (m.armed_before ==:. 0));
  check (implies ~:(m.running) (m.set_no ==:. 0)) (* a strengthening for induction *);
  check (implies (valid &: ~:(past m.x)) (m.bf ==: past (m.armed &: m.on_v)));
  (* 8. reached, R: S1 *)
  check (implies (m.act &: s1_kind &: ~:(m.cut_first)) ~:(i.bit.active));
  check (implies m.mid_now (~:(i.bit.active) |: m.cut_first));
  (* 9. release: S2 *)
  let fresh = is_start &: ~:(i.bit.continues) in
  check (implies (m.act &: ((is_timed &: ~:cont) |: fresh |: pure_end) &: ~:(m.cut_first)) i.bit.released);
  check (implies (m.x &: m.endw) i.bit.released);
  (* 10. acts: S3, S4, the push *)
  check (implies (m.act &: is_item &: ~:is_header) i.bit.room);
  let hs = fld (Item_kind 0) "hs" in
  let pushed = m.act &: is_item &: ~:(m.cut) &: ~:(m.event_now) in
  (* the port's push is not gated by an event (bit_port.ml: the event,
     which may come of that very push, drops the queue) *)
  check (o.bit.push ==: (m.act &: is_item &: ~:(m.cut)));
  let hs_pend =
    reg_fb spec ~width:1 ~f:(fun h ->
      m.live &: ~:(m.cut) &: ~:(m.event_now) &: ~:(m.x) &: (h |: (pushed &: hs)) &: ~:(i.bit.hs_done))
  in
  check (hs_pend ==: m.hs_wait) (* a strengthening for induction *);
  check (implies m.act ~:hs_pend);
  (* 11. S: a TIMED's watch starts in its S *)
  let cond = fld Timed_word "c" in
  (* a source index past the last reads 0 *)
  let cond_now =
    let l = bits_lsb o.bit.sources
    and n = 1 lsl Isa.src_bits p in
    mux (sel_bottom cond (Isa.src_bits p)) (if List.length l >= n then List.take l n else l @ [ gnd ]) ^: msb cond
  in
  let t_start = m.act &: is_timed &: ~:cont in
  check (implies t_start (m.chit ==: cond_now));
  check (implies (m.acting &: is_timed &: ~:t_start &: valid &: past (m.acting &: is_timed)) (m.chit ==: past cond_now));
  (* 12. E, EC *)
  let max_ec = ones p.elapsed_bits in
  let e_any = m.pop_e |: m.event_now |: (m.live &: i.bit.e) |: (m.cut &: m.timed) in
  let host_start = i.bus.write &: (i.bus.addr ==:. Core.Map.addr p "ctrl" 0) &: bit i.bus.wdata 7 &: ~:(m.running) in
  let restart = past (e_any |: host_start) |: (past (m.live &: m.t_end) &: ~:cont) in
  check (implies (valid &: restart) (m.ec ==:. 1));
  check
    (implies (valid &: ~:restart) (m.ec ==: mux2 (past m.ec ==: max_ec) max_ec (past m.ec +:. 1)));
  check (implies m.e_store (m.t_end &: ~:(m.cut)));
  (* 13. domain *)
  check (implies (m.live &: m.first &: ~:(m.act)) m.timed);
  check (implies m.run ((rw &: ~:inf &: m.acting) |: (is_header &: m.act)));
  { O.ok = reduce ~f:( &: ) !ok }
;;
