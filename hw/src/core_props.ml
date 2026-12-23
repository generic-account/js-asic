(* Properties of [Core] (isa.ml sections 3-5), for a small engine
   ([params] below). Every input is free, the host's bus included; the
   program store is a free word that stays the same while its address
   does (an over-approximation of any program). [ok] must be 1 in every
   cycle after the first ([clear] is held in cycle 0). The word's fields
   are decoded here again from [Isa.layout].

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
   5. Drives commit only at a timed step's first act (a TIMED that is not
      CONT, a START, a waiting POP's S) or as a cut's target acts; while
      running, outside a commit and X, the core's drives do not change.
   6. A cut never happens mid-run: in a run cycle a cut comes only in the
      last cycle of a word whose NX is not SEQ.
   7. MID takes effect only when its word acts (a START: as it becomes
      current): AS changes only then, to that word's set, and BF loses
      bits only by that word's MS. *)
open! Base
open Hardcaml
open Signal

let name = "core_props"

let params =
  let p =
    { Isa.reg_bits = 0
    ; rf_words = 2
    ; pc_bits = 8
    ; flags = 2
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
    ; chan_e0 : 'a [@bits 16]
    ; chan_e1 : 'a [@bits 16]
    ; chan_has : 'a [@bits p.channels]
    ; chan_words : 'a list [@length p.channels] [@bits 16]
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
  let _o, (m : K.monitor) =
    K.create_with_monitor
      ram
      { K.I.clock = i.clock
      ; clear = i.clear
      ; bus = i.bus
      ; pin_level = i.pin_level
      ; chan_e0 = i.chan_e0
      ; chan_e1 = i.chan_e1
      ; chan_has = i.chan_has
      ; chan_words = i.chan_words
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
    ; issued = nm m.issued "issued"
    ; cut_first = nm m.cut_first "cut_first"
    ; pop_s = nm m.pop_s "pop_s"
    ; armed = nm m.armed "armed"
    ; armed_before = nm m.armed_before "armed_before"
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
  let ms = fld (Run_op 0) "ms" in
  let rw = u <=:. Isa.u_imm in
  let is_timed = u ==:. Isa.u_timed in
  let is_item = u ==:. Isa.u_item in
  let is_start = is_item &: (fld (Item_kind 0) "st" <>:. 0) in
  let cont = is_timed &: fld Timed_word "cont" in
  let dl = mux2 (u ==:. Isa.u_run) (fld (Run_op 0) "dl") (fld (Imm_op 1) "dl") in
  let nx_is c = nx ==:. Isa.code Isa.nx_codes c in
  let nx_end = nx_is Done |: nx_is Fail in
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
  let n =
    reg_fb spec ~width:3 ~f:(fun n -> mux2 leaves (zero 3) (mux2 (m.acting &: (n <>:. 7)) (n +:. 1) n))
  in
  check (n ==: m.k) (* the core's own count: a strengthening for induction *);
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
    List.foldi (List.rev m.on_targets) ~init:(zero pcb) ~f:(fun j acc tg ->
      mux2 (bit m.on_hit (p.on_entries - 1 - j)) tg acc)
  in
  check (after m.on_now (m.pc ==: past first_target));
  check (after m.event_now (m.pc ==: past i.bit.vector));
  (* 2. drives: [drove] = a DRV executed earlier in the current run *)
  let is_drv = (u ==:. Isa.u_run) &: (fld (Run_op 0) "op" ==:. Isa.op_code (Drv { pin = 0; level = Low })) in
  let drove = reg_fb spec ~width:1 ~f:(fun d -> m.run &: ~:(m.cut) &: (d |: (m.exec &: is_drv))) in
  check (implies (m.commit &: m.run) ~:drove);
  let same_drives = (m.drive_value ==: past m.drive_value) &: (m.drive_enable ==: past m.drive_enable) in
  check (implies (valid &: m.run &: ~:(m.commit) &: ~:(m.x)) same_drives) (* X: the pins rest *);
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
    |: (was Jmp &: (m.pc ==: was_t))
    |: (was Ret &: (m.pc ==: was_lr))
  in
  let by_item =
    was Seq &: (m.pc ==: pc1)
    |: ((was Jmp |: was Br |: was Call) &: (m.pc ==: was_t))
    |: (was Ret &: (m.pc ==: was_lr))
  in
  (* what NX each format allows (Isa.check_word); others are not constrained *)
  let legal =
    let any l = reduce ~f:( |: ) (List.map l ~f:nx_is) in
    mux u [ vdd; ~:(nx_is Br); any [ Seq; Br; Jmp; Ret ]; any [ Seq; Br; Jmp; Call; Ret ] ]
  in
  check
    (implies (adv &: past legal) (mux2 (past is_timed) by_timed (mux2 (past is_item) by_item by_rw)));
  (* any word coded CALL (on a TIMED it is illegal, and acts as one) *)
  let called = past (m.advance &: nx_is Call) in
  check (implies (valid &: ~:called) (m.lr ==: was_lr));
  check (implies (valid &: called) (m.lr ==: pc1));
  (* 4. DL padding *)
  check (implies m.exec (n ==:. 0));
  check (implies (m.advance &: rw) (n ==: dl));
  check (implies (m.acting &: rw &: (n ==: dl) &: ~:(m.x)) (leaves |: nx_end));
  check (implies (m.acting &: rw) (n <=: dl));
  (* 5. drives commit only at a timed step's first act, or a cut target's *)
  let first_of_step = (is_timed &: ~:cont) |: is_start in
  check (implies m.commit ((m.act &: (first_of_step |: m.cut_first)) |: m.pop_s));
  check (implies (valid &: m.running &: past (m.running &: ~:(m.x)) &: ~:(m.x) &: ~:(m.commit)) same_drives);
  (* 6. a cut never happens mid-run *)
  check (implies (m.run &: m.cut) ((n ==: dl) &: ~:(nx_is Seq)));
  (* 7. MID only as its word acts *)
  let acts_now = m.live &: mux2 is_start m.issued (m.act |: m.pop_s) in
  check (implies (m.armed <>: m.armed_before) (acts_now &: (mid <>:. 0)));
  check (implies ((m.bf_before &: ~:(m.bf_now)) <>:. 0) (acts_now &: ms));
  { O.ok = reduce ~f:( &: ) !ok }
;;
