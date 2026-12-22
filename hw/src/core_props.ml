(* Properties of [Core] (isa.ml sections 3, 6), for a small engine
   ([params] below). Every input is free, the host's bus included; the
   program store is a free word that stays the same while its address
   does (an over-approximation of any program). [ok] must be 1 in every
   cycle after the first ([clear] is held in cycle 0). The word's fields
   are decoded here again from [Isa.layout].

   1. Priority order, in each cycle: a stop that is cuttable is taken; else
      a fired or pending ~on that is cuttable, to the target of its first
      entry; else a bit unit event, to its vector; else the word's own end
      (by NX, or a TIMED timeout); at most one of them. A cut in a run is
      at the last cycle of a word whose NX is not SEQ. The next cycle is
      the end, or the PC is the target.
   2. A run's drives never commit before the step ends: in a run cycle
      the core's drives (value and enable of every pin) do not change.
   3. The PC only changes as the spec allows: while a word stays (stalled,
      DL, a TIMED counting) the PC stays; a word that ends goes to PC+1,
      T or LR as its NX and format say (BR: PC+1 or T; TIMED: SEQ/NEXT
      PC+1 or T, JMP T, RET LR), or ends the transaction (DONE, FAIL); LR
      changes only by CALL, to the CALL word's PC+1.
   4. DL padding exact: a RUN/IMM word acts 1 + DL cycles: its op
      executes in the first, it ends by NX in the (1+DL)-th, and in that
      cycle something ends it (NX, a cut, an event). *)
open! Base
open Hardcaml
open Signal

let name = "core_props"

let params =
  { Isa.reg_bits = 4
  ; rf_words = 2
  ; pc_bits = 8
  ; flags = 2
  ; pins = 2
  ; lines = 1
  ; slots = 1
  ; stables = 1
  ; on_entries = 2
  ; channels = 1
  ; contexts = 1
  ; transactions = 1
  ; crc_configs = 1
  ; queue = 1
  ; timer_bits = 4
  ; elapsed_bits = 4
  ; stable_bits = 4
  }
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
    ; chan_entry : 'a [@bits 16]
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
      ; chan_entry = i.chan_entry
      ; chan_has = i.chan_has
      ; chan_words = i.chan_words
      ; bit = i.bit
      }
  in
  let fld shape name =
    let f = Isa.field p shape name in
    select m.word (f.lo + f.width - 1) f.lo
  in
  let u = fld (Run_op 0) "u" in
  let nx = fld (Run_op 0) "nx" in
  let t = fld (Run_op 0) "t" in
  let rw = u <=:. Isa.u_imm in
  let is_timed = u ==:. Isa.u_timed in
  let dl = mux2 (u ==:. Isa.u_run) (fld (Run_op 0) "dl") (fld (Imm_op 1) "dl") in
  let nx_is c = nx ==:. Isa.code Isa.nx_codes c in
  (* one cycle back *)
  let valid = rg vdd in
  let past x = rg x in
  let pc1 = past (m.pc +:. 1) in
  let was_t = past t in
  let was_lr = past m.lr in
  let was nx_c = past (nx_is nx_c) in
  let was_timed = past is_timed in
  let ok = ref [] in
  (* each check is named ok_<n> (in order) for counterexample traces *)
  let check x = ok := (x -- Printf.sprintf "ok_%d" (List.length !ok)) :: !ok in
  let implies a b = ~:a |: b in
  let after a b = implies (valid &: past a) b in
  (* 1. priority *)
  let cut = m.stop_now |: m.on_now in
  let any_on = m.on_hit <>:. 0 in
  let ends = [ m.stop_now; m.on_now; m.event_now; m.advance ] in
  check
    (List.fold ends ~init:vdd ~f:(fun acc a ->
       acc &: implies a (List.fold ends ~init:vdd ~f:(fun acc b -> if phys_equal a b then acc else acc &: ~:b))));
  check (implies (m.live &: m.cuttable &: m.stop_req) m.stop_now);
  check (implies (m.live &: m.cuttable &: any_on &: ~:(m.stop_req)) m.on_now);
  check (implies (m.live &: i.bit.event &: ~:cut) m.event_now);
  check (implies m.advance (m.live &: ~:(i.bit.event)));
  check (implies (m.run &: cut) (m.rw_last &: ~:(nx_is Seq)));
  check (after m.stop_now m.x);
  let first_target =
    List.foldi (List.rev m.on_targets) ~init:(zero pcb) ~f:(fun j acc tg ->
      mux2 (bit m.on_hit (p.on_entries - 1 - j)) tg acc)
  in
  check (after m.on_now (m.pc ==: past first_target));
  check (after m.event_now (m.pc ==: past i.bit.vector));
  (* 2. drives: [drove] = a DRV executed earlier in the current run *)
  let is_drv = (u ==:. Isa.u_run) &: (fld (Run_op 0) "op" ==:. Isa.op_code (Drv { pin = 0; level = Low })) in
  let drove =
    reg_fb spec ~width:1 ~f:(fun d -> m.run &: ~:(m.stop_now |: m.on_now) &: (d |: (m.exec &: is_drv)))
  in
  check (implies (m.commit &: m.run) ~:drove);
  check
    (implies
       (valid &: m.run &: ~:(m.commit))
       ((m.drive_value ==: past m.drive_value) &: (m.drive_enable ==: past m.drive_enable)));
  (* 3. PC *)
  let stays = m.live &: ~:cut &: ~:(m.event_now) &: ~:(m.advance) in
  check (after stays (m.pc ==: past m.pc));
  let adv = valid &: past m.advance in
  let by_nx =
    (was Seq |: was Next) &: (m.pc ==: pc1)
    |: ((was Jmp |: was Call) &: (m.pc ==: was_t))
    |: (was Br &: ((m.pc ==: pc1) |: (m.pc ==: was_t)))
    |: (was Ret &: (m.pc ==: was_lr))
    |: ((was Done |: was Fail) &: m.x)
  in
  let by_timed =
    (was Seq |: was Next) &: ((m.pc ==: pc1) |: (m.pc ==: was_t))
    |: (was Jmp &: (m.pc ==: was_t))
    |: (was Ret &: (m.pc ==: was_lr))
  in
  (* what NX each format allows (Isa.check_nx); others are not constrained *)
  let legal =
    let any l = reduce ~f:( |: ) (List.map l ~f:nx_is) in
    mux
      u
      [ vdd
      ; ~:(nx_is Br)
      ; any [ Seq; Next; Jmp; Ret ]
      ; any [ Seq; Next; Jmp; Call; Ret ]
      ]
  in
  check (implies (adv &: past legal) (mux2 was_timed by_timed by_nx));
  let called = past (m.advance &: nx_is Call &: ~:is_timed) in
  check (implies (valid &: ~:called) (m.lr ==: was_lr));
  check (implies (valid &: called) (m.lr ==: pc1));
  (* 4. DL padding: n = cycles the current word has acted *)
  let leaves = cut |: m.event_now |: m.advance |: ~:(m.live) in
  let n =
    reg_fb spec ~width:3 ~f:(fun n ->
      mux2 leaves (zero 3) (mux2 (m.acting &: (n <>:. 7)) (n +:. 1) n))
  in
  check (n ==: m.k) (* the core's own count: a strengthening for induction *);
  check (implies m.exec (n ==:. 0));
  check (implies (m.advance &: rw) (n ==: dl));
  check (implies (m.acting &: rw &: (n ==: dl) &: ~:(m.x)) leaves);
  check (implies (m.acting &: rw) (n <=: dl));
  { O.ok = reduce ~f:( &: ) !ok }
;;
