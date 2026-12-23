(* The engine's control core, built to the specification in isa.ml's top
   comment (sections 1-8, 10) for one [Isa.params]; every field position
   comes from [Isa.layout] / [Isa.field]. The bit unit is outside, behind
   [Bit_port]; the channels are outside, behind the channel port below;
   the program store is the SRAM passed in.

   Readings of the spec (where it is open, or one way among several):
   - Stalls: S1 is [active] from the bit unit (an item still queued); a
     word S1 held acts once it falls (E+1). S2 is [released]. A cut's
     target skips S2 ([cut_first]) and commits PD as it acts.
   - A run's RUN/IMM op executes in its first acting cycle even if a cut
     takes that cycle (a run is cut only at its word's last cycle: the step
     finishes first); an INF word's op, an ITEM's push and a TIMED's
     ~elapsed do not happen in a cycle a cut or an event takes.
   - The end after a RUN/IMM word with DONE/FAIL: that word stays current
     ([endw]) as a pure end word would, stalled on S2 (a timed step:
     cuttable); X is the first cycle it is released.
   - POP with WAIT finding no word: the check cycle is a timed step; S is
     the first released cycle (MID, MS and the PD commit there), E the
     first from S where its channel's registered "has" is 1, and the POP
     executes at E+1 as a run word.
   - MID = k (1 .. on_sets) selects the set table's k-th entry (index
     k-1); the set in force is kept as its number (0: none armed).
   - Watched conditions read [watched], the source vector registered.
   - Slots and stables (structurally loop-free): a slot's inputs see the
     stables as computed with every slot reading 0 at their inputs; a
     stable's own input sees the real slots and lower stables. So a slot
     may not watch a stable that (through stables) watches a slot.
   - A tagged RF word reads 0 everywhere (ports, host); tagging counts as
     a write of 0 for CP. Host byte writes go to their byte only.
   - TS = 1: the timeout is the first cycle with ST >= reg and ST >=
     FLOOR (= max(reg, FLOOR, ST at entry)); TS = 0 counts TO cycles from
     the word's entry (ST at entry - 1 + TO). ST and EC saturate.
   - PUSH of a flag: the entry is zext (FL[A] ^ INV).
   - Pin rest levels: not in section 10's tables; one more entry REST
     after the entry table (2 bits a pin: value, enable; reset: released).
   - THR0 and SL0 (config values): a host write sets THR / SL itself; at
     reset both are 0. "The tables above" in the host map: line slot,
     channel, context, CRC, slot, stable, ~on, set, copy, entry (the bit
     unit's at their offsets).
   - A host stop written in cycle t is pending from t (cut in t if
     cuttable). A CALL code on any format writes LR (TIMED: illegal).
   - A pure end word acting is a run cycle and X (the pins rest there).

   Channel port (CH from the POP / PUSH word's ch field):
     chan_ch chan_j     the channel and entry J the word addresses
     chan_e0 chan_e1    entries J and J+1 of CH's oldest whole word (0 past
                        the word), in the same cycle
     chan_remove        POP LAST: remove that word
     chan_push(_data, _last)  PUSH entry J (LAST: the word enters CH)
     chan_has           per channel: from_host >= 1 whole word, to_host
                        room for >= 1, as shown in t
     chan_words         per channel: whole words held (from_host) or room
                        in whole words (to_host), for Has_thr *)
open! Base
open Hardcaml
open Signal

module type Config = sig
  val p : Isa.params
  val base : int
end

(* The engine's host register map (section 10), byte offsets from the
   engine's base: regions in order, each entry a whole number of bytes. *)
module Map = struct
  type region =
    { name : string
    ; at : int
    ; entries : int
    ; bits : int (* per entry *)
    ; stride : int (* bytes per entry *)
    }

  let regions (p : Isa.params) =
    let pin_bits = Isa.clog2 p.pins
    and copy_bits = Isa.clog2 p.copies
    and fb = Isa.flag_bits p
    and sb = Isa.src_bits p in
    let line =
      2 + (3 * (1 + pin_bits)) + 2 + 2 + 1 + 2 + (2 * p.timer_bits) + (2 * (2 + copy_bits)) + 2 + 16 + 8 + 1 + 2
      + (2 * 2 * (2 + 20))
    in
    let context =
      Isa.clog2 p.lines + 1 + Isa.clog2 p.crc_configs + 3 + 6 + (1 + 2 + 2 + 1 + fb) + 3 + 6 + 1 + fb + (2 * p.pc_bits)
    in
    let l =
      [ "ctrl", 1, 8
      ; "status", 1, 16
      ; "chan", p.channels, 8
      ; "rf", p.rf_words, 16
      ; "fl", 1, p.flags
      ; "prog", 1 lsl p.pc_bits, Isa.word_bits
      ; "line", p.lines, line
      ; "channel", p.channels, 32
      ; "context", p.contexts, context
      ; "crc", p.crc_configs, 5 + (4 * p.crc_bits)
      ; "slot", p.slots, (4 * sb) + 16
      ; "stable", p.stables, sb + p.stable_bits
      ; "on", p.on_entries, Isa.cond_bits p + p.pc_bits
      ; "set", p.on_sets, 2 * p.on_entries
      ; "copy", p.copies, 1 + p.reg_bits
      ; "entry", p.transactions, p.pc_bits
      ; "rest", 1, 2 * p.pins
      ]
    in
    List.folding_map l ~init:0 ~f:(fun at (name, entries, bits) ->
      let stride = (bits + 7) / 8 in
      at + (entries * stride), { name; at; entries; bits; stride })
  ;;

  let find p name = List.find_exn (regions p) ~f:(fun r -> String.equal r.name name)
  let size p = List.fold (regions p) ~init:0 ~f:(fun _ r -> r.at + (r.entries * r.stride))

  (* Byte offset of entry [e] of region [name], plus byte [b]. *)
  let addr p name ?(e = 0) b =
    let r = find p name in
    r.at + (e * r.stride) + b
  ;;

  (* Bit offsets inside a channel entry: DIR FB WB EPW THR0 OVF UNF. *)
  let thr0_lo = 1 + 1 + 8 + 4
end

module Make (C : Config) = struct
  let p = C.p

  let () =
    Isa.check_params p;
    let limit what n max = if n > max then raise_s [%message "Core: limit" what (n : int) (max : int)] in
    limit "reg_bits" p.reg_bits 6;
    limit "transactions" p.transactions 8;
    limit "pc_bits" p.pc_bits 16;
    limit "timer_bits" p.timer_bits 32;
    limit "stable_bits" p.stable_bits 32;
    limit "elapsed_bits" p.elapsed_bits 32;
    if C.base + Map.size p > 1 lsl 16 then raise_s [%message "Core: host map past 16 bits"]
  ;;

  module Port = Bit_port.Make (struct
      let p = p
    end)

  let rb = p.reg_bits
  let pcb = p.pc_bits
  let sb = Isa.src_bits p
  let cb = Isa.cond_bits p
  let fb = Isa.flag_bits p
  let chb = Isa.clog2 p.channels
  let nsrc = Isa.source_count p
  let ridx r = Isa.reg_index p r
  let zero_idx = ridx Zero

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
      ; bit : 'a Port.Of_bit.t [@rtlprefix "bit_"]
      }
    [@@deriving hardcaml]
  end

  module O = struct
    type 'a t =
      { bus : 'a Reg_bus.Slave.t [@rtlprefix "bus_"]
      ; pin_value : 'a [@bits p.pins]
      ; pin_enable : 'a [@bits p.pins]
      ; chan_ch : 'a [@bits chb]
      ; chan_j : 'a [@bits 4]
      ; chan_remove : 'a
      ; chan_push : 'a
      ; chan_push_data : 'a [@bits 16]
      ; chan_push_last : 'a
      ; busy : 'a
      ; bit : 'a Port.To_bit.t [@rtlprefix "bit_"]
      }
    [@@deriving hardcaml]
  end

  (* Internal signals, for the properties and the tests. *)
  type monitor =
    { pc : Signal.t (* the current word's address *)
    ; word : Signal.t
    ; running : Signal.t
    ; x : Signal.t (* the end cycle *)
    ; live : Signal.t (* running, not X after a stop *)
    ; first : Signal.t (* the current word has not acted *)
    ; act : Signal.t (* the word acts in this cycle (its first acting cycle) *)
    ; acting : Signal.t (* the word acts now or acted before *)
    ; endw : Signal.t (* a DONE/FAIL word's end waits *)
    ; run : Signal.t (* a run cycle *)
    ; timed : Signal.t (* a timed-step cycle *)
    ; cuttable : Signal.t
    ; stop_req : Signal.t
    ; on_hit : Signal.t (* fired or pending ~on entries *)
    ; stop_now : Signal.t (* #1 *)
    ; on_now : Signal.t (* #2 *)
    ; cut : Signal.t
    ; on_targets : Signal.t list
    ; event_now : Signal.t (* #3, the bit unit's *)
    ; advance : Signal.t (* the word ends by NX, timeout or push *)
    ; next_pc : Signal.t
    ; lr : Signal.t
    ; exec : Signal.t (* a RUN/IMM op executes *)
    ; rw_last : Signal.t (* a RUN/IMM word's last cycle *)
    ; k : Signal.t (* cycles the current word has acted, saturating at 7 *)
    ; commit : Signal.t (* pending drives commit *)
    ; pd_pending : Signal.t
    ; drive_value : Signal.t (* the core's drives, before the bit unit's *)
    ; drive_enable : Signal.t
    ; ec : Signal.t
    ; issued : Signal.t (* the word became current in this cycle *)
    ; cut_first : Signal.t (* the word is a cut's target, not yet acted *)
    ; pop_s : Signal.t (* a waiting POP's S *)
    ; mid_now : Signal.t (* the word's MID / MS take effect *)
    ; armed : Signal.t (* AS in force in this cycle *)
    ; armed_before : Signal.t (* AS before this cycle *)
    ; bf_before : Signal.t
    ; bf_now : Signal.t (* BF after MS's clear, in this cycle *)
    }

  (* Bit [idx] of [vec]; 0 past its end. *)
  let pick vec idx =
    let n = 1 lsl width idx in
    let l = bits_lsb vec in
    if List.length l >= n then mux idx (List.take l n) else mux idx (l @ [ gnd ])
  ;;

  let create_with_monitor ram (i : _ I.t) =
    let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
    (* configuration and the RF: no reset needed by the spec beyond what is
       listed in section 7 *)
    let cspec = Reg_spec.create ~clock:i.clock () in
    let rg ?enable d = reg spec ?enable d in
    let bu = i.bit in
    let bus = i.bus in
    (* ---------------------------------------------------------------- *)
    (* Host bus                                                          *)
    (* ---------------------------------------------------------------- *)
    let running = wire 1 in
    let idle = ~:running in
    let at off = bus.addr ==:. C.base + off in
    let hwa off = bus.write &: at off in
    let hw off = hwa off &: idle in
    (* A field [lo, lo + width) of entry [e] of region [r], written by the
       host while idle: (written, the next value). *)
    let host_field ?(any_time = false) r ?(e = 0) ~lo ~width cur =
      let bits =
        List.init width ~f:(fun j ->
          let b = (lo + j) / 8 in
          let w = (if any_time then hwa else hw) (Map.addr p r ~e b) in
          w, mux2 w (bit bus.wdata ((lo + j) % 8)) (bit cur j))
      in
      reduce ~f:( |: ) (List.map bits ~f:fst), concat_lsb (List.map bits ~f:snd)
    in
    let cfg ?(spec = cspec) r ?e ~lo width =
      let v = wire width in
      let w, nv = host_field r ?e ~lo ~width v in
      v <== reg spec ~enable:w nv;
      v
    in
    (* ---------------------------------------------------------------- *)
    (* The current word and its fields                                   *)
    (* ---------------------------------------------------------------- *)
    let word = wire Isa.word_bits in
    let fsel (f : Isa.field) = select word (f.lo + f.width - 1) f.lo in
    let head name = fsel (Isa.field p (Run_op 0) name) in
    let u = head "u" in
    let nx = head "nx" in
    let t_field = head "t" in
    let mid = head "mid" in
    let ms = head "ms" in
    let is_run = u ==:. Isa.u_run in
    let is_imm = u ==:. Isa.u_imm in
    let is_timed = u ==:. Isa.u_timed in
    let is_item = u ==:. Isa.u_item in
    let op = fsel (Isa.field p (Run_op 0) "op") in
    let () =
      let a = Isa.field p (Run_op 0) "op"
      and b = Isa.field p (Imm_op 1) "op" in
      if a.lo <> b.lo || a.width <> b.width then raise_s [%message "Core: RUN and IMM op fields differ"]
    in
    let is_shape : Isa.shape -> Signal.t = function
      | Run_op o -> is_run &: (op ==:. o)
      | Imm_op o -> is_imm &: (op ==:. o)
      | Timed_word -> is_timed
      | Item_kind _ -> is_item
    in
    let has_field s name = List.exists (Isa.layout p s) ~f:(fun (f : Isa.field) -> String.equal f.name name) in
    (* Field [name] of whichever of [shapes] the word is (garbage for
       others: every use is qualified by the shape). One place: a plain
       select; several: a mux on the format / op. *)
    let field ?(shapes = Isa.all_shapes) name =
      let cases =
        List.filter_map shapes ~f:(fun s ->
          if has_field s name then Some (s, Isa.field p s name) else None)
      in
      if List.is_empty cases then raise_s [%message "Core: no field" name];
      let width = List.fold cases ~init:0 ~f:(fun w (_, (f : Isa.field)) -> Int.max w f.width) in
      let places =
        List.dedup_and_sort
          (List.map cases ~f:(fun (_, (f : Isa.field)) -> f.lo, f.width))
          ~compare:[%compare: int * int]
      in
      let value (lo, w) = uresize (select word (lo + w - 1) lo) width in
      match places with
      | [ pl ] -> value pl
      | pl :: rest ->
        List.fold rest ~init:(value pl) ~f:(fun acc pl ->
          let here =
            List.filter_map cases ~f:(fun (s, (f : Isa.field)) ->
              Option.some_if (f.lo = fst pl && f.width = snd pl) (is_shape s))
          in
          mux2 (reduce ~f:( |: ) here) (value pl) acc)
      | [] -> assert false
    in
    let runs ops = List.map ops ~f:(fun o -> Isa.Run_op o) in
    let imms ops = List.map ops ~f:(fun o -> Isa.Imm_op o) in
    let code o = Isa.op_code o in
    let op_nop = 0
    and op_add = 1
    and op_logic = 2
    and op_cmp = 3
    and op_fsh = 4
    and op_fshp = 5
    and op_mux = 6
    and op_bset = 7
    and op_btst = 8
    and op_sel = 9
    and op_fop = 10
    and op_pop = 11
    and op_push = 12
    and op_drv = 13 in
    let () =
      assert (code (Drv { pin = 0; level = Low }) = op_drv);
      assert (code Nop = op_nop)
    in
    let is_op o = (is_run |: is_imm) &: (op ==:. o) in
    let common name =
      let formats = [ is_run, Isa.Run_op 0; is_imm, Imm_op 1; is_item, Item_kind 0 ] in
      let l =
        List.filter_map formats ~f:(fun (m, s) ->
          if List.exists (Isa.common_spec p s) ~f:(fun (n, _, _) -> String.equal n name)
          then Some (m, fsel (Isa.field p s name))
          else None)
      in
      match l with
      | [ (_, v) ] -> v
      | (_, v) :: rest -> List.fold rest ~init:v ~f:(fun acc (m, v) -> mux2 m v acc)
      | [] -> assert false
    in
    let rw = is_run |: is_imm in
    let inf = rw &: common "inf" in
    let dl = common "dl" in
    let nx_is c = nx ==:. Isa.code Isa.nx_codes c in
    let nx_end = nx_is Done |: nx_is Fail in
    let pure_end = is_run &: (op ==:. op_nop) &: (dl ==:. 0) &: ~:inf &: nx_end in
    let st_f = fsel (Isa.field p (Item_kind 0) "st") in
    let is_start = is_item &: (st_f <>:. 0) in
    let cont = is_timed &: fsel (Isa.field p Timed_word "cont") in
    let is_pop = is_shape (Run_op op_pop) in
    let pop_wait = is_pop &: fsel (Isa.field p (Run_op op_pop) "wait") in
    (* ---------------------------------------------------------------- *)
    (* Condition unit                                                    *)
    (* ---------------------------------------------------------------- *)
    let flags = wire p.flags in
    let flw_core = wire 1 and flw_idx = wire fb in
    let flw_host = wire ((p.flags + 7) / 8) in
    let thr = List.init p.channels ~f:(fun _ -> wire 16) in
    let prev_level = rg i.pin_level in
    let rises = i.pin_level &: ~:prev_level in
    let falls = ~:(i.pin_level) &: prev_level in
    let has_thr = concat_lsb (List.map2_exn thr i.chan_words ~f:(fun t n -> n >=: t)) in
    let base_of s = Isa.source_index p s in
    (* The sources in Isa.groups order. *)
    let sources ~slots ~stables =
      let parts =
        [ base_of (Flag 0), flags
        ; base_of (Level 0), i.pin_level
        ; base_of (Rises 0), rises
        ; base_of (Falls 0), falls
        ; base_of (Slot 0), slots
        ; base_of (Stable 0), stables
        ; base_of (Has 0), i.chan_has
        ; base_of (Has_thr 0), has_thr
        ; base_of False, gnd
        ; base_of True, vdd
        ]
      in
      ignore
        (List.fold parts ~init:0 ~f:(fun at (b, v) ->
           if b <> at then raise_s [%message "Core: source order" (b : int) (at : int)];
           at + width v)
         : int);
      concat_lsb (List.map parts ~f:snd)
    in
    let cond_of vec c = pick vec (sel_bottom c sb) ^: msb c in
    let slot_cfg =
      List.init p.slots ~f:(fun s ->
        let ins = List.init 4 ~f:(fun j -> cfg "slot" ~e:s ~lo:(j * sb) sb) in
        ins, cfg "slot" ~e:s ~lo:(4 * sb) 16)
    in
    let stable_in = List.init p.stables ~f:(fun s -> cfg "stable" ~e:s ~lo:0 sb) in
    let slots_of vec =
      concat_lsb (List.map slot_cfg ~f:(fun (ins, lut) -> pick lut (concat_lsb (List.map ins ~f:(pick vec)))))
    in
    (* stables: cnt(t) = 0 if the input is 0; 1 if restarted (a watched
       flag written at t-1's end); else cnt(t-1) + 1, saturating *)
    let sbits = p.stable_bits in
    let sl = List.init p.stables ~f:(fun _ -> wire sbits) in
    let cnt = List.init p.stables ~f:(fun _ -> wire sbits) in
    let touched = List.init p.stables ~f:(fun _ -> wire 1) in
    (* the stable's value as a function of its input in t *)
    let stable_parts =
      List.map3_exn sl cnt touched ~f:(fun sl cnt touched ->
        let inc = mux2 (cnt ==: ones sbits) cnt (cnt +:. 1) in
        let next_held = mux2 touched (one sbits) inc in
        let v_held = next_held >=: sl in
        let v_zero = sl ==:. 0 in
        next_held, v_held, v_zero)
    in
    (* stables in index order. Level A: inputs picked with every slot
       reading 0 (what the slots see); final: an input naming a slot or a
       lower stable takes the final one (a 4:1 and a 5:1 pick). *)
    let no_slots = zero p.slots in
    let slot0 = base_of (Slot 0) and stable0 = base_of (Stable 0) in
    let so_far acc j = concat_lsb (List.rev acc @ List.init (p.stables - j) ~f:(fun _ -> gnd)) in
    let ins_a, stables_a =
      List.foldi stable_in ~init:([], []) ~f:(fun j (xs, acc) inp ->
        let x = pick (sources ~slots:no_slots ~stables:(so_far acc j)) inp in
        let _, v_held, v_zero = List.nth_exn stable_parts j in
        x :: xs, mux2 x v_held v_zero :: acc)
      |> fun (xs, acc) -> List.rev xs, List.rev acc
    in
    let slots = slots_of (sources ~slots:no_slots ~stables:(concat_lsb stables_a)) in
    let in_range inp lo n = (inp >=:. lo) &: (inp <:. lo + n) in
    let stable_inputs, stables =
      List.foldi (List.zip_exn stable_in ins_a) ~init:([], []) ~f:(fun j (xs, acc) (inp, xa) ->
        let rel lo = sel_bottom (inp -:. lo) (Isa.clog2 (Int.max p.slots p.stables)) in
        let x =
          mux2 (in_range inp slot0 p.slots) (pick slots (rel slot0))
            (if j = 0 then xa else mux2 (in_range inp stable0 j) (pick (so_far acc j) (rel stable0)) xa)
        in
        let _, v_held, v_zero = List.nth_exn stable_parts j in
        x :: xs, mux2 x v_held v_zero :: acc)
      |> fun (xs, acc) -> List.rev xs, List.rev acc
    in
    let vec = sources ~slots ~stables:(concat_lsb stables) in
    let watched = rg vec in
    (* restart: a write at t-1's end to a flag the input watches; by index
       compares against FL's three write ports (core, bit unit, host byte) *)
    let flag_src f = Isa.source_index p (Flag f) in
    let () = assert (flag_src 0 = 0) in
    let fpick idx =
      let same w = idx ==: uresize w sb in
      (idx <:. p.flags)
      &: ((flw_core &: same flw_idx) |: (bu.fl_we &: same bu.fl_waddr) |: pick flw_host (drop_bottom idx 3))
    in
    let slot_touched = List.map slot_cfg ~f:(fun (ins, _) -> reduce ~f:( |: ) (List.map ins ~f:fpick)) in
    List.iteri touched ~f:(fun j t ->
      let inp = List.nth_exn stable_in j in
      let slot0 = base_of (Slot 0) in
      let via_slot =
        List.foldi slot_touched ~init:gnd ~f:(fun s acc st -> acc |: (inp ==:. slot0 + s) &: st)
      in
      t <== rg (fpick inp |: via_slot));
    List.iteri cnt ~f:(fun j c ->
      let next_held, _, _ = List.nth_exn stable_parts j in
      c <== rg (mux2 (List.nth_exn stable_inputs j) next_held (zero sbits)));
    (* ---------------------------------------------------------------- *)
    (* Sequencer state                                                   *)
    (* ---------------------------------------------------------------- *)
    let xs = wire 1 (* a stop cut last cycle: this cycle is X *) in
    let pc = wire pcb in
    let lr = wire pcb in
    let k = wire 3 in
    let endw = wire 1 in
    let hs_wait = wire 1 in
    let cut_first = wire 1 in
    let popst = wire 2 (* 0 -, 1 timed before S, 2 after S, 3 E passed *) in
    let issued = wire 1 in
    let live = running &: ~:xs in
    let first = (k ==:. 0) &: ~:endw in
    (* ---------------------------------------------------------------- *)
    (* Stalls                                                            *)
    (* ---------------------------------------------------------------- *)
    let fresh = is_start &: ~:(bu.continues) in
    let s1_kind = (rw &: ~:inf) |: (is_timed &: ~:cont) |: fresh in
    let s2ok = bu.released |: cut_first in
    let ch = field ~shapes:(runs [ op_pop; op_push ] @ imms [ op_push ]) "ch" in
    let has_d = pick i.chan_has ch in
    let has_r = pick (sel_bottom (drop_bottom watched (base_of (Has 0))) p.channels) ch in
    let stall1 = s1_kind &: bu.active &: (popst ==:. 0) in
    let stall2 = ((is_timed &: ~:cont) |: fresh |: pure_end) &: ~:s2ok in
    let stall3 = is_item &: ~:(bu.room) in
    let pre = live &: first &: ~:stall1 &: ~:hs_wait in
    (* a waiting POP's check cycle (it finds no word: a timed step) *)
    let pop0 = pre &: pop_wait &: (popst ==:. 0) in
    let pop_waiting = live &: ((popst ==:. 1) |: (popst ==:. 2)) in
    let pop_s = ((pop0 &: ~:has_d) |: (live &: (popst ==:. 1))) &: s2ok in
    let pop_e = (pop_s |: (live &: (popst ==:. 2))) &: has_r in
    let act = pre &: ~:stall2 &: ~:stall3 &: ~:(pop0 &: ~:has_d) &: ~:pop_waiting in
    let acting = act |: (live &: ~:first &: ~:endw) in
    let run_c = acting &: rw &: ~:inf in
    let timed_c = live &: ~:run_c in
    let rw_last = acting &: rw &: (k ==: dl) &: ~:pure_end in
    let end_word = (act &: pure_end) |: (live &: endw &: bu.released) in
    let last = rw_last |: (act &: pure_end) in
    (* ---------------------------------------------------------------- *)
    (* ~on and the host stop                                             *)
    (* ---------------------------------------------------------------- *)
    let on_cfg =
      List.init p.on_entries ~f:(fun e -> cfg "on" ~e ~lo:0 cb, cfg "on" ~e ~lo:cb pcb)
    in
    let mb = Isa.mid_bits p in
    let sets =
      List.init p.on_sets ~f:(fun e -> cfg "set" ~e ~lo:0 p.on_entries, cfg "set" ~e ~lo:p.on_entries p.on_entries)
    in
    let set_tab f n = mux n (zero p.on_entries :: List.map sets ~f) in
    let cur_set = wire mb in
    let bf = wire p.on_entries in
    let mid_now =
      live &: ((mid <>:. 0) |: ms)
      &: mux2 is_start issued ((act &: ~:(popst ==:. 3)) |: pop_s)
    in
    let set_k = mux2 (mid <>:. 0) mid cur_set in
    let armed_before = set_tab fst cur_set in
    let armed = mux2 (mid_now &: (mid <>:. 0)) (set_tab fst mid) armed_before in
    let bf_now = mux2 (mid_now &: ms) (bf &: ~:(set_tab snd set_k)) bf in
    let on_cond = concat_lsb (List.map on_cfg ~f:(fun (c, _) -> cond_of watched c)) in
    let fire = armed &: on_cond &: ~:bf_now in
    let on_pend = wire p.on_entries in
    let on_hit = on_pend |: fire in
    let on_target =
      List.foldi (List.rev on_cfg) ~init:(zero pcb) ~f:(fun j acc (_, t) ->
        mux2 (bit on_hit (p.on_entries - 1 - j)) t acc)
    in
    let ctrl = Map.addr p "ctrl" 0 in
    let stop_pend = wire 1 in
    let stop_in = hwa ctrl &: bit bus.wdata 6 &: running in
    let stop_req = stop_pend |: stop_in in
    let cuttable = timed_c |: (last &: ~:(nx_is Seq)) in
    let stop_now = live &: cuttable &: stop_req in
    let on_now = live &: cuttable &: (on_hit <>:. 0) &: ~:stop_now in
    let cut = stop_now |: on_now in
    let event_now = live &: bu.event &: ~:cut in
    let quiet = ~:cut &: ~:event_now in
    (* ---------------------------------------------------------------- *)
    (* Register file and read ports                                      *)
    (* ---------------------------------------------------------------- *)
    let rf = List.init p.rf_words ~f:(fun _ -> wire 16) in
    let tags = List.init p.rf_words ~f:(fun _ -> wire 1) in
    let pr = wire 16 in
    let rd_words = List.init (1 lsl rb) ~f:(fun r -> if r < p.rf_words then List.nth_exn rf r else if r = ridx Pr then pr else zero 16) in
    let rd_tags = List.init (1 lsl rb) ~f:(fun r -> if r < p.rf_words then List.nth_exn tags r else gnd) in
    let read idx = mux idx rd_words &: ~:(repeat (mux idx rd_tags) 16) in
    (* field values *)
    let fa = field ~shapes:(List.filter Isa.all_shapes ~f:(fun s -> match s with Run_op _ | Imm_op _ -> has_field s "a" | _ -> false)) "a" in
    let fb_ = field ~shapes:(runs [ op_add; op_logic; op_cmp; op_fshp; op_mux; op_sel ]) "b" in
    let imm = field ~shapes:(imms Isa.imm_ops) "imm" in
    let is_fsh = is_shape (Run_op op_fsh) in
    let is_fshp = is_shape (Run_op op_fshp) in
    let fshp_f name = fsel (Isa.field p (Run_op op_fshp) name) in
    let byb = fshp_f "byb" in
    let left = fshp_f "left" in
    (* TIMED length operands *)
    let tfield name = fsel (Isa.field p Timed_word name) in
    let to_f = tfield "to" in
    let ts = tfield "ts" in
    let t_r = sel_bottom to_f rb in
    let t_two = bit to_f rb in
    let t_floor = drop_bottom to_f (rb + 1) in
    (* FSHP by PR: words A+q, A+q+1 (right) or A-q-1, A-q (left), 0 past B *)
    let q = drop_bottom pr 4 in
    let r4 = sel_bottom pr 4 in
    let xw = rb + 14 in
    let ax = uresize fa xw and bx = uresize fb_ xw and qx = uresize q xw in
    let ia = mux2 left (ax -: qx -:. 1) (ax +: qx) in
    let ib = mux2 left (ax -: qx) (ax +: qx +:. 1) in
    let in_range ix = mux2 left (ix >=+ bx) (ix <=+ bx) in
    let pr_mode = is_fshp &: ~:byb in
    let timed_act = acting &: is_timed in
    let exec_raw = act &: rw &: ~:pure_end in
    let exec = exec_raw &: ~:(inf &: ~:quiet) in
    let ports = exec_raw |: timed_act in
    let core_a = mux2 is_timed t_r (mux2 pr_mode (sel_bottom ia rb) (sel_bottom fa rb)) in
    let core_b =
      mux2 is_timed (t_r +:. 1) (mux2 pr_mode (sel_bottom ib rb) (mux2 is_fsh (sel_bottom fa rb +:. 1) fb_))
    in
    let addr_a = mux2 ports core_a bu.rf_a_addr in
    let addr_b = mux2 ports core_b bu.rf_b_addr in
    let port_a = read addr_a in
    let port_b = read addr_b in
    (* ---------------------------------------------------------------- *)
    (* ALU                                                               *)
    (* ---------------------------------------------------------------- *)
    let inv_of shapes = field ~shapes "inv" in
    let w_f = field ~shapes:(List.filter Isa.all_shapes ~f:(fun s -> match s with Run_op _ | Imm_op _ -> has_field s "w" | _ -> false)) "w" in
    let mask_w w = mux2 (w ==:. 0) (ones 16) (log_shift srl (ones 16) (of_int ~width:5 16 -: uresize w 5)) in
    let mask = mask_w w_f in
    let b_val = mux2 is_imm imm port_b in
    (* ADD and CMP share the adder: CMP computes A + ~B' + 1 *)
    let is_cmp = is_op op_cmp in
    let add_shapes = runs [ op_add ] @ imms [ op_add ] in
    let inv_a = is_op op_add &: field ~shapes:add_shapes "inv_a" in
    let inv_b_add = is_shape (Run_op op_add) &: fsel (Isa.field p (Run_op op_add) "inv_b") in
    let inv_b_cmp = is_shape (Run_op op_cmp) &: fsel (Isa.field p (Run_op op_cmp) "inv_b") in
    let cy = wire 1 in
    let cs = wire 1 in
    let acc = wire 16 in
    let cin =
      mux2 is_cmp vdd (mux (field ~shapes:add_shapes "cin") [ gnd; vdd; cy; gnd ])
    in
    let b_prime = mux2 inv_b_cmp ~:b_val b_val in
    let add_x = mux2 inv_a ~:port_a port_a in
    let add_y = mux2 is_cmp ~:b_prime (mux2 inv_b_add ~:b_val b_val) in
    let sum = ue add_x +: ue add_y +: uresize cin 17 in
    let add_d = sel_bottom sum 16 &: mask in
    (* CMP: A >= B' is the carry; A = B' a zero sum *)
    let ge = msb sum in
    let eq = sel_bottom sum 16 ==:. 0 in
    let cmp_shapes = runs [ op_cmp ] @ imms [ op_cmp ] in
    let ckind = field ~shapes:cmp_shapes "kind" in
    let chain = field ~shapes:cmp_shapes "chain" in
    let neg = field ~shapes:cmp_shapes "neg" in
    let cs_new =
      mux ckind [ mux2 chain cs vdd &: eq; ~:ge |: (eq &: chain &: cs); (ge &: ~:eq) |: (eq &: chain &: cs); gnd ]
    in
    let cmp_f = cs_new ^: neg in
    (* LOGIC: result bit = LUT bit 2a+b *)
    let lut4 = field ~shapes:(runs [ op_logic ] @ imms [ op_logic ]) "lut" in
    let lutb n = repeat (bit lut4 n) 16 in
    let logic_d =
      (lutb 0 &: ~:port_a &: ~:b_val) |: (lutb 1 &: ~:port_a &: b_val) |: (lutb 2 &: port_a &: ~:b_val)
      |: (lutb 3 &: port_a &: b_val)
      &: mask
    in
    (* the funnel shifter: (hi:lo) >> n, n in 0 .. 16, low 16 bits; FSH,
       FSHP (both kinds, both ways) and POP *)
    let inv_sh = inv_of (runs [ op_fsh; op_fshp ]) in
    let inv16 = repeat inv_sh 16 in
    let a_inv = port_a ^: inv16 in
    let va = in_range ia and vb = in_range ib in
    let sh_k = field ~shapes:(runs [ op_fsh; op_pop ]) "k" in
    let s_b = port_b in
    let s_big = drop_bottom s_b 4 <>:. 0 in
    let sixteen_minus x = of_int ~width:5 16 -: uresize x 5 in
    let hi, lo, n =
      let byb_case =
        ( mux2 left a_inv (zero 16)
        , mux2 left (zero 16) a_inv
        , mux2 left (sixteen_minus (sel_bottom s_b 4)) (uresize (sel_bottom s_b 4) 5) )
      in
      let pr_case =
        ( mux2 vb (port_b ^: inv16) (zero 16)
        , mux2 va a_inv (zero 16)
        , mux2 left (sixteen_minus r4) (uresize r4 5) )
      in
      let fsh_case = port_b, port_a, uresize sh_k 5 in
      let pop_case = i.chan_e1, i.chan_e0, uresize sh_k 5 in
      let sel4 f = mux2 is_pop (f pop_case) (mux2 is_fsh (f fsh_case) (mux2 byb (f byb_case) (f pr_case))) in
      let f1 (a, _, _) = a and f2 (_, b, _) = b and f3 (_, _, c) = c in
      sel4 f1, sel4 f2, sel4 f3
    in
    let funnel = sel_bottom (log_shift srl (hi @: lo) n) 16 in
    let fsh_lo = fsel (Isa.field p (Run_op op_fsh) "lo") in
    let fsh_mask = mask &: log_shift sll (ones 16) fsh_lo in
    let fsh_acc = mux2 (fsel (Isa.field p (Run_op op_fsh) "accum")) acc (zero 16) in
    let sh_d =
      mux2
        is_fsh
        (fsh_acc |: ((funnel ^: inv16) &: fsh_mask))
        (mux2 (is_fshp &: byb &: s_big) (zero 16) funnel &: mask)
    in
    (* MUX, BSET, FOP: conditions (direct) *)
    let sel_f = field ~shapes:(runs [ op_mux ] @ imms [ op_mux ]) "sel" in
    let bset_v = fsel (Isa.field p (Run_op op_bset) "v") in
    let fop_f name = fsel (Isa.field p (Run_op op_fop) name) in
    let is_bset = is_shape (Run_op op_bset) in
    let is_fop = is_shape (Run_op op_fop) in
    let p1_idx = mux2 is_fop (fop_f "x") (mux2 is_bset (sel_bottom bset_v sb) (sel_bottom sel_f sb)) in
    let p1 = pick vec p1_idx in
    let p2 = pick vec (fop_f "y") in
    let mux_sel =
      mux2 (msb sel_f) (pr >=: uresize (sel_bottom sel_f cb) 16) (p1 ^: bit sel_f (cb - 1))
    in
    let mux_inv_a = field ~shapes:(runs [ op_mux ] @ imms [ op_mux ]) "inv_a" in
    let mux_inv_b = fsel (Isa.field p (Run_op op_mux) "inv_b") in
    let ma = mux2 mux_inv_a ~:port_a port_a in
    let mb_ = mux2 mux_inv_b ~:port_b port_b in
    let mux_d = mux2 is_imm (mux2 mux_sel imm ma) (mux2 mux_sel ma mb_) in
    let bk = field ~shapes:(runs [ op_bset; op_btst ]) "k" in
    let onehot = binary_to_onehot bk in
    let bset_d = port_a &: ~:onehot |: (onehot &: repeat (p1 ^: msb bset_v) 16) in
    let btst_f = pick port_a bk ^: fsel (Isa.field p (Run_op op_btst) "inv") in
    let c_run = fsel (Isa.field p (Run_op 0) "c") in
    let cond_c = cond_of vec c_run in
    let fop_v = pick (fop_f "lut") (cond_c @: p1 @: p2) in
    (* POP *)
    let pop_f name = fsel (Isa.field p (Run_op op_pop) name) in
    let pop_fl = pop_f "fl" in
    let pop_bit = pick (i.chan_e1 @: i.chan_e0) (uresize sh_k 5) in
    (* D *)
    let dval =
      mux
        op
        [ zero 16; add_d; logic_d; zero 16; sh_d; sh_d; mux_d; bset_d; zero 16; b_val; zero 16; sh_d ]
    in
    let d_shapes = List.filter Isa.all_shapes ~f:(fun s -> match s with Run_op _ | Imm_op _ -> has_field s "d" | _ -> false) in
    let d_idx = sel_bottom (field ~shapes:d_shapes "d") rb in
    let writes_d =
      reduce ~f:( |: ) (List.map [ op_add; op_logic; op_fsh; op_fshp; op_mux; op_bset; op_sel ] ~f:is_op)
      |: (is_pop &: ~:pop_fl)
    in
    let alu_we = exec &: writes_d in
    (* flags *)
    let f_shapes = List.filter Isa.all_shapes ~f:(fun s -> match s with Run_op _ | Imm_op _ -> has_field s "f" | _ -> false) in
    let f_idx = mux2 is_pop (sel_bottom (pop_f "d") fb) (field ~shapes:f_shapes "f") in
    let f_val = mux2 is_cmp cmp_f (mux2 is_fop fop_v (mux2 is_pop pop_bit btst_f)) in
    let fl_core_we =
      exec &: (is_cmp |: is_op op_btst |: is_fop |: (is_pop &: pop_fl)) &: (f_idx <>:. Isa.flag_none p)
    in
    (* ---------------------------------------------------------------- *)
    (* Timed steps: ST, the length, ~elapsed                             *)
    (* ---------------------------------------------------------------- *)
    let tb = p.timer_bits in
    let st_reg = wire tb in
    let tob = Isa.to_bits p in
    let rem_reg = wire tob in
    let t_first = act &: is_timed in
    let st_now = mux2 (t_first &: ~:cont) (one tb) (mux2 (st_reg ==: ones tb) st_reg (st_reg +:. 1)) in
    st_reg <== rg st_now;
    let rem_now = mux2 t_first (to_f -:. 1) (rem_reg -:. 1) in
    rem_reg <== rg rem_now;
    let clip v = if width v > tb then mux2 (drop_bottom v tb <>:. 0) (ones tb) (sel_bottom v tb) else uresize v tb in
    let m32 = mux2 t_two (port_b @: port_a) (uresize port_a 32) in
    let tmo0 = ~:ts &: (to_f <>:. 0) &: (rem_now ==:. 0) in
    let tmo1 = ts &: (st_now >=: clip m32) &: (st_now >=: clip t_floor) in
    let c_timed = fsel (Isa.field p Timed_word "c") in
    let chit = timed_act &: cond_of watched c_timed in
    let tmo = timed_act &: (tmo0 |: tmo1) in
    let t_end = chit |: tmo in
    (* ---------------------------------------------------------------- *)
    (* Next PC                                                           *)
    (* ---------------------------------------------------------------- *)
    let push = act &: is_item &: quiet in
    let rw_done = rw_last &: quiet in
    let advance = (rw_done &: ~:nx_end) |: push |: (t_end &: quiet) in
    let x = xs |: (end_word &: quiet) in
    let pc1 = pc +:. 1 in
    let tgt = uresize t_field pcb in
    let target =
      mux
        nx
        [ mux2 (is_timed &: ~:chit) tgt pc1 (* SEQ: TIMED timeout to T *)
        ; pc1
        ; tgt
        ; mux2 is_timed (mux2 chit tgt pc1) (mux2 is_item tgt (mux2 cond_c tgt pc1))
        ; tgt
        ; lr
        ; pc1
        ; pc1
        ]
    in
    let entries = List.init p.transactions ~f:(fun e -> cfg "entry" ~e ~lo:0 pcb) in
    let start_k = sel_bottom bus.wdata (Isa.clog2 p.transactions) in
    let host_start = hw ctrl &: bit bus.wdata 7 in
    let next_pc =
      priority_select_with_default
        [ { With_valid.valid = idle; value = (match entries with [ e ] -> e | _ -> mux start_k entries) }
        ; { valid = on_now; value = on_target }
        ; { valid = event_now; value = bu.vector }
        ; { valid = advance; value = target }
        ]
        ~default:pc
    in
    let issue = cut |: event_now |: advance in
    pc <== rg next_pc;
    issued <== rg (issue |: host_start);
    lr <== rg ~enable:(advance &: nx_is Call) pc1;
    k <== rg (mux2 (issue |: ~:live) (zero 3) (mux2 (acting &: (k <>:. 7)) (k +:. 1) k));
    endw <== rg (live &: ~:x &: quiet &: (endw |: (rw_done &: nx_end)));
    xs <== rg stop_now;
    running <== rg (mux2 running ~:x host_start);
    cur_set <== rg (mux2 x (zero mb) (mux2 (mid_now &: (mid <>:. 0)) mid cur_set));
    bf <== rg (mux2 x (zero p.on_entries) (armed &: on_cond));
    on_pend <== rg (mux2 (live &: ~:cut &: ~:x) on_hit (zero p.on_entries));
    stop_pend <== rg (live &: stop_req &: ~:x);
    hs_wait
    <== rg (live &: quiet &: ~:x &: (hs_wait |: (push &: common "hs")) &: ~:(bu.hs_done));
    cut_first <== rg (on_now |: (cut_first &: live &: ~:act &: ~:pop0 &: ~:issue));
    popst
    <== rg
          (mux2
             (issue |: ~:live)
             (zero 2)
             (mux2 pop_e (of_int ~width:2 3)
                (mux2 pop_s (of_int ~width:2 2)
                   (mux2 (pop0 &: ~:has_d) (of_int ~width:2 1)
                      (mux2 (popst ==:. 3) (zero 2) popst)))));
    (* status: bit 0 busy, 1 done, 2 failed, 3 stopped; the error index *)
    let fails = nx_is Fail in
    let why =
      rg ~enable:(stop_now |: (end_word &: quiet) |: host_start)
        (mux2 host_start (zero 3) (mux2 stop_now (of_int ~width:3 4) (mux2 fails (of_int ~width:3 2) (of_int ~width:3 1))))
    in
    let err = rg ~enable:((end_word &: quiet &: fails) |: host_start) (mux2 host_start (zero 8) (uresize t_field 8)) in
    let status = mux2 running (zero 3) why @: running in
    (* ---------------------------------------------------------------- *)
    (* EC                                                                *)
    (* ---------------------------------------------------------------- *)
    let eb = p.elapsed_bits in
    let ec_reg = wire eb in
    let was_timed = rg timed_c in
    let was_tend = rg (live &: t_end) in
    let was_cut = rg (cut |: event_now) in
    let was_active = rg bu.active in
    let x0 = rg host_start in
    let ec_restart =
      x0 |: (was_timed &: run_c) |: (was_tend &: ~:cont) |: was_cut |: (was_active &: ~:(bu.active))
    in
    let ec = mux2 ec_restart (one eb) (mux2 (ec_reg ==: ones eb) ec_reg (ec_reg +:. 1)) in
    ec_reg <== rg ec;
    let e_idx = tfield "e" in
    let ew = tfield "ew" in
    let e_store = t_end &: quiet &: (e_idx <>:. zero_idx) in
    let e_pair = ew >=:. 16 in
    let e_cap = log_shift srl (ones 32) (of_int ~width:6 31 -: uresize ew 6) in
    let ec32 = uresize ec 32 in
    let e_val = mux2 (ec32 >: e_cap) e_cap ec32 in
    (* ---------------------------------------------------------------- *)
    (* Writes: the W port (core, else bit unit), the host, specials      *)
    (* ---------------------------------------------------------------- *)
    let d_rf = d_idx <:. p.rf_words in
    let core_w = (alu_we &: d_rf) |: e_store in
    let w_en = core_w |: (bu.rf_we &: ~:ports &: running) in
    let w_addr = mux2 core_w (mux2 is_timed e_idx d_idx) bu.rf_waddr in
    let w_lo = mux2 core_w (mux2 is_timed (sel_bottom e_val 16) dval) bu.rf_wdata in
    let w_pair = core_w &: is_timed &: e_pair in
    let w_odd = mux2 w_pair (select e_val 31 16) w_lo in
    let rf_r = Map.find p "rf" in
    let host_byte = bus.wdata @: bus.wdata in
    let bus_even = mux2 idle host_byte w_lo in
    let bus_odd = mux2 idle host_byte w_odd in
    let tag_off r = uresize r (rb + 1) -: uresize bu.tag_lo (rb + 1) in
    (* the host's RF bytes: offset, word decode *)
    let rf_off = bus.addr -:. (C.base + rf_r.at) in
    let rf_hit = (bus.addr >=:. C.base + rf_r.at) &: (rf_off <:. 2 * p.rf_words) in
    let h_rf = bus.write &: idle &: rf_hit in
    let h_word = binary_to_onehot (select rf_off rb 1) in
    List.iteri rf ~f:(fun idx r ->
      let we = (w_en &: (w_addr ==:. idx)) |: (if idx % 2 = 1 then w_pair &: (w_addr ==:. idx - 1) else gnd) in
      let h b = h_rf &: (lsb rf_off ==:. b) &: bit h_word idx in
      let lo_en = we |: h 0 and hi_en = we |: h 1 in
      let d = if idx % 2 = 1 then bus_odd else bus_even in
      let lo = reg cspec ~enable:lo_en (sel_bottom d 8) in
      let hi = reg cspec ~enable:hi_en (sel_top d 8) in
      r <== hi @: lo;
      let tag = List.nth_exn tags idx in
      let set = bu.tag &: (tag_off (of_int ~width:rb idx) <: uresize bu.tag_n (rb + 1)) in
      tag <== rg (~:(lo_en |: hi_en) &: (set |: tag)));
    (* PR, SLH, THR, SL *)
    let is_sel = is_op op_sel in
    let sel_inv = field ~shapes:(runs [ op_sel ] @ imms [ op_sel ]) "inv" in
    let d_is r = alu_we &: (d_idx ==:. ridx r) in
    pr <== rg ~enable:(d_is Pr |: (exec &: is_sel)) (mux2 (exec &: is_sel) (port_a ^: repeat sel_inv 16) dval);
    let slh = wire 16 in
    let sl_any = reduce ~f:( |: ) (List.init p.stables ~f:(fun s -> d_is (Sl s))) in
    slh <== rg ~enable:(d_is Slh |: sl_any) (mux2 sl_any (zero 16) dval);
    (* THR and SL: written by an op (running) or by the host (idle, by
       byte); one data bus each, as the host's bits sit alike in every
       entry *)
    let two_writers r ~e ~lo ~opw ~data cur =
      concat_lsb
        (List.init (width cur) ~f:(fun j ->
           mux2 (hw (Map.addr p r ~e ((lo + j) / 8)) |: opw) (bit data j) (bit cur j)))
    in
    let host_bits ~lo n = concat_lsb (List.init n ~f:(fun j -> bit bus.wdata ((lo + j) % 8))) in
    let thr_data = mux2 running dval (host_bits ~lo:Map.thr0_lo 16) in
    List.iteri thr ~f:(fun c t ->
      t <== rg (two_writers "channel" ~e:c ~lo:Map.thr0_lo ~opw:(d_is (Thr c)) ~data:thr_data t));
    let sl_data = mux2 running (uresize (slh @: dval) sbits) (host_bits ~lo:sb sbits) in
    List.iteri sl ~f:(fun s v ->
      v <== rg (two_writers "stable" ~e:s ~lo:sb ~opw:(d_is (Sl s)) ~data:sl_data v));
    (* CP: follows writes to its RF word (the W port, a host byte, a tag),
       by index compares as the RF words' own enables are *)
    let cp =
      List.init p.copies ~f:(fun c ->
        let en = cfg "copy" ~e:c ~lo:0 1 in
        let src = cfg "copy" ~e:c ~lo:1 rb in
        let valid = en &: (src <:. p.rf_words) in
        let core = (w_en &: (w_addr ==: src)) |: (w_pair &: lsb src &: (w_addr ==: (src &: ~:(one rb)))) in
        let host b = h_rf &: (lsb rf_off ==:. b) &: (select rf_off rb 1 ==: src) in
        let lo_en = valid &: (core |: host 0)
        and hi_en = valid &: (core |: host 1) in
        let tg = valid &: bu.tag &: (tag_off src <: uresize bu.tag_n (rb + 1)) in
        let d = mux2 (lsb src) bus_odd bus_even in
        (* as the RF: a write beats a tag *)
        let lo = rg ~enable:(lo_en |: tg) (mux2 lo_en (sel_bottom d 8) (zero 8)) in
        let hi = rg ~enable:(hi_en |: tg) (mux2 hi_en (sel_top d 8) (zero 8)) in
        hi @: lo)
    in
    (* flags *)
    let fl_r = Map.find p "fl" in
    let f_dec = binary_to_onehot f_idx and b_dec = binary_to_onehot bu.fl_waddr in
    let fl =
      List.init p.flags ~f:(fun j ->
        let cw = fl_core_we &: bit f_dec j in
        let bw = bu.fl_we &: bit b_dec j in
        let h = hw (fl_r.at + (j / 8)) in
        let v = mux2 cw f_val (mux2 bw bu.fl_wdata (bit bus.wdata (j % 8))) in
        rg ~enable:(cw |: bw |: h) v)
    in
    flags <== concat_lsb fl;
    flw_core <== fl_core_we;
    flw_idx <== f_idx;
    flw_host <== concat_lsb (List.init ((p.flags + 7) / 8) ~f:(fun b -> hw (fl_r.at + b)));
    (* CY, CS, ACC *)
    cy <== rg ~enable:(exec &: is_op op_add) (msb sum);
    cs <== rg ~enable:(exec &: is_cmp) cs_new;
    acc <== rg ~enable:alu_we dval;
    (* ---------------------------------------------------------------- *)
    (* Drives                                                            *)
    (* ---------------------------------------------------------------- *)
    let commit =
      live &: ~:x
      &: ((act &: ((is_timed &: ~:cont) |: is_start |: cut_first)) |: pop_s)
    in
    let drv = exec &: is_op op_drv in
    let drv_pin = fsel (Isa.field p (Run_op op_drv) "pin") in
    let drv_level = fsel (Isa.field p (Run_op op_drv) "level") in
    let pd_v = wire p.pins in
    let pd_l = List.init p.pins ~f:(fun n -> rg ~enable:(drv &: (drv_pin ==:. n)) drv_level) in
    let pd_set = mux2 drv (uresize (binary_to_onehot drv_pin) p.pins) (zero p.pins) in
    pd_v <== rg (mux2 (commit |: x) (zero p.pins) pd_v |: pd_set);
    let rest = cfg ~spec "rest" ~lo:0 (2 * p.pins) in
    let held_v = wire p.pins and held_e = wire p.pins in
    let resting = idle |: x in
    let cur =
      List.init p.pins ~f:(fun n ->
        let l = List.nth_exn pd_l n in
        let take = commit &: bit pd_v n in
        ( mux2 resting (bit rest (2 * n)) (mux2 take (l ==:. 1) (bit held_v n))
        , mux2 resting (bit rest ((2 * n) + 1)) (mux2 take (l <=:. 1) (bit held_e n)) ))
    in
    let cur_v = concat_lsb (List.map cur ~f:fst) and cur_e = concat_lsb (List.map cur ~f:snd) in
    held_v <== rg cur_v;
    held_e <== rg cur_e;
    (* ---------------------------------------------------------------- *)
    (* Channels                                                          *)
    (* ---------------------------------------------------------------- *)
    let is_push = is_op op_push in
    let push_x = exec &: is_push in
    let j = field ~shapes:(runs [ op_pop; op_push ] @ imms [ op_push ]) "j" in
    let push_last = field ~shapes:(runs [ op_push ] @ imms [ op_push ]) "last" in
    let push_f name = fsel (Isa.field p (Run_op op_push) name) in
    let push_inv = push_f "inv" in
    let push_data =
      mux2 is_imm imm
        (mux2 (push_f "fl")
           (uresize (pick flags (sel_bottom (push_f "a") fb) ^: push_inv) 16)
           (port_a ^: repeat push_inv 16))
    in
    let drop = wire p.channels in
    let no_room = (j ==:. 0) &: ~:has_d in
    let dropping = mux2 (j ==:. 0) ~:has_d (pick drop ch) in
    let ch_hot = uresize (binary_to_onehot ch) p.channels in
    let hot = mux2 push_x ch_hot (zero p.channels) in
    drop <== rg (hot &: repeat (dropping &: ~:push_last) p.channels |: (~:hot &: drop));
    let ovf_set = mux2 (push_x &: no_room) ch_hot (zero p.channels) |: bu.ovf in
    let chan_r = Map.find p "chan" in
    let status_bits set k =
      concat_lsb
        (List.init p.channels ~f:(fun c ->
           let clr = hwa (chan_r.at + c) &: bit bus.wdata k in
           reg_fb spec ~width:1 ~f:(fun s -> bit set c |: (s &: ~:clr))))
    in
    let ovf = status_bits ovf_set 0 and unf = status_bits bu.unf 1 in
    (* ---------------------------------------------------------------- *)
    (* Program store                                                     *)
    (* ---------------------------------------------------------------- *)
    let prog_r = Map.find p "prog" in
    let poff = bus.addr -:. (C.base + prog_r.at) in
    let pwrite = bus.write &: idle &: (bus.addr >=:. C.base + prog_r.at) &: (poff <:. 8 lsl pcb) in
    let reads = running |: host_start in
    word
    <== ram
          { Prog_store.a_clk = i.clock
          ; a_men = reads |: pwrite
          ; a_ren = reads
          ; a_wen = pwrite &: ~:reads
          ; a_addr = mux2 reads next_pc (select poff (pcb + 2) 3)
          ; a_din = repeat bus.wdata 8
          ; a_bm = concat_lsb (List.init 8 ~f:(fun b -> repeat (sel_bottom poff 3 ==:. b) 8))
          };
    (* ---------------------------------------------------------------- *)
    (* Bus read: STATUS, CHAN, RF, FL                                    *)
    (* ---------------------------------------------------------------- *)
    let byte_at v b = uresize (select v (Int.min (width v - 1) ((8 * b) + 7)) (8 * b)) 8 in
    let status_r = Map.find p "status" in
    let small =
      [ status_r.at, byte_at status 0; status_r.at + 1, err ]
      @ List.init p.channels ~f:(fun c -> chan_r.at + c, uresize (bit unf c @: bit ovf c) 8)
      @ List.init ((p.flags + 7) / 8) ~f:(fun b -> fl_r.at + b, byte_at flags b)
    in
    let rf_byte =
      let wsel = select rf_off rb 1 in
      let wv = read wsel in
      mux2 (lsb rf_off) (sel_top wv 8) (sel_bottom wv 8)
    in
    let rdata =
      reduce
        ~f:( |: )
        (mux2 rf_hit rf_byte (zero 8) :: List.map small ~f:(fun (off, v) -> mux2 (at off) v (zero 8)))
    in
    let o =
      { O.bus = { rdata = rg rdata }
      ; pin_value = bu.pin_own &: bu.pin_value |: (~:(bu.pin_own) &: cur_v)
      ; pin_enable = bu.pin_own &: bu.pin_enable |: (~:(bu.pin_own) &: cur_e)
      ; chan_ch = ch
      ; chan_j = j
      ; chan_remove = exec &: is_pop &: pop_f "last"
      ; chan_push = push_x &: ~:dropping
      ; chan_push_data = push_data
      ; chan_push_last = push_last
      ; busy = running
      ; bit =
          { word
          ; pc
          ; push
          ; finish = live &: first &: s1_kind
          ; cut
          ; stop = x
          ; step = (t_first &: ~:cont) |: pop_s
          ; ports
          ; rf_a = port_a
          ; rf_b = port_b
          ; flags
          ; sources = vec
          ; watched
          ; cp
          ; pin_level = i.pin_level
          }
      }
    in
    ( o
    , { pc
      ; word
      ; running
      ; x
      ; live
      ; first
      ; act
      ; acting
      ; endw
      ; run = run_c
      ; timed = timed_c
      ; cuttable
      ; stop_req
      ; on_hit
      ; stop_now
      ; on_now
      ; cut
      ; on_targets = List.map on_cfg ~f:snd
      ; event_now
      ; advance
      ; next_pc
      ; lr
      ; exec
      ; rw_last
      ; k
      ; commit
      ; pd_pending = pd_v
      ; drive_value = cur_v
      ; drive_enable = cur_e
      ; ec
      ; issued
      ; cut_first
      ; pop_s
      ; mid_now
      ; armed
      ; armed_before
      ; bf_before = bf
      ; bf_now
      } )
  ;;

  let create_with_sram ram i = fst (create_with_monitor ram i)
  let create i = create_with_sram Prog_store.model i
end
