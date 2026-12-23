(* The engine's control core, built to the specification in isa.ml's top
   comment (sections 1-8, 10) for one [Isa.params]; every field position
   comes from [Isa.layout] / [Isa.field], every width from the params. The
   bit unit is outside, behind [Bit_port]; the channels are outside, behind
   the channel port below (chan_port.ml builds them); the program store is
   the SRAM passed in.

   Readings of the spec (where it is open, or one way among several):
   - S1 holds while the bit unit is [active]; a word it held acts at R + 1.
     The bit unit learns R from [finish] (the S1 word is current): with
     trailing INF work that is R + 1, the first cycle the core knows no
     item follows. S2 waits for [released]. A cut's target has neither.
   - An op executes in its word's first acting cycle, also in a cut's or an
     event's cycle (a run is cut only in its word's last cycle; an INF
     word's op happens, section 3); an item's push and a TIMED's ~elapsed
     do not happen in a cut cycle.
   - The end after a RUN/IMM word with DONE/FAIL: the word stays current
     ([endw]) until released (timed: cuttable); X is that cycle.
   - POP with WAIT finding no word: the cycle it is reached starts a timed
     step (S2 there); S is the first released cycle, E the first from S
     where its channel's "has" acts (watched), it executes at E + 1.
   - Reached = the first cycle current with S1 met; MID applies from it.
     The set in force is kept as its number (0: none armed).
   - A TIMED's timeout into a CONT word is not the step's E (EC goes on),
     but its ~elapsed is stored there too (the next word is not known yet);
     the chain's E stores again.
   - Slots and stables (structurally loop-free): a slot's inputs see the
     stables as computed over the slots of a first level (whose stable
     inputs see every slot read 0): a slot -> stable -> slot -> stable
     chain is exact, a deeper one is not; a stable's own input sees the
     real slots and lower stables.
   - A tagged RF word reads 0 everywhere (ports, host, CP); a host byte
     write ends its tag (the other byte keeps its value).
   - Config is write-only; fields not used here are not kept: a channel's
     DIR, FB (the slot's build), WB, DEPTH (chan_port.ml keeps them), the
     copy table's EN (CP follows SRC either way; a disabled copy is never
     read). THR0 and SL0 are kept as written, sharing their bits with TR's
     and SR's CP i (TR_EN / SR_EN pick); config has no reset.
   - A host stop written in cycle t is pending from t (cut in t if
     cuttable). A CALL code on any format writes LR.

   Channel port (CH from the POP / PUSH word's ch field):
     chan_count   per channel: from_host words held (taken, uncommitted
                  ones too), to_host room in words; "has" is >= 1, has_thr
                  >= L
     chan_entry   entry J of CH's oldest whole word (the POP's)
     chan_ovf chan_unf  per channel: an overflow / underrun (CHAN status)
     chan_ch chan_j     the word's CH and J
     chan_remove        POP LAST executes: take and commit that word
     chan_push(_data, _last)  PUSH entry J (LAST: the word enters CH) *)
open! Base
open Hardcaml
open Signal

(* [mux], also over one input (a table of one entry) *)
let mux s l =
  match l with
  | [ x ] -> x
  | _ -> mux s l
;;

module type Config = sig
  val p : Isa.params
  val base : int
end

(* The engine's host register map (section 10), byte offsets from the
   engine's base: regions in order, each entry a whole number of bytes.
   The FIFO and FB regions follow [size] (chan_port.ml). *)
module Map = struct
  type region =
    { name : string
    ; at : int
    ; entries : int
    ; bits : int (* per entry *)
    ; stride : int (* bytes per entry *)
    }

  (* the bit unit's tables: Bit_config's layouts *)
  let line_bits p = Bit_config.bits (Bit_config.line_fields p)
  let context_bits p = Bit_config.bits (Bit_config.context_fields p)
  let crc_bits p = Bit_config.bits (Bit_config.crc_fields p)

  (* channel entry: DIR FB WB DEPTH TR_EN, then THR0 (TR_EN = 0) or TR's
     CP i in THR0's low bits (TR_EN = 1) *)
  let wb_lo = 2
  let depth_lo = 10
  let tr_lo p = depth_lo + Isa.depth_bits p
  let thr0_lo p = tr_lo p + 1
  let channel_bits p = thr0_lo p + 16

  (* stable entry: IN, SR_EN, then SL0 (SR_EN = 0) or TWO, CP i *)
  let stable_bits (p : Isa.params) = Isa.cond_bits p + 1 + Int.max p.stable_bits (1 + Isa.copy_bits p)

  let regions (p : Isa.params) =
    let sb = Isa.src_bits p
    and cb = Isa.cond_bits p in
    let l =
      [ "ctrl", 1, 8
      ; "status", 1, 16
      ; "chan", p.channels, 8
      ; "rf", p.rf_words, 16
      ; "fl", 1, p.flags
      ; "prog", 1 lsl p.pc_bits, Isa.word_bits
      ; "line", p.lines, line_bits p
      ; "channel", p.channels, channel_bits p
      ; "context", p.contexts, context_bits p
      ; "pin", p.pins, 3
      ; "crc", p.crc_configs, crc_bits p
      ; "slot", p.slots, (4 * sb) + 16
      ; "stable", p.stables, stable_bits p
      ; "on", p.on_entries, cb + p.pc_bits
      ; "set", p.on_sets, p.on_entries
      ; "copy", p.copies, 1 + Isa.clog2 p.rf_words (* SRC: an RF word *)
      ; "entry", p.transactions, p.pc_bits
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
end

module Make (C : Config) = struct
  let p = C.p

  let () =
    Isa.check_params p;
    let limit what n max = if n > max then raise_s [%message "Core: limit" what (n : int) (max : int)] in
    limit "reg_bits" p.reg_bits 7 (* a copy entry in one byte *);
    limit "transactions" p.transactions 8;
    limit "pc_bits" p.pc_bits 16;
    limit "timer_bits" p.timer_bits 32 (* TS = 1 reads at most a pair *);
    limit "elapsed_bits" p.elapsed_bits 32;
    if Int.min 16 (Isa.depth_bits p + 1) < Isa.copy_bits p then raise_s [%message "Core: TR's CP i past THR0's kept bits"];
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
  let mb = Isa.mid_bits p
  let cpb = Isa.copy_bits p
  let count_bits = Isa.depth_bits p + 1
  let ridx r = Isa.reg_index p r
  let zero_idx = ridx Zero
  let pr_idx = ridx Pr

  module I = struct
    type 'a t =
      { clock : 'a
      ; clear : 'a
      ; bus : 'a Reg_bus.Master.t [@rtlprefix "bus_"]
      ; pin_level : 'a [@bits p.pins]
      ; chan_count : 'a list [@length p.channels] [@bits count_bits]
      ; chan_entry : 'a [@bits 16]
      ; chan_ovf : 'a [@bits p.channels]
      ; chan_unf : 'a [@bits p.channels]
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
    ; s1_ok : Signal.t (* S1 met (or none: a cut's target) *)
    ; reached : Signal.t (* the current word is reached in this cycle or was *)
    ; act : Signal.t (* the word acts in this cycle (its first acting cycle) *)
    ; acting : Signal.t (* the word acts now or acted before *)
    ; endw : Signal.t (* a DONE/FAIL word's end waits *)
    ; run : Signal.t (* a run cycle *)
    ; timed : Signal.t (* a timed-domain cycle *)
    ; cuttable : Signal.t
    ; stop_req : Signal.t
    ; on_hit : Signal.t (* fired or pending ~on entries, still armed *)
    ; on_fire : Signal.t (* entries firing in this cycle *)
    ; on_v : Signal.t (* each entry's watched condition v(t) *)
    ; stop_now : Signal.t (* #1 *)
    ; on_now : Signal.t (* #2 *)
    ; cut : Signal.t
    ; on_targets : Signal.t list
    ; event_now : Signal.t (* #3, the bit unit's *)
    ; t_end : Signal.t (* a TIMED's condition acts or it times out *)
    ; chit : Signal.t (* a TIMED's condition acts *)
    ; advance : Signal.t (* the word ends by NX, its end, or an item's push *)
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
    ; cut_first : Signal.t (* the word is a cut's target, not yet acted *)
    ; popst : Signal.t (* a waiting POP: 0 -, 1 before S, 2 after S, 3 E passed *)
    ; pop_s : Signal.t (* a waiting POP's S *)
    ; pop_e : Signal.t (* its E *)
    ; mid_now : Signal.t (* the word's MID is in force in this cycle *)
    ; armed : Signal.t (* AS in force in this cycle *)
    ; armed_before : Signal.t (* AS in the cycle before *)
    ; bf : Signal.t (* BF before this cycle *)
    ; e_store : Signal.t (* ~elapsed stored in this cycle *)
    ; s2 : Signal.t
    ; hs_wait : Signal.t (* S4: an HS item pushed, not completed *)
    ; set_no : Signal.t (* number of the set in force before this cycle (0: none) *)
    }

  (* Bit [idx] of [vec]; 0 past its end. *)
  let pick vec idx =
    let n = 1 lsl width idx in
    let l = bits_lsb vec in
    if List.length l >= n then mux idx (List.take l n) else mux idx (l @ [ gnd ])
  ;;

  let create_with_monitor ?storage ?rf_storage ram (i : _ I.t) =
    let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
    (* configuration and the RF: Storage words (no reset), [storage] and
       [rf_storage] their cells *)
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
    (* one signal per offset: words of one byte share its clock gate *)
    let hws = Hashtbl.create (module Int) in
    let hw off = Hashtbl.find_or_add hws off ~default:(fun () -> hwa off &: idle) in
    let cfg_bank = Storage.bank ?kind:storage ~clock:i.clock bus.wdata in
    let cfg_word ~enable f = Storage.word cfg_bank ~enable f in
    (* A config field [lo, lo + width) of entry [e] of region [r], written
       by the host while idle, one byte at a time. *)
    (* registers are named by part (PART__n), for the area by part *)
    let nreg = ref 0 in
    let named part s =
      Int.incr nreg;
      s -- Printf.sprintf "%s__%d" part !nreg
    in
    let cfg r ?(e = 0) ~lo width =
      let v = wire width in
      let bytes = List.range (lo / 8) (((lo + width - 1) / 8) + 1) in
      let parts =
        List.map bytes ~f:(fun b ->
          let l = Int.max lo (8 * b) and h = Int.min (lo + width) ((8 * b) + 8) in
          named ("cfg" ^ r) (cfg_word ~enable:(hw (Map.addr p r ~e b)) (fun d -> select d ((h - 1) % 8) (l % 8))))
      in
      v <== concat_lsb parts;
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
      let cases = List.filter_map shapes ~f:(fun s -> if has_field s name then Some (s, Isa.field p s name) else None) in
      if List.is_empty cases then raise_s [%message "Core: no field" name];
      let width = List.fold cases ~init:0 ~f:(fun w (_, (f : Isa.field)) -> Int.max w f.width) in
      let places =
        List.dedup_and_sort (List.map cases ~f:(fun (_, (f : Isa.field)) -> f.lo, f.width)) ~compare:[%compare: int * int]
      in
      let value (lo, w) = uresize (select word (lo + w - 1) lo) width in
      match places with
      | [ pl ] -> value pl
      | pl :: rest ->
        List.fold rest ~init:(value pl) ~f:(fun acc pl ->
          let here =
            List.filter_map cases ~f:(fun (s, (f : Isa.field)) -> Option.some_if (f.lo = fst pl && f.width = snd pl) (is_shape s))
          in
          mux2 (reduce ~f:( |: ) here) (value pl) acc)
      | [] -> assert false
    in
    let runs ops = List.map ops ~f:(fun o -> Isa.Run_op o) in
    let imms ops = List.map ops ~f:(fun o -> Isa.Imm_op o) in
    let rw_shapes name = List.filter Isa.all_shapes ~f:(fun s -> match s with Run_op _ | Imm_op _ -> has_field s name | _ -> false) in
    let op_add = 1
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
      assert (Isa.op_code (Drv { pin = 0; level = Low }) = op_drv);
      assert (Isa.op_code Nop = 0);
      assert (Isa.kind_code (Check { parity = false; ok = None }) = 5)
    in
    let is_op o = (is_run |: is_imm) &: (op ==:. o) in
    let rf_ f s = fsel (Isa.field p s f) in
    let rw = is_run |: is_imm in
    let common name =
      let a = Isa.field p (Run_op 0) name
      and b = Isa.field p (Imm_op 1) name in
      if a.width <> b.width then raise_s [%message "Core: RUN and IMM fields differ" name];
      if a.lo = b.lo then fsel a else mux2 is_imm (fsel b) (fsel a)
    in
    let inf = rw &: common "inf" in
    let dl = common "dl" in
    let nx_is c = nx ==:. Isa.code Isa.nx_codes c in
    let nx_end = nx_is Done |: nx_is Fail in
    let pure_end = is_run &: (op ==:. 0) &: (dl ==:. 0) &: ~:inf &: nx_end in
    let st_f = rf_ "st" (Item_kind 0) in
    let kind = rf_ "kind" (Item_kind 0) in
    let () = assert (String.equal Isa.kind_names.(4) "until") in
    let is_header = is_item &: (kind ==:. 4) &: rf_ "hd" (Item_kind 4) in
    let is_start = is_item &: (st_f <>:. 0) &: ~:is_header (* a header is a run word *) in
    let cont = is_timed &: rf_ "cont" Timed_word in
    let is_pop = is_shape (Run_op op_pop) in
    let pop_wait = is_pop &: rf_ "wait" (Run_op op_pop) in
    (* ---------------------------------------------------------------- *)
    (* Condition unit                                                    *)
    (* ---------------------------------------------------------------- *)
    let flags = wire p.flags in
    let base_of s = Isa.source_index p s in
    let warm = rg vdd in
    let prev_level = rg i.pin_level in
    let rises = i.pin_level &: ~:prev_level &: repeat warm p.pins in
    let falls = ~:(i.pin_level) &: prev_level &: repeat warm p.pins in
    let cp = List.init p.copies ~f:(fun _ -> wire 16) in
    let cp_pick idx = mux idx cp in
    let chan_has = concat_lsb (List.map i.chan_count ~f:(fun n -> n <>:. 0)) in
    (* has_thr: count >= L; an L past the count's bits never holds, so each
       CP is picked as its low count_bits bits and one bit "above" *)
    let narrow v =
      if count_bits >= width v
      then uresize v (count_bits + 1)
      else mux2 (drop_bottom v count_bits <>:. 0) (ones (count_bits + 1)) (uresize v (count_bits + 1))
    in
    let cp_narrow = List.map cp ~f:narrow in
    let has_thr =
      concat_lsb
        (List.mapi i.chan_count ~f:(fun c n ->
           (* THR0 kept as its low count_bits bits and, per byte, whether any
              bit above them is set; with TR_EN its low bits are TR's CP i *)
           let low, thr0 =
             let lo0 = Map.thr0_lo p in
             let kept = Int.min 16 count_bits in
             let parts =
               List.map (List.range (lo0 / 8) (((lo0 + 15) / 8) + 1)) ~f:(fun b ->
                 let l = Int.max lo0 (8 * b) and h = Int.min (lo0 + 16) ((8 * b) + 8) in
                 let en = hw (Map.addr p "channel" ~e:c b) in
                 let low = List.filter (List.range l h) ~f:(fun k -> k - lo0 < kept) in
                 let high = List.filter (List.range l h) ~f:(fun k -> k - lo0 >= kept) in
                 let bits d l = List.map l ~f:(fun k -> bit d (k % 8)) in
                 ( List.map low ~f:(fun k -> named "cfgchannel" (cfg_word ~enable:en (fun d -> bit d (k % 8))))
                 , if List.is_empty high
                   then []
                   else [ named "cfgchannel" (cfg_word ~enable:en (fun d -> reduce ~f:( |: ) (bits d high))) ] ))
             in
             let low = concat_lsb (List.concat_map parts ~f:fst) in
             ( low
             , match List.concat_map parts ~f:snd with
               | [] -> uresize low (count_bits + 1)
               | big -> mux2 (reduce ~f:( |: ) big) (ones (count_bits + 1)) (uresize low (count_bits + 1)) )
           in
           let tr_en = cfg "channel" ~e:c ~lo:(Map.tr_lo p) 1 in
           let l = mux2 tr_en (mux (sel_bottom low cpb) cp_narrow) thr0 in
           uresize n (count_bits + 1) >=: l))
    in
    (* The sources in Isa.groups order. *)
    let sources ~slots ~stables =
      let parts =
        [ base_of (Flag 0), flags
        ; base_of (Level 0), i.pin_level
        ; base_of (Rises 0), rises
        ; base_of (Falls 0), falls
        ; base_of (Slot 0), slots
        ; base_of (Stable 0), stables
        ; base_of (Has 0), chan_has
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
    let slot0 = base_of (Slot 0)
    and stable0 = base_of (Stable 0) in
    let in_range idx lo n = (idx >=:. lo) &: (idx <:. lo + n) in
    let rel idx lo n = sel_bottom (idx -:. lo) (Isa.clog2 n) in
    let slot_cfg =
      List.init p.slots ~f:(fun s ->
        List.init 4 ~f:(fun j -> cfg "slot" ~e:s ~lo:(j * sb) sb), cfg "slot" ~e:s ~lo:(4 * sb) 16)
    in
    let sbits = p.stable_bits in
    let stable_cfg =
      List.init p.stables ~f:(fun s ->
        (* SL0 and SR's TWO, CP i share their bits (SR_EN picks) *)
        let en = cfg "stable" ~e:s ~lo:cb 1 in
        let v = cfg "stable" ~e:s ~lo:(cb + 1) (Map.stable_bits p - cb - 1) in
        cfg "stable" ~e:s ~lo:0 cb, sel_bottom v sbits, concat_msb [ select v cpb 1; lsb v; en ])
    in
    (* a stable's count: cnt(t) = 0 if its input is 0 in t, 1 if restarted
       (a watched flag written at t-1's end), else cnt(t-1) + 1
       (saturating); its value cnt(t) >= max (L, 1) *)
    let cnt = List.init p.stables ~f:(fun _ -> wire sbits) in
    let touched = List.init p.stables ~f:(fun _ -> wire 1) in
    let held =
      List.map3_exn stable_cfg cnt touched ~f:(fun (_, sl0, sr) cnt touched ->
        let next = mux2 touched (one sbits) (mux2 (cnt ==: ones sbits) cnt (cnt +:. 1)) in
        (* L in 16 bits, or 32 (TWO) for longer counts *)
        let ci = sel_bottom (drop_bottom sr 2) cpb in
        let lw = if sbits <= 16 then 16 else 32 in
        let l =
          if lw = 16 then cp_pick ci else mux2 (bit sr 1) (cp_pick (ci +:. 1)) (zero 16) @: cp_pick ci
        in
        let l = mux2 (lsb sr) l (uresize sl0 lw) in
        next, uresize next (Int.max lw sbits) >=: uresize l (Int.max lw sbits))
    in
    (* the non-slot, non-stable part of each stable's input, picked once *)
    let no_slots = zero p.slots
    and no_stables = zero p.stables in
    let vec0 = sources ~slots:no_slots ~stables:no_stables in
    let stable_ins =
      List.map stable_cfg ~f:(fun (inp, _, _) ->
        let src = sel_bottom inp sb in
        src, msb inp, pick vec0 src)
    in
    let stable_value j inp_v = mux2 inp_v (snd (List.nth_exn held j)) gnd in
    (* level A: slots read 0 *)
    let stables_a =
      List.foldi stable_ins ~init:[] ~f:(fun j acc (src, inv, x) ->
        let lower = if j = 0 then x else mux2 (in_range src stable0 j) (mux (rel src stable0 j) (List.rev acc)) x in
        let lower = mux2 (in_range src slot0 p.slots) gnd lower in
        stable_value j (lower ^: inv) :: acc)
      |> List.rev
    in
    let slots_of vec =
      concat_lsb (List.map slot_cfg ~f:(fun (ins, lut) -> pick lut (concat_lsb (List.map ins ~f:(pick vec)))))
    in
    let stables_with slots =
      List.foldi stable_ins ~init:([], []) ~f:(fun j (xs, acc) (src, inv, x) ->
        let v = if j = 0 then x else mux2 (in_range src stable0 j) (mux (rel src stable0 j) (List.rev acc)) x in
        let v = mux2 (in_range src slot0 p.slots) (mux (rel src slot0 p.slots) (bits_lsb slots)) v ^: inv in
        v :: xs, stable_value j v :: acc)
      |> fun (xs, acc) -> List.rev xs, List.rev acc
    in
    (* level B: the stables over level A's slots, and the slots over them:
       a slot may read a stable whose input is another slot (isa.ml
       section 4: no stable >= one its value feeds), one such step deep *)
    let slots_a = slots_of (sources ~slots:no_slots ~stables:(concat_lsb stables_a)) in
    let _, stables_b = stables_with slots_a in
    let slots = slots_of (sources ~slots:no_slots ~stables:(concat_lsb stables_b)) in
    let stable_inputs, stables = stables_with slots in
    List.iteri cnt ~f:(fun j c ->
      let next, _ = List.nth_exn held j in
      c <== (rg (mux2 (List.nth_exn stable_inputs j) next (zero sbits)) -- Printf.sprintf "stable_cnt%d" j));
    let vec = sources ~slots ~stables:(concat_lsb stables) in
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
    let popst = wire 2 in
    let live = running &: ~:xs in
    let first = (k ==:. 0) &: ~:endw in
    (* ---------------------------------------------------------------- *)
    (* Stalls                                                            *)
    (* ---------------------------------------------------------------- *)
    let fresh = is_start &: ~:(bu.continues) in
    let s1_kind = (rw &: ~:inf) |: (is_timed &: ~:cont) |: is_start |: is_header in
    let s1_ok = ~:(bu.active) |: cut_first in
    let ch = field ~shapes:(runs [ op_pop; op_push ] @ imms [ op_push ]) "ch" in
    let has_d = pick chan_has ch in
    let has_prev = rg has_d in
    let pre = live &: first &: (s1_ok |: ~:s1_kind) &: ~:hs_wait in
    (* a waiting POP's check cycle (it finds no word: a timed step) *)
    let pop0 = pre &: pop_wait &: (popst ==:. 0) in
    let pop_timed = pop0 &: ~:has_d in
    let s2_first = (is_timed &: ~:cont) |: fresh |: pure_end in
    let s2 =
      (pre &: ~:cut_first &: ((s2_first &: (popst ==:. 0)) |: pop_timed)) |: (live &: (popst ==:. 1)) |: (live &: endw)
    in
    let s2ok = bu.released |: cut_first in
    let stall2 = pre &: s2_first &: (popst ==:. 0) &: ~:s2ok in
    let stall3 = is_item &: ~:is_header &: ~:(bu.room) in
    let pop_waiting = (popst ==:. 1) |: (popst ==:. 2) in
    let pop_s = ((pop_timed &: s2ok) |: (live &: (popst ==:. 1) &: bu.released)) in
    let pop_e = (pop_s &: has_d) |: (live &: (popst ==:. 2) &: has_prev) in
    let act = pre &: ~:stall2 &: ~:stall3 &: ~:pop_timed &: ~:pop_waiting in
    let acting = act |: (live &: ~:first &: ~:endw) in
    let run_c = live &: ~:endw &: ((rw &: ~:inf &: acting) |: (is_header &: act)) in
    let timed_c = live &: ~:run_c in
    let rw_last = acting &: rw &: (k ==: dl) &: ~:pure_end in
    let last = rw_last |: (act &: (pure_end |: is_header)) in
    (* ---------------------------------------------------------------- *)
    (* ~on and the host stop                                             *)
    (* ---------------------------------------------------------------- *)
    let on_cfg = List.init p.on_entries ~f:(fun e -> cfg "on" ~e ~lo:0 cb, cfg "on" ~e ~lo:cb pcb) in
    let arms = List.init p.on_sets ~f:(fun e -> cfg "set" ~e ~lo:0 p.on_entries) in
    let set_tab n = mux n (zero p.on_entries :: arms) in
    let cur_set = wire mb in
    let bf = wire p.on_entries in
    let mid_now = live &: s1_kind &: s1_ok &: (mid <>:. 0) in
    let armed_before = set_tab cur_set in
    let armed = set_tab (mux2 mid_now mid cur_set) in
    let went_up = armed &: ~:armed_before in
    (* v(t): the condition in t in the cycle the entry is armed, else in t-1 *)
    let on_raw = concat_lsb (List.map on_cfg ~f:(fun (c, _) -> cond_of vec c)) in
    let on_v = (went_up &: on_raw) |: (~:went_up &: rg on_raw) in
    let fire = armed &: on_v &: ~:bf in
    let on_pend = wire p.on_entries in
    let on_hit = armed &: (on_pend |: fire) in
    let on_target =
      List.foldi (List.rev on_cfg) ~init:(zero pcb) ~f:(fun j acc (_, t) -> mux2 (bit on_hit (p.on_entries - 1 - j)) t acc)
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
    let rd_words =
      List.init (1 lsl rb) ~f:(fun r -> if r < p.rf_words then List.nth_exn rf r else if r = pr_idx then pr else zero 16)
    in
    let rd_tags = List.init (1 lsl rb) ~f:(fun r -> if r < p.rf_words then List.nth_exn tags r else gnd) in
    let read idx = mux idx rd_words &: ~:(repeat (mux idx rd_tags) 16) in
    let fa = sel_bottom (field ~shapes:(rw_shapes "a") "a") rb in
    let fbr = field ~shapes:(runs [ op_add; op_logic; op_cmp; op_fshp; op_mux; op_sel ]) "b" in
    let imm = field ~shapes:(imms Isa.imm_ops) "imm" in
    let tfield name = rf_ name Timed_word in
    let to_f = tfield "to" in
    let ts = tfield "ts" in
    let t_r = sel_bottom to_f rb in
    let t_two = bit to_f rb in
    let t_floor = drop_bottom to_f (rb + 1) in
    let exec = act &: rw &: ~:pure_end in
    let timed_act = acting &: is_timed in
    let core_ports = exec |: timed_act in
    (* idle: port B reads a copy entry's new SRC as the host writes it *)
    let copy_r = Map.find p "copy" in
    let src_narrow = select bus.wdata (Isa.clog2 p.rf_words) 1 in
    let src_of_wdata = uresize src_narrow rb in
    let addr_a = mux2 core_ports (mux2 is_timed t_r fa) bu.rf_a_addr in
    let addr_b = mux2 idle src_of_wdata (mux2 core_ports fbr bu.rf_b_addr) in
    (* port A's window from two banks (even, odd words): one read of each *)
    let port_a, port_a1 =
      let bank b = List.filteri (List.zip_exn rd_words rd_tags) ~f:(fun r _ -> r % 2 = b) in
      let rd l idx =
        let w = mux idx (List.map l ~f:fst)
        and t = mux idx (List.map l ~f:snd) in
        w &: ~:(repeat t 16)
      in
      let hi = drop_bottom addr_a 1 in
      let ev = rd (bank 0) (hi +: uresize (lsb addr_a) (width hi))
      and od = rd (bank 1) hi in
      mux2 (lsb addr_a) od ev, mux2 (lsb addr_a) ev od
    in
    let port_b = read addr_b in
    (* ---------------------------------------------------------------- *)
    (* ALU                                                               *)
    (* ---------------------------------------------------------------- *)
    let w_f = field ~shapes:(rw_shapes "w") "w" in
    let mask_of w = concat_lsb (List.init 16 ~f:(fun j -> (w ==:. 0) |: (w >:. j))) in
    let mask = mask_of w_f in
    let b_val = mux2 is_imm imm port_b in
    let cy = wire 1 in
    let cs = wire 1 in
    let acc = wire 16 in
    (* conditions used directly: the word's C (RUN, TIMED; IMM MUX: SEL),
       FOP x / BSET v, FOP y *)
    let c_run = rf_ "c" (Run_op 0) in
    let sel_f = rf_ "sel" (Imm_op op_mux) in
    let c_idx = mux2 is_timed (tfield "c") (mux2 is_imm (sel_bottom sel_f cb) c_run) in
    let cond_c = cond_of vec c_idx in
    let fop_f name = rf_ name (Run_op op_fop) in
    let bset_v = rf_ "v" (Run_op op_bset) in
    let is_fop = is_shape (Run_op op_fop) in
    let px = mux2 is_fop (uresize (fop_f "x") cb) bset_v in
    let cond_x = cond_of vec px in
    let cond_y = pick vec (fop_f "y") in
    (* ADD and CMP share the adder: CMP adds ~B' + 1 on bits [0, W) *)
    let is_cmp = is_op op_cmp in
    let add_shapes = runs [ op_add ] @ imms [ op_add ] in
    let inv_a = is_op op_add &: field ~shapes:add_shapes "inv_a" in
    let inv_b =
      (is_shape (Run_op op_add) &: rf_ "inv_b" (Run_op op_add)) |: (is_shape (Run_op op_cmp) &: rf_ "inv_b" (Run_op op_cmp))
    in
    let b_prime = mux2 inv_b ~:b_val b_val in
    let cmp_mask = mux2 is_imm (ones 16) mask in
    let cin = mux2 is_cmp vdd (mux (field ~shapes:add_shapes "cin") [ gnd; vdd; cy; gnd ]) in
    let add_x = mux2 is_cmp (port_a &: cmp_mask) (mux2 inv_a ~:port_a port_a) in
    let add_y = mux2 is_cmp ~:(b_prime &: cmp_mask) b_prime in
    let sum = ue add_x +: ue add_y +: uresize cin 17 in
    let add_d = sel_bottom sum 16 &: mask in
    let ge = msb sum in
    let eq = sel_bottom sum 16 ==:. 0 in
    let cmp_shapes = runs [ op_cmp ] @ imms [ op_cmp ] in
    let ckind = field ~shapes:cmp_shapes "kind" in
    let chain = field ~shapes:cmp_shapes "chain" in
    let neg = field ~shapes:cmp_shapes "neg" in
    let carry_on = eq &: chain &: cs in
    let cs_new = mux ckind [ mux2 chain cs vdd &: eq; ~:ge |: carry_on; (ge &: ~:eq) |: carry_on; gnd ] in
    let cmp_f = cs_new ^: neg in
    (* LOGIC: result bit = LUT bit 2a+b *)
    let lut4 = field ~shapes:(runs [ op_logic ] @ imms [ op_logic ]) "lut" in
    let lutb n = repeat (bit lut4 n) 16 in
    let logic_d =
      (lutb 0 &: ~:port_a &: ~:b_val)
      |: (lutb 1 &: ~:port_a &: b_val)
      |: (lutb 2 &: port_a &: ~:b_val)
      |: (lutb 3 &: port_a &: b_val)
      &: mask
    in
    (* the shifter, for FSH, FSHP and POP: half h of (x >> s) or (x << s),
       x 32 bits, s < 32; a left shift is a right shift of x reversed *)
    let is_fsh = is_shape (Run_op op_fsh) in
    let is_fshp = is_shape (Run_op op_fshp) in
    let fshp_f name = rf_ name (Run_op op_fshp) in
    let left = is_fshp &: fshp_f "left" in
    let hi_half = is_fshp &: fshp_f "hi" in
    let sh_k = uresize (field ~shapes:(runs [ op_fsh; op_pop ]) "k") 5 in
    let x32 = mux2 is_pop (uresize i.chan_entry 32) (mux2 (is_fshp &: fshp_f "one") (zero 16) port_a1 @: port_a) in
    let s5 = mux2 is_fshp (sel_bottom port_b 5) sh_k in
    let s_big = is_fshp &: (drop_bottom port_b 5 <>:. 0) in
    let xin = mux2 left (reverse x32) x32 in
    let h' = hi_half ^: left in
    let off = uresize (h' @: zero 4) 6 +: uresize s5 6 in
    let shifted = sel_bottom (log_shift srl (zero 32 @: xin) off) 16 in
    let sh = mux2 left (reverse shifted) shifted in
    let inv16 = repeat (is_fsh &: rf_ "inv" (Run_op op_fsh)) 16 in
    let fsh_lo = rf_ "lo" (Run_op op_fsh) in
    let fsh_mask = mask &: concat_lsb (List.init 16 ~f:(fun j -> fsh_lo <=:. j)) in
    let fsh_acc = mux2 (rf_ "accum" (Run_op op_fsh)) acc (zero 16) in
    let fsh_d = fsh_acc |: ((sh ^: inv16) &: fsh_mask) in
    let fshp_d = mux2 s_big (zero 16) sh &: mask in
    (* MUX, BSET, BTST, SEL *)
    let mux_inv_a = rf_ "inv_a" (Run_op op_mux) in
    let mux_inv_b = rf_ "inv_b" (Run_op op_mux) in
    let ma = mux2 mux_inv_a ~:port_a port_a in
    let mbv = mux2 mux_inv_b ~:port_b port_b in
    let pr_ge k = pr >=: uresize k 16 in
    let run_sel = mux2 (rf_ "prg" (Run_op op_mux)) (pr_ge c_run) cond_c in
    let imm_sel = mux2 (msb sel_f) (pr_ge (sel_bottom sel_f cb)) cond_c in
    let mux_d = mux2 is_imm (mux2 imm_sel imm port_a) (mux2 run_sel ma mbv &: mask) in
    let bk = field ~shapes:(runs [ op_bset; op_btst ]) "k" in
    let onehot = binary_to_onehot bk in
    let bset_d = port_a &: ~:onehot |: (onehot &: repeat cond_x 16) in
    let btst_f = pick port_a bk ^: rf_ "inv" (Run_op op_btst) in
    let is_sel = is_op op_sel in
    let sel_inv = field ~shapes:(runs [ op_sel ] @ imms [ op_sel ]) "inv" in
    let fop_v = pick (fop_f "lut") (cond_c @: cond_x @: cond_y) in
    (* POP *)
    let pop_fl = rf_ "fl" (Run_op op_pop) in
    let pop_d = sh &: mask in
    let pop_bit = lsb sh in
    (* D *)
    let dval =
      mux op [ zero 16; add_d; logic_d; zero 16; fsh_d; fshp_d; mux_d; bset_d; zero 16; b_val; zero 16; pop_d ]
    in
    let d_idx = sel_bottom (field ~shapes:(rw_shapes "d") "d") rb in
    let writes_d =
      reduce ~f:( |: ) (List.map [ op_add; op_logic; op_fsh; op_fshp; op_mux; op_bset; op_sel ] ~f:is_op)
      |: (is_pop &: ~:pop_fl)
    in
    let alu_we = exec &: writes_d in
    (* the core's flag port *)
    let f_idx = mux2 is_pop (sel_bottom (rf_ "d" (Run_op op_pop)) fb) (field ~shapes:(rw_shapes "f") "f") in
    let f_val = mux2 is_cmp cmp_f (mux2 is_fop fop_v (mux2 is_pop pop_bit btst_f)) in
    let fl_core_we =
      exec &: (is_cmp |: is_op op_btst |: is_fop |: (is_pop &: pop_fl)) &: (f_idx <>:. Isa.flag_none p)
    in
    (* ---------------------------------------------------------------- *)
    (* Timed steps: ST, the length, ~elapsed                             *)
    (* ---------------------------------------------------------------- *)
    let tb = p.timer_bits in
    let st_reg = wire tb in
    let remb = Int.min (Isa.to_bits p) tb in
    let rem_reg = wire remb in
    let t_first = act &: is_timed in
    let st_now = mux2 (t_first &: ~:cont) (one tb) (st_reg +:. 1) in
    st_reg <== rg st_now;
    let rem_now = mux2 t_first (sel_bottom to_f remb -:. 1) (rem_reg -:. 1) in
    rem_reg <== rg rem_now;
    let clip v = if width v > tb then mux2 (drop_bottom v tb <>:. 0) (ones tb) (sel_bottom v tb) else uresize v tb in
    let len_reg = mux2 t_two (port_a1 @: port_a) (uresize port_a 32) in
    let tmo0 = ~:ts &: (to_f <>:. 0) &: (rem_now ==:. 0) in
    let tmo1 = ts &: (st_now >=: clip len_reg) &: (st_now >=: clip t_floor) in
    let c_prev = rg cond_c in
    let chit = timed_act &: mux2 (t_first &: ~:cont) cond_c c_prev in
    let tmo = timed_act &: (tmo0 |: tmo1) in
    let t_end = chit |: tmo in
    (* ---------------------------------------------------------------- *)
    (* Next PC                                                           *)
    (* ---------------------------------------------------------------- *)
    let push = act &: is_item &: quiet in
    let rw_done = rw_last &: quiet in
    let advance = (rw_done &: ~:nx_end) |: push |: (t_end &: quiet) in
    let end_word = (act &: pure_end) |: (live &: endw &: bu.released) in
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
        [ (* idle, PC holds; the start loads the entry *)
          { With_valid.valid = idle &: host_start; value = (match entries with [ e ] -> e | _ -> mux start_k entries) }
        ; { valid = on_now; value = on_target }
        ; { valid = event_now; value = bu.vector }
        ; { valid = advance; value = target }
        ]
        ~default:pc
    in
    let issue = cut |: event_now |: advance in
    pc <== rg next_pc;
    lr <== rg ~enable:(advance &: nx_is Call) pc1;
    (* cleared at X too, so an idle core's k is 0 whenever the host starts it *)
    k <== rg (mux2 (issue |: ~:live |: x) (zero 3) (mux2 (acting &: (k <>:. 7)) (k +:. 1) k));
    endw <== rg (live &: ~:x &: quiet &: (endw |: (rw_done &: nx_end)));
    xs <== rg stop_now;
    running <== rg (mux2 running ~:x host_start);
    cur_set <== rg (mux2 x (zero mb) (mux2 mid_now mid cur_set));
    bf <== rg (mux2 x (zero p.on_entries) (armed &: on_v));
    on_pend <== rg (mux2 (live &: ~:cut &: ~:x) on_hit (zero p.on_entries));
    stop_pend <== rg (live &: stop_req &: ~:x);
    hs_wait <== rg (live &: quiet &: ~:x &: (hs_wait |: (push &: rf_ "hs" (Item_kind 0))) &: ~:(bu.hs_done));
    cut_first <== rg (~:x &: (on_now |: (cut_first &: live &: ~:act &: ~:pop0 &: ~:issue)));
    popst
    <== rg
          (mux2
             (issue |: ~:live |: x)
             (zero 2)
             (mux2 pop_e (of_int ~width:2 3)
                (mux2 pop_s (of_int ~width:2 2)
                   (mux2 pop_timed (of_int ~width:2 1) (mux2 (popst ==:. 3) (zero 2) popst)))));
    (* status: bit 0 busy, 1 done, 2 failed, 3 stopped; the error index *)
    let fails = nx_is Fail in
    let why =
      rg ~enable:(stop_now |: (end_word &: quiet) |: host_start)
        (mux2 host_start (zero 3)
           (mux2 stop_now (of_int ~width:3 4) (mux2 fails (of_int ~width:3 2) (of_int ~width:3 1))))
    in
    let err = rg ~enable:((end_word &: quiet &: fails) |: host_start) (mux2 host_start (zero 8) (uresize t_field 8)) in
    let status = mux2 running (zero 3) why @: running in
    (* ---------------------------------------------------------------- *)
    (* EC: 1 at E+1 of every timed step and in X0, then +1, saturating   *)
    (* ---------------------------------------------------------------- *)
    let eb = p.elapsed_bits in
    let ec_reg = wire eb in
    let mark = rg (host_start |: pop_e |: (cut &: timed_c) |: event_now |: (live &: bu.e)) in
    let was_tend = rg (live &: t_end) in
    let ec_restart = mark |: (was_tend &: ~:cont) in
    let ec = mux2 ec_restart (one eb) (mux2 (ec_reg ==: ones eb) ec_reg (ec_reg +:. 1)) in
    ec_reg <== rg ec;
    let e_idx = tfield "e" in
    let ew = tfield "ew" in
    let e_store = t_end &: ~:cut &: (e_idx <>:. zero_idx) in
    let e_pair = ew >=:. 16 in
    let cap = concat_lsb (List.init eb ~f:(fun j -> ew >=:. j)) in
    let e_val = uresize (mux2 ((ec &: ~:cap) <>:. 0) cap ec) 32 in
    (* ---------------------------------------------------------------- *)
    (* Writes: the W port (core, else bit unit), the host, specials      *)
    (* ---------------------------------------------------------------- *)
    let core_w = (alu_we &: (d_idx <:. p.rf_words)) |: e_store in
    let w_en = core_w |: (bu.rf_we &: running) in
    let w_addr = mux2 core_w (mux2 is_timed e_idx d_idx) bu.rf_waddr in
    let w_lo = mux2 core_w (mux2 is_timed (sel_bottom e_val 16) dval) bu.rf_wdata in
    let w_pair = core_w &: is_timed &: e_pair in
    let w_odd = mux2 w_pair (select e_val 31 16) w_lo in
    let rf_r = Map.find p "rf" in
    let host_byte = bus.wdata @: bus.wdata in
    let bus_even = mux2 idle host_byte w_lo in
    let bus_odd = mux2 idle host_byte w_odd in
    (* r in [tag_lo, tag_lo + tag_n): constant compares for the RF words *)
    let tag_end = uresize bu.tag_lo (rb + 1) +: uresize bu.tag_n (rb + 1) in
    let tag_hit r = (uresize r (rb + 1) >=: uresize bu.tag_lo (rb + 1)) &: (uresize r (rb + 1) <: tag_end) in
    (* the host's RF bytes: offset, word decode *)
    let rf_off = bus.addr -:. (C.base + rf_r.at) in
    let rf_hit = (bus.addr >=:. C.base + rf_r.at) &: (rf_off <:. 2 * p.rf_words) in
    let h_rf = bus.write &: idle &: rf_hit in
    let h_word = select rf_off rb 1 in
    let h_dec = binary_to_onehot h_word in
    let w_dec = binary_to_onehot w_addr in
    let rf_even = Storage.bank ?kind:rf_storage ~clock:i.clock bus_even
    and rf_odd = Storage.bank ?kind:rf_storage ~clock:i.clock bus_odd in
    List.iteri rf ~f:(fun idx r ->
      let we = (w_en &: bit w_dec idx) |: (if idx % 2 = 1 then w_pair &: bit w_dec (idx - 1) else gnd) in
      let h b = h_rf &: (lsb rf_off ==:. b) &: bit h_dec idx in
      let lo_en = we |: h 0
      and hi_en = we |: h 1 in
      let d = if idx % 2 = 1 then rf_odd else rf_even in
      let lo = named "rf" (Storage.word d ~enable:lo_en (fun d -> sel_bottom d 8)) in
      let hi = named "rf" (Storage.word d ~enable:hi_en (fun d -> sel_top d 8)) in
      r <== hi @: lo;
      let tag = List.nth_exn tags idx in
      let set = bu.tag &: running &: tag_hit (of_int ~width:rb idx) in
      tag <== rg (~:(lo_en |: hi_en) &: (set |: tag)));
    (* PR *)
    let pr_we = exec &: (is_sel |: (writes_d &: (d_idx ==:. pr_idx))) in
    pr <== rg ~enable:pr_we (mux2 is_sel (port_a ^: repeat sel_inv 16) dval &: mux2 is_sel mask (ones 16));
    (* CP: loads RF[SRC] as its copy entry is written (port B, idle), then
       follows writes to that word (the W port, a host byte, a tag) *)
    List.iteri cp ~f:(fun c v ->
      let load = hw (copy_r.at + (c * copy_r.stride)) in
      let src = uresize (named "cfgcopy" (cfg_word ~enable:load (fun d -> select d (Isa.clog2 p.rf_words) 1))) rb in
      let core = (w_en &: (w_addr ==: src)) |: (w_pair &: lsb src &: (w_addr ==: (src &: ~:(one rb)))) in
      let host b = h_rf &: (lsb rf_off ==:. b) &: (h_word ==: src) in
      let lo_en = core |: host 0
      and hi_en = core |: host 1 in
      let tg = bu.tag &: running &: tag_hit src in
      let d = mux2 (lsb src) bus_odd bus_even in
      (* as the RF: a write beats a tag *)
      let byte en sel_d n =
        named "cp" (rg ~enable:(en |: tg |: load) (mux2 load (sel_d port_b n) (mux2 en (sel_d d n) (zero 8))))
      in
      let lo = byte lo_en sel_bottom 8 in
      let hi = byte hi_en sel_top 8 in
      v <== hi @: lo);
    (* flags *)
    let fl_r = Map.find p "fl" in
    let f_dec = binary_to_onehot f_idx
    and b0_dec = binary_to_onehot bu.fl0_waddr
    and b1_dec = binary_to_onehot bu.fl1_waddr in
    let host_fl b = hw (fl_r.at + b) in
    let fl =
      List.init p.flags ~f:(fun j ->
        let cw = fl_core_we &: bit f_dec j in
        let b0 = bu.fl0_we &: running &: bit b0_dec j in
        let b1 = bu.fl1_we &: running &: bit b1_dec j in
        let h = host_fl (j / 8) in
        let v = mux2 cw f_val (mux2 b0 bu.fl0_wdata (mux2 b1 bu.fl1_wdata (bit bus.wdata (j % 8)))) in
        rg ~enable:(cw |: b0 |: b1 |: h) v)
    in
    flags <== concat_lsb fl;
    (* stables' restart: a flag of the input (or of its slot's, or of its
       lower stable's) written in this cycle, by index compares against
       FL's write ports *)
    let fpick idx =
      let same ~we a = we &: (idx ==: uresize a sb) in
      (idx <:. p.flags)
      &: (same ~we:fl_core_we f_idx
          |: same ~we:(bu.fl0_we &: running) bu.fl0_waddr
          |: same ~we:(bu.fl1_we &: running) bu.fl1_waddr
          |: pick (concat_lsb (List.init ((p.flags + 7) / 8) ~f:host_fl)) (drop_bottom idx 3))
    in
    let slot_touched = concat_lsb (List.map slot_cfg ~f:(fun (ins, _) -> reduce ~f:( |: ) (List.map ins ~f:fpick))) in
    ignore
      (List.foldi (List.zip_exn touched stable_ins) ~init:[] ~f:(fun j acc (t, (src, _, _)) ->
         let now = fpick src |: (in_range src slot0 p.slots &: mux (rel src slot0 p.slots) (bits_lsb slot_touched)) in
         let now = if j = 0 then now else now |: (in_range src stable0 j &: mux (rel src stable0 j) (List.rev acc)) in
         t <== rg now;
         now :: acc)
       : Signal.t list);
    (* CY, CS, ACC *)
    cy <== rg ~enable:(exec &: is_op op_add) (msb sum);
    cs <== rg ~enable:(exec &: is_cmp) cs_new;
    acc <== rg ~enable:alu_we dval;
    (* ---------------------------------------------------------------- *)
    (* Drives                                                            *)
    (* ---------------------------------------------------------------- *)
    let commit = live &: ~:x &: ((act &: ((is_timed &: ~:cont) |: is_start |: cut_first)) |: pop_s) in
    let drv = exec &: is_op op_drv in
    let drv_pin = rf_ "pin" (Run_op op_drv) in
    let drv_level = rf_ "level" (Run_op op_drv) in
    let pd_v = wire p.pins in
    let pd_l = List.init p.pins ~f:(fun n -> rg ~enable:(drv &: (drv_pin ==:. n)) drv_level) in
    let pd_set = mux2 drv (uresize (binary_to_onehot drv_pin) p.pins) (zero p.pins) in
    pd_v <== rg (mux2 (commit |: x) (zero p.pins) pd_v |: pd_set);
    let pin_cfg = List.init p.pins ~f:(fun n -> cfg "pin" ~e:n ~lo:0 2, cfg "pin" ~e:n ~lo:2 1) in
    let held_v = wire p.pins
    and held_e = wire p.pins in
    let resting = idle |: x in
    let cur =
      List.init p.pins ~f:(fun n ->
        let rest, _ = List.nth_exn pin_cfg n in
        let l = List.nth_exn pd_l n in
        let take = commit &: bit pd_v n in
        let rel = bit bu.pin_rel n in
        ( mux2 resting (rest ==:. 1) (mux2 take (l ==:. 1) (mux2 rel (bit bu.pin_value n) (bit held_v n)))
        , mux2 resting (rest <=:. 1) (mux2 take (l <=:. 1) (mux2 rel (bit bu.pin_enable n) (bit held_e n))) ))
    in
    let cur_v = concat_lsb (List.map cur ~f:fst)
    and cur_e = concat_lsb (List.map cur ~f:snd) in
    held_v <== rg cur_v;
    held_e <== rg cur_e;
    let own = bu.pin_own &: ~:(repeat resting p.pins) in
    let out_v = own &: bu.pin_value |: (~:own &: cur_v) in
    let od = concat_lsb (List.map pin_cfg ~f:snd) in
    let out_e = (own &: bu.pin_enable |: (~:own &: cur_e)) &: ~:(od &: out_v) in
    (* ---------------------------------------------------------------- *)
    (* Channels                                                          *)
    (* ---------------------------------------------------------------- *)
    let is_push = is_op op_push in
    let j = field ~shapes:(runs [ op_pop; op_push ] @ imms [ op_push ]) "j" in
    let push_last = field ~shapes:(runs [ op_push ] @ imms [ op_push ]) "last" in
    let push_f name = rf_ name (Run_op op_push) in
    let push_inv = push_f "inv" in
    let push_data =
      mux2 is_imm imm
        (mux2 (push_f "fl")
           (uresize (pick flags (sel_bottom (push_f "a") fb) ^: push_inv) 16)
           (port_a ^: repeat push_inv 16))
    in
    let chan_r = Map.find p "chan" in
    let status_bits set n =
      concat_lsb
        (List.init p.channels ~f:(fun c ->
           let clr = hwa (chan_r.at + c) &: bit bus.wdata n in
           reg_fb spec ~width:1 ~f:(fun s -> bit set c |: (s &: ~:clr))))
    in
    let ovf = status_bits i.chan_ovf 0
    and unf = status_bits i.chan_unf 1 in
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
      let wv = read h_word in
      mux2 (lsb rf_off) (sel_top wv 8) (sel_bottom wv 8)
    in
    let rdata =
      reduce ~f:( |: ) (mux2 rf_hit rf_byte (zero 8) :: List.map small ~f:(fun (off, v) -> mux2 (at off) v (zero 8)))
    in
    let o =
      { O.bus = { rdata = rg rdata }
      ; pin_value = out_v
      ; pin_enable = out_e
      ; chan_ch = ch
      ; chan_j = j
      ; chan_remove = exec &: is_pop &: rf_ "last" (Run_op op_pop)
      ; chan_push = exec &: is_push
      ; chan_push_data = push_data
      ; chan_push_last = push_last
      ; busy = running
      ; bit =
          { word
          ; pc
          ; push = act &: is_item &: ~:cut
          ; finish = live &: first &: s1_kind
          ; s2
          ; cut
          ; stop = xs |: (end_word &: ~:cut) (* X, read without the event (an end and an event never meet) *)
          ; rf_a = port_a1 @: port_a
          ; rf_b = port_b
          ; flags
          ; sources = vec
          ; cp
          ; drive_value = held_v
          ; drive_enable = held_e
          ; step = live &: ~:x &: ((act &: is_timed &: ~:cont) |: pop_s)
          ; pd_commit = concat_lsb (List.init p.pins ~f:(fun n -> commit &: bit pd_v n))
          ; pin_od = od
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
      ; s1_ok
      ; reached = live &: (s1_ok |: ~:s1_kind)
      ; act
      ; acting
      ; endw
      ; run = run_c
      ; timed = timed_c
      ; cuttable
      ; stop_req
      ; on_hit
      ; on_fire = fire
      ; on_v
      ; stop_now
      ; on_now
      ; cut
      ; on_targets = List.map on_cfg ~f:snd
      ; event_now
      ; t_end
      ; chit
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
      ; cut_first
      ; popst
      ; pop_s
      ; pop_e
      ; mid_now
      ; armed
      ; armed_before
      ; bf
      ; e_store
      ; s2
      ; hs_wait
      ; set_no = cur_set
      } )
  ;;

  let create_with_sram ?storage ?rf_storage ram i = fst (create_with_monitor ?storage ?rf_storage ram i)
  let create i = create_with_sram Prog_store.model i
end
