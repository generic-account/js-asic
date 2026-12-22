(* The engine's control core, built to the specification in isa.ml's top
   comment (sections 1-7) for one [Isa.params]; every field position comes
   from [Isa.layout]. The bit unit is outside, behind [Bit_port]; the host
   FIFOs are outside, behind the channel port below.

   Choices the spec leaves open (or where it is read one way):
   - Register file: flops, not latches. 16-bit words, 2 read ports (A, B),
     1 write port, plus the host's read and byte writes, and a zero tag
     per word (set by the bit unit's tag range, cleared by any write;
     every read of a tagged word gives 0, the host's too). Flops keep one
     clock, a synchronous clear, Cyclesim and SBY as they are; latches
     would save about half the RF area but need a clock-gated write
     strobe, latch timing in OpenROAD and a second formal clock.
   - A word is re-read every cycle: the program store's address is the
     next PC, which is the PC itself while the word stays (stall, DL,
     TIMED); so no 64-bit word register.
   - The op of a RUN/IMM word executes in its first acting cycle even if
     that cycle is cut (a run is cut only at its last word's last cycle,
     so the run is whole); a cut or an event stops an ITEM's push and a
     TIMED's ~elapsed store.
   - POP with WAIT: if CH holds a whole word as the POP first may act, it
     executes then (no wait, a run cycle); else it is a wait: E = the
     first later cycle CH holds one, the POP executes at E+1.
   - S2 and the drive commit belong to the first word of a timed step:
     a TIMED (not CONT), any START ITEM, a POP that waits, an ~on target.
     A START that continues the grid commits at once (no S2: the bit
     unit keeps its lines). The end does not wait for S2: in X the
     pending drives are dropped, as every pin rests then anyway.
   - CY is bit 16 of the 16-bit sum (W only masks D). FSH masks the
     shifted piece: D := ACC | ((B:A) >> K & W) (C precedence). SEL with
     D = PR: PR := A wins. CMP, PUSH: B / the entry is the imm for IMM.
   - Stables: count the cycles their condition has held, restart on any
     write to a flag the condition watches (directly or through a slot's
     inputs); a stable reads cnt >= SL, so it sees its condition with one
     cycle's delay. A slot's input that names a slot reads 0. Slot LUT
     index: in0 + 2 in1 + 4 in2 + 8 in3.
   - A TIMED length L wider than timer_bits saturates.
   - EC := 1 after a timed step's last cycle: a TIMED's E, a transfer's
     E (the bit unit's [ended]), a POP wait's E, a cut or an event in a
     timed step; not after a TIMED's timeout into a CONT word (seen as
     that word issues). A transfer is "active" from a START's push until
     [ended] (or a cut, an event, the end), queued STARTs included.
   - The program store is write-only for the host (no read-back).
   - PUSH, J = 0 without room for a whole word: the word's entries are
     not pushed, up to and including its LAST, and [chan_overflow]
     strobes once.

   Channel port (one access per cycle; CH from the word's ch field):
     chan_ch, chan_j   the channel and entry a POP or PUSH addresses
     chan_entry        entry J of CH's oldest whole word, in the same cycle
     chan_remove       POP LAST: remove that word
     chan_push(_data, _last)   PUSH an entry (LAST: the word is complete)
     chan_overflow     a PUSH word dropped (J = 0, no room)
     chan_has          per channel: has_data / has_room, 1 whole word
     chan_words        per channel: whole words held (Has_thr)

   Host registers (byte offsets from [base], little endian; writes only
   while idle, but stop; reads at any time, no side effect; see Reg_bus):
     0x00       W: start transaction k = wdata (k < transactions);
                R: status: bit 0 busy, 1 done, 2 failed, 3 stopped
     0x01       W: stop (while busy); R: error code (FAIL's T[7:0])
     0x02 0x03  program load address
     0x04..0x0b program word bytes 0..7: writing 0x0b stores the word at
                the address and increments it (bytes 0..6: write-only)
     0x10 + 2k  entry[k]
     0x20 + 4e  ~on entry e: +0 condition (INV:SRC), +2 +3 target
     0x40 + 8s  slot s: +0..+3 inputs (source indices), +4 +5 LUT16
     0x80 + 2r  register r (any register index; ZERO reads 0)
     0x100 + b  flags 8b .. 8b+7
     0x110 + 8i stable i: +0 condition, +4..+7 SL
     0x150 + 2c THR[c]
     0x160 + n  rest level of pin n: bit 0 value, bit 1 enable *)
open! Base
open Hardcaml
open Signal

module type Config = sig
  val p : Isa.params
  val base : int
end

let size = 0x180

module Make (C : Config) = struct
  let p = C.p

  let () =
    Isa.check_params p;
    let limit what n max = if n > max then raise_s [%message "Core: limit" what (n : int) (max : int)] in
    limit "reg_bits" p.reg_bits 6;
    limit "transactions" p.transactions 8;
    limit "on_entries" p.on_entries 8;
    limit "slots" p.slots 8;
    limit "stables" p.stables 8;
    limit "channels" p.channels 8;
    limit "flags" p.flags 64;
    limit "pins" p.pins 32;
    limit "pc_bits" p.pc_bits 16;
    limit "cond_bits" (Isa.cond_bits p) 8;
    limit "stable_bits" p.stable_bits 32;
    limit "timer_bits" p.timer_bits 32;
    limit "elapsed_bits" p.elapsed_bits 32
  ;;

  module Port = Bit_port.Make (struct
      let p = p
    end)

  let rb = p.reg_bits
  let pcb = p.pc_bits
  let sb = Isa.src_bits p
  let cb = Isa.cond_bits p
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
      ; chan_entry : 'a [@bits 16]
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
      ; chan_j : 'a [@bits 3]
      ; chan_remove : 'a
      ; chan_push : 'a
      ; chan_push_data : 'a [@bits 16]
      ; chan_push_last : 'a
      ; chan_overflow : 'a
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
    ; live : Signal.t (* a word is current and may act *)
    ; acting : Signal.t (* ... and acts (not stalled) *)
    ; first : Signal.t (* the word has not acted yet *)
    ; run : Signal.t (* a run cycle *)
    ; timed : Signal.t (* a timed-step cycle *)
    ; cuttable : Signal.t
    ; stop_req : Signal.t
    ; on_hit : Signal.t (* fired or pending ~on entries *)
    ; stop_now : Signal.t (* #1 *)
    ; on_now : Signal.t (* #2 *)
    ; cut : Signal.t (* #1 or #2 *)
    ; on_target : Signal.t
    ; on_targets : Signal.t list (* entry e's target *)
    ; event_now : Signal.t (* #3 *)
    ; advance : Signal.t (* #4/#5: the word ends by NX or timeout *)
    ; next_pc : Signal.t
    ; lr : Signal.t
    ; exec : Signal.t (* a RUN/IMM op executes *)
    ; rw_last : Signal.t (* a RUN/IMM word's last cycle *)
    ; k : Signal.t (* cycles the current word has acted, saturating at 7 *)
    ; commit : Signal.t (* pending drives commit *)
    ; drive_value : Signal.t (* the core's drives, before the bit unit's *)
    ; drive_enable : Signal.t
    ; ec : Signal.t
    }

  let create_with_monitor ram (i : _ I.t) =
    let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
    let rg ?enable d = reg spec ?enable d in
    let bu = i.bit in
    let bus = i.bus in
    (* ---------------------------------------------------------------- *)
    (* Host bus                                                          *)
    (* ---------------------------------------------------------------- *)
    let running = wire 1 in
    let idle = ~:running in
    let at k = bus.addr ==:. C.base + k in
    let hw k = bus.write &: at k &: idle in
    let readable = ref [] in
    let expose off v = readable := (off, v) :: !readable in
    (* A host-written register of [width] bits at byte [off], while idle. *)
    let host_bytes off width cur =
      let n = (width + 7) / 8 in
      let byte b =
        let lo = 8 * b in
        let hi = Int.min (width - 1) (lo + 7) in
        mux2 (hw (off + b)) (uresize bus.wdata (hi - lo + 1)) (select cur hi lo)
      in
      reduce ~f:( |: ) (List.init n ~f:(fun b -> hw (off + b))), concat_lsb (List.init n ~f:byte)
    in
    let cfg off width =
      let r = wire width in
      let w, v = host_bytes off width r in
      r <== rg ~enable:w v;
      expose off r;
      r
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
    let am_field = head "am" in
    let ai = head "ai" in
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
    let kind = fsel (Isa.field p (Item_kind 0) "kind") in
    let is_shape : Isa.shape -> Signal.t = function
      | Run_op o -> is_run &: (op ==:. o)
      | Imm_op o -> is_imm &: (op ==:. o)
      | Timed_word -> is_timed
      | Item_kind k -> is_item &: (kind ==:. k)
    in
    (* An op of RUN, or of IMM if IMM has it. *)
    let is_op o =
      if List.mem Isa.imm_ops o ~equal:Int.equal
      then is_shape (Run_op o) |: is_shape (Imm_op o)
      else is_shape (Run_op o)
    in
    (* Field [name] of whichever of [shapes] the word is (0 for others). *)
    let field ?(shapes = Isa.all_shapes) name =
      let cases =
        List.filter_map shapes ~f:(fun s ->
          List.find (Isa.layout p s) ~f:(fun (f : Isa.field) -> String.equal f.name name)
          |> Option.map ~f:(fun f -> s, f))
      in
      if List.is_empty cases then raise_s [%message "Core: no field" name];
      let width = List.fold cases ~init:0 ~f:(fun w (_, (f : Isa.field)) -> Int.max w f.width) in
      let places =
        List.dedup_and_sort
          (List.map cases ~f:(fun (_, (f : Isa.field)) -> f.lo, f.width))
          ~compare:[%compare: int * int]
      in
      List.map places ~f:(fun (lo, w) ->
        let here =
          List.filter_map cases ~f:(fun (s, (f : Isa.field)) ->
            Option.some_if (f.lo = lo && f.width = w) (is_shape s))
        in
        mux2 (reduce ~f:( |: ) here) (uresize (select word (lo + w - 1) lo) width) (zero width))
      |> reduce ~f:( |: )
    in
    let run_shapes ops = List.map ops ~f:(fun o -> Isa.Run_op o) in
    let imm_shapes ops = List.map ops ~f:(fun o -> Isa.Imm_op o) in
    let has_name l name = List.exists l ~f:(fun (n, _, _) -> String.equal n name) in
    (* A common body field (section 2): by format, whatever the op or kind. *)
    let common name =
      let formats = [ is_run, Isa.Run_op 0; is_imm, Imm_op 1; is_item, Item_kind 0 ] in
      List.filter_map formats ~f:(fun (m, s) ->
        if has_name (Isa.common_spec p s) name then Some (m, fsel (Isa.field p s name)) else None)
      |> List.map ~f:(fun (m, v) -> mux2 m v (zero (width v)))
      |> reduce ~f:( |: )
    in
    let inf = common "inf" in
    let dl = common "dl" in
    let rw = is_run |: is_imm in
    let pure_end = is_run &: (op ==:. 0) &: (dl ==:. 0) &: ~:inf &: (nx >=:. 6) in
    (* ---------------------------------------------------------------- *)
    (* Condition unit                                                    *)
    (* ---------------------------------------------------------------- *)
    let flags = wire p.flags in
    let stable_out = wire p.stables in
    let thr = List.init p.channels ~f:(fun c -> c, wire 16) in
    let prev_level = rg i.pin_level in
    let rises = i.pin_level &: ~:prev_level in
    let falls = ~:(i.pin_level) &: prev_level in
    let has_thr =
      concat_lsb
        (List.map thr ~f:(fun (c, t) -> List.nth_exn i.chan_words c >=: t))
    in
    let base_of s = Isa.source_index p s in
    (* the sources in Isa.groups order, slots given *)
    let sources slots =
      let parts =
        [ base_of (Flag 0), flags
        ; base_of (Level 0), i.pin_level
        ; base_of (Rises 0), rises
        ; base_of (Falls 0), falls
        ; base_of (Slot 0), slots
        ; base_of (Stable 0), stable_out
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
    (* Bit [idx] of [vec]; 0 past its end. *)
    let pick vec idx =
      let n = 1 lsl width idx in
      let l = bits_lsb vec in
      mux idx (if List.length l >= n then List.take l n else l @ [ gnd ])
    in
    let cond_of vec c = pick vec (sel_bottom c sb) ^: msb c in
    let no_slots = sources (zero p.slots) in
    let slot_cfg =
      List.init p.slots ~f:(fun s ->
        let ins = List.init 4 ~f:(fun j -> cfg (0x40 + (8 * s) + j) sb) in
        let lut = cfg (0x40 + (8 * s) + 4) 16 in
        ins, lut)
    in
    let slots =
      concat_lsb
        (List.map slot_cfg ~f:(fun (ins, lut) ->
           let idx = concat_lsb (List.map ins ~f:(fun s -> pick no_slots s)) in
           pick lut idx))
    in
    let vec = sources slots in
    (* ---------------------------------------------------------------- *)
    (* State                                                             *)
    (* ---------------------------------------------------------------- *)
    let xp = wire 1 in
    (* the end comes next cycle *)
    let pc = wire pcb in
    let lr = wire pcb in
    let k = wire 3 in
    let timer = wire p.timer_bits in
    let am_reg = wire p.on_entries in
    let on_prev = wire p.on_entries in
    let on_pend = wire p.on_entries in
    let stop_pend = wire 1 in
    let hs_wait = wire 1 in
    let xfer = wire 1 in
    let waited5 = wire 1 in
    let seen5 = wire 1 in
    let cut_first = wire 1 in
    let endp = wire 1 in
    let ec_reg = wire p.elapsed_bits in
    let pd_v = wire p.pins in
    let pd_l = List.init p.pins ~f:(fun _ -> wire 2) in
    let cy = wire 1 in
    let cs = wire 1 in
    let acc = wire 16 in
    let first = k ==:. 0 in
    let live = running &: ~:xp in
    (* ---------------------------------------------------------------- *)
    (* Stalls                                                            *)
    (* ---------------------------------------------------------------- *)
    let st = common "st" in
    let start = is_item &: (st <>:. 0) in
    let fresh_start = start &: ~:(bu.continues) in
    let cont = field ~shapes:[ Timed_word ] "cont" in
    let is_pop = is_shape (Run_op 11) in
    let pop_wait = field ~shapes:[ Run_op 11 ] "wait" in
    let ch = field ~shapes:(run_shapes [ 11; 12 ] @ imm_shapes [ 12 ]) "ch" in
    let has_ch = pick i.chan_has ch in
    let pop_waits = is_pop &: pop_wait &: (waited5 |: ~:has_ch) in
    let s1_kind = (rw &: ~:inf) |: is_timed |: fresh_start in
    let stall1 = xfer &: s1_kind in
    let want = (is_timed &: ~:cont) |: start |: pop_waits |: cut_first in
    let pd_any = pd_v <>:. 0 in
    let commit_ok = bu.released |: (start &: bu.continues) in
    let stall2 = pd_any &: want &: ~:commit_ok in
    let stall3 = is_item &: ~:(bu.room) in
    let stall5 = pop_waits &: ~:seen5 in
    let stalled = live &: first &: (stall1 |: stall2 |: stall3 |: hs_wait |: stall5) in
    let acting = live &: ~:stalled in
    let commit = live &: first &: pd_any &: want &: commit_ok &: ~:stall1 in
    let pure_act = acting &: pure_end in
    let run_c = acting &: rw &: ~:inf &: ~:pure_end in
    let timed_c = live &: ~:run_c &: ~:pure_act in
    let exec = acting &: rw &: first &: ~:pure_end in
    let rw_last = acting &: rw &: (k ==: dl) &: ~:pure_end in
    (* ---------------------------------------------------------------- *)
    (* Register file and special registers: read ports                   *)
    (* ---------------------------------------------------------------- *)
    let rf = List.init p.rf_words ~f:(fun _ -> wire 16) in
    let tags = List.init p.rf_words ~f:(fun _ -> wire 1) in
    let pr = wire 16 in
    let elv = List.init 2 ~f:(fun _ -> wire 16) in
    let crcv = List.init 2 ~f:(fun _ -> wire 16) in
    let reg_value idx_const =
      if idx_const < p.rf_words
      then mux2 (List.nth_exn tags idx_const) (zero 16) (List.nth_exn rf idx_const)
      else if idx_const = ridx Pr
      then pr
      else if idx_const = ridx (Elv 0)
      then List.nth_exn elv 0
      else if idx_const = ridx (Elv 1)
      then List.nth_exn elv 1
      else if idx_const = ridx (Crcv 0)
      then List.nth_exn crcv 0
      else if idx_const = ridx (Crcv 1)
      then List.nth_exn crcv 1
      else zero 16
    in
    let values = List.init (1 lsl rb) ~f:reg_value in
    let read idx = mux idx values in
    List.iteri values ~f:(fun r v -> if r <> zero_idx then expose (0x80 + (2 * r)) v);
    (* TIMED length operands: R (A) and R+1 (B) *)
    let to_field = field ~shapes:[ Timed_word ] "to" in
    let ts = field ~shapes:[ Timed_word ] "ts" in
    let t_r = sel_bottom to_field rb in
    let t_two = bit to_field rb in
    let t_floor = drop_bottom to_field (rb + 1) in
    let a_shapes = List.filter Isa.all_shapes ~f:(fun s ->
      match s with
      | Run_op _ | Imm_op _ -> List.exists (Isa.layout p s) ~f:(fun f -> String.equal f.name "a")
      | _ -> false)
    in
    let b_shapes = List.filter Isa.all_shapes ~f:(fun s ->
      match s with
      | Run_op _ -> List.exists (Isa.layout p s) ~f:(fun f -> String.equal f.name "b")
      | _ -> false)
    in
    let in_shapes l = reduce ~f:( |: ) (List.map l ~f:is_shape) in
    let core_a = mux2 is_timed t_r (mux2 (in_shapes a_shapes) (field ~shapes:a_shapes "a") (of_int ~width:rb zero_idx)) in
    let core_b =
      mux2
        is_timed
        (mux2 t_two (t_r +:. 1) (of_int ~width:rb zero_idx))
        (mux2 (in_shapes b_shapes) (field ~shapes:b_shapes "b") (of_int ~width:rb zero_idx))
    in
    let t_first = acting &: is_timed &: first in
    let core_uses = exec |: t_first in
    let port_a = read (mux2 core_uses core_a bu.rf_a_addr) in
    let port_b = read (mux2 core_uses core_b bu.rf_b_addr) in
    (* ---------------------------------------------------------------- *)
    (* ALU                                                               *)
    (* ---------------------------------------------------------------- *)
    let a = port_a in
    let imm = field ~shapes:(imm_shapes Isa.imm_ops) "imm" in
    let bv = mux2 is_imm imm port_b in
    let w_shapes = List.filter Isa.all_shapes ~f:(fun s ->
      List.exists (Isa.layout p s) ~f:(fun f -> String.equal f.name "w"))
    in
    let w = field ~shapes:w_shapes "w" in
    let mask = mux2 (w ==:. 0) (ones 16) (log_shift srl (ones 16) (of_int ~width:5 16 -: uresize w 5)) in
    (* ADD *)
    let add_shapes = [ Isa.Run_op 1; Imm_op 1 ] in
    let inv_a = field ~shapes:add_shapes "inv_a" in
    let inv_b = field ~shapes:add_shapes "inv_b" in
    let cin = mux (field ~shapes:add_shapes "cin") [ gnd; vdd; cy; gnd ] in
    let sum = ue (mux2 inv_a ~:a a) +: ue (mux2 inv_b ~:bv bv) +: uresize cin 17 in
    let add_d = sel_bottom sum 16 &: mask in
    (* LOGIC: result bit = LUT bit 2a+b *)
    let lut4 = field ~shapes:[ Run_op 2; Imm_op 2 ] "lut" in
    let lutb n = repeat (bit lut4 n) 16 in
    let logic_d =
      (lutb 0 &: ~:a &: ~:bv) |: (lutb 1 &: ~:a &: bv) |: (lutb 2 &: a &: ~:bv) |: (lutb 3 &: a &: bv)
      &: mask
    in
    (* FSH *)
    let fsh_k = field ~shapes:[ Run_op 4 ] "k" in
    let accum = field ~shapes:[ Run_op 4 ] "accum" in
    let fsh_d =
      mux2 accum acc (zero 16) |: (sel_bottom (log_shift srl (port_b @: a) fsh_k) 16 &: mask)
    in
    (* FSHP *)
    let left = field ~shapes:[ Run_op 5 ] "left" in
    let byb = field ~shapes:[ Run_op 5 ] "byb" in
    let q = bit pr 4 in
    let s = sel_bottom pr 4 in
    let b = port_b in
    let right32 = mux2 q (zero 16 @: b) (b @: a) in
    let left32 = mux2 q (b @: zero 16) (a @: b) in
    let by_pr = mux2 left (sel_top (log_shift sll left32 s) 16) (sel_bottom (log_shift srl right32 s) 16) in
    let sb4 = sel_bottom b 4 in
    let by_b = mux2 left (log_shift sll a sb4) (log_shift srl a sb4) in
    let fshp_d = mux2 byb by_b by_pr &: mask in
    (* MUX and BSET: a source, or PR >= K *)
    let vsel = field ~shapes:[ Run_op 6; Imm_op 6 ] "sel" |: field ~shapes:[ Run_op 7 ] "v" in
    let vsrc = pick vec (sel_bottom vsel sb) in
    let mux_sel = mux2 (msb vsel) (pr >=: uresize (sel_bottom vsel sb) 16) vsrc in
    let mux_d = mux2 is_imm (mux2 mux_sel imm a) (mux2 mux_sel a b) in
    let bk = field ~shapes:[ Run_op 7; Run_op 8 ] "k" in
    let onehot = binary_to_onehot bk in
    let bset_d = a &: ~:onehot |: (onehot &: repeat (vsrc ^: msb vsel) 16) in
    let btst_f = pick a bk in
    (* SEL *)
    let sel_d = bv in
    (* POP *)
    let pop_k = field ~shapes:[ Run_op 11 ] "k" in
    let pop_fl = field ~shapes:[ Run_op 11 ] "fl" in
    let pop_d = log_shift srl i.chan_entry pop_k &: mask in
    let pop_f = pick i.chan_entry pop_k in
    (* CMP, lowest word first *)
    let cmp_shapes = [ Isa.Run_op 3; Imm_op 3 ] in
    let ckind = field ~shapes:cmp_shapes "kind" in
    let chain = field ~shapes:cmp_shapes "chain" in
    let eq = a ==: bv in
    let cs_new =
      mux
        (srl ckind 1)
        [ mux2 chain cs vdd &: eq
        ; a <: bv |: (eq &: chain &: cs)
        ; a >: bv |: (eq &: chain &: cs)
        ; gnd
        ]
    in
    let cmp_f = cs_new ^: lsb ckind in
    (* FOP: LUT8 bit 4z+2x+y, z the word's C *)
    let c_run = common "c" in
    let c_timed = field ~shapes:[ Timed_word ] "c" in
    let cond_c = cond_of vec (mux2 is_timed c_timed c_run) in
    let fop_x = pick vec (field ~shapes:[ Run_op 10 ] "x") in
    let fop_y = pick vec (field ~shapes:[ Run_op 10 ] "y") in
    let fop_f = pick (field ~shapes:[ Run_op 10 ] "lut") (cond_c @: fop_x @: fop_y) in
    (* D: the 16-bit result, and ACC *)
    let d_shapes = List.filter Isa.all_shapes ~f:(fun s ->
      List.exists (Isa.layout p s) ~f:(fun f -> String.equal f.name "d"))
    in
    let d_idx = field ~shapes:d_shapes "d" in
    let dval =
      mux
        op
        [ zero 16; add_d; logic_d; zero 16; fsh_d; fshp_d; mux_d; bset_d; zero 16; sel_d; zero 16; pop_d ]
    in
    let writes_d =
      reduce ~f:( |: ) (List.map [ 1; 2; 4; 5; 6; 7; 9 ] ~f:is_op) |: (is_pop &: ~:pop_fl)
    in
    let alu_we = exec &: writes_d in
    (* flags *)
    let f_shapes = List.filter Isa.all_shapes ~f:(fun s ->
      List.exists (Isa.layout p s) ~f:(fun f -> String.equal f.name "f"))
    in
    let f_idx = mux2 is_pop d_idx (field ~shapes:f_shapes "f") in
    let f_val = mux op [ gnd; gnd; gnd; cmp_f; gnd; gnd; gnd; gnd; btst_f; gnd; fop_f; pop_f ] in
    let fl_core_we = exec &: (is_op 3 |: is_op 8 |: is_op 10 |: (is_pop &: pop_fl)) in
    (* ---------------------------------------------------------------- *)
    (* Timed steps: length, timer, ~elapsed                              *)
    (* ---------------------------------------------------------------- *)
    let tb = p.timer_bits in
    let len32 =
      let v = mux2 t_two (port_b @: port_a) (uresize port_a 32) in
      let floor = uresize t_floor 32 in
      let m = mux2 (v >: floor) v floor in
      mux2 ts (mux2 (m ==:. 0) (of_int ~width:32 1) m) (uresize to_field 32)
    in
    let len =
      if tb >= 32 then len32 else mux2 (drop_bottom len32 tb <>:. 0) (ones tb) (sel_bottom len32 tb)
    in
    let has_to = ts |: (to_field <>:. 0) in
    let rem = mux2 first (len -:. 1) timer in
    let t_act = acting &: is_timed in
    let tmo = t_act &: has_to &: (rem ==:. 0) in
    let chit = t_act &: cond_c in
    timer <== rg ~enable:t_act (rem -:. 1);
    (* ---------------------------------------------------------------- *)
    (* ~on and the host stop                                             *)
    (* ---------------------------------------------------------------- *)
    let on_cfg =
      List.init p.on_entries ~f:(fun e -> cfg (0x20 + (4 * e)) cb, cfg (0x20 + (4 * e) + 2) pcb)
    in
    let am_eff = mux2 ai am_reg am_field in
    let armed = mux2 live am_eff (zero p.on_entries) in
    let on_cond = concat_lsb (List.map on_cfg ~f:(fun (c, _) -> cond_of vec c)) in
    let on_fire = armed &: on_cond &: ~:on_prev in
    let on_hit = on_pend |: on_fire in
    let on_target =
      List.foldi (List.rev on_cfg) ~init:(zero pcb) ~f:(fun j acc (_, t) ->
        let e = p.on_entries - 1 - j in
        mux2 (bit on_hit e) t acc)
    in
    let stop_in = bus.write &: at 1 &: running in
    let stop_req = stop_pend |: stop_in in
    let nx_seq = nx ==:. 0 in
    let cuttable = timed_c |: (run_c &: rw_last &: ~:nx_seq) |: pure_act in
    let stop_now = live &: cuttable &: stop_req in
    let on_now = live &: cuttable &: (on_hit <>:. 0) &: ~:stop_now in
    let cut = stop_now |: on_now in
    let event_now = live &: bu.event &: ~:cut in
    let quiet = ~:cut &: ~:event_now in
    (* ---------------------------------------------------------------- *)
    (* Next PC                                                           *)
    (* ---------------------------------------------------------------- *)
    let item_ok = acting &: is_item &: quiet in
    let rw_done = rw_last &: quiet in
    let end_pure = pure_act &: quiet in
    let timed_done = (chit |: tmo) &: quiet in
    let advance = rw_done |: item_ok |: timed_done in
    let x = xp |: end_pure in
    let pc1 = pc +:. 1 in
    let tgt = uresize t_field pcb in
    let nx_target = mux nx [ pc1; pc1; tgt; mux2 cond_c tgt pc1; tgt; lr; pc1; pc1 ] in
    let timed_target = mux2 (nx ==:. 5) lr (mux2 (chit &: (nx <=:. 1)) pc1 tgt) in
    let ends = rw_done &: (nx >=:. 6) in
    let entries = List.init p.transactions ~f:(fun k -> cfg (0x10 + (2 * k)) pcb) in
    let start_k = sel_bottom bus.wdata (Isa.clog2 p.transactions) in
    let host_start = hw 0 &: (bus.wdata <:. p.transactions) in
    let next_pc =
      priority_select_with_default
        [ { With_valid.valid = idle; value = (match entries with [ e ] -> e | _ -> mux start_k entries) }
        ; { valid = on_now; value = on_target }
        ; { valid = event_now; value = bu.vector }
        ; { valid = advance; value = mux2 is_timed timed_target nx_target }
        ]
        ~default:pc
    in
    let issue = cut |: event_now |: advance in
    pc <== rg next_pc;
    lr <== rg ~enable:((rw_done |: item_ok) &: (nx ==:. 4)) pc1;
    k <== rg (mux2 (issue |: ~:live) (zero 3) (mux2 (acting &: (k <>:. 7)) (k +:. 1) k));
    xp <== rg (live &: (stop_now |: ends));
    running <== rg (mux2 running ~:x host_start);
    am_reg <== rg armed;
    on_prev <== rg (armed &: on_cond);
    on_pend <== rg (mux2 (live &: ~:cut &: ~:x) on_hit (zero p.on_entries));
    stop_pend <== rg (live &: stop_req &: ~:x);
    hs_wait
    <== rg (live &: quiet &: (hs_wait |: (item_ok &: common "hs")) &: ~:(bu.hs_done));
    xfer <== rg (live &: quiet &: (xfer &: ~:(bu.ended) |: (item_ok &: start)));
    waited5 <== rg (live &: ~:issue &: (waited5 |: (stalled &: stall5)));
    seen5 <== rg (live &: ~:issue &: (seen5 |: (stalled &: stall5 &: has_ch)));
    cut_first <== rg (on_now |: (cut_first &: live &: ~:acting &: ~:issue));
    (* status *)
    (* status: bit 0 done, 1 failed, 2 stopped *)
    let by_nx = mux2 (nx ==:. 7) (of_int ~width:3 2) (of_int ~width:3 1) in
    let why = rg ~enable:(stop_now |: ends) (mux2 stop_now (of_int ~width:3 4) by_nx) in
    let err = rg ~enable:((ends |: end_pure) &: (nx ==:. 7)) (sel_bottom t_field 8) in
    let status = wire 3 in
    status <== rg (mux2 host_start (zero 3) (mux2 x (mux2 xp why by_nx) status));
    expose 0 (status @: running);
    expose 1 err;
    (* ---------------------------------------------------------------- *)
    (* ~elapsed: EC                                                      *)
    (* ---------------------------------------------------------------- *)
    let eb = p.elapsed_bits in
    let ec_inc = mux2 (ec_reg ==: ones eb) ec_reg (ec_reg +:. 1) in
    let ec = mux2 (endp &: ~:(is_timed &: cont)) (one eb) ec_inc in
    ec_reg <== rg ec;
    let step_end =
      timed_c &: ((chit |: tmo) |: (xfer &: bu.ended) |: cut |: event_now |: (stalled &: stall5 &: has_ch &: waited5))
    in
    endp <== rg (step_end |: host_start);
    let e_idx = field ~shapes:[ Timed_word ] "e" in
    let ew = field ~shapes:[ Timed_word ] "ew" in
    let e_elv = e_idx ==:. ridx (Elv 0) in
    let e_on = timed_done &: (e_idx <>:. zero_idx) in
    let e_w = mux2 e_elv (uresize ew 6 +:. 17) (uresize ew 6 +:. 1) in
    let e_cap = log_shift srl (ones 32) (of_int ~width:6 32 -: e_w) in
    let ec32 = uresize ec 32 in
    let e_val = mux2 (ec32 >: e_cap) e_cap ec32 in
    (* ---------------------------------------------------------------- *)
    (* Register file: writes                                             *)
    (* ---------------------------------------------------------------- *)
    let core_we = alu_we |: (e_on &: ~:e_elv) in
    let core_waddr = mux2 is_timed e_idx d_idx in
    let core_wdata = mux2 is_timed (sel_bottom e_val 16) dval in
    let bit_we = bu.rf_we &: ~:core_we in
    let is_sel = is_op 9 in
    let reg_next idx cur extra =
      let lo = hw (0x80 + (2 * idx)) and hi = hw (0x80 + (2 * idx) + 1) in
      let host_v = mux2 hi bus.wdata (sel_top cur 8) @: mux2 lo bus.wdata (sel_bottom cur 8) in
      let cases =
        extra
        @ [ core_we &: (core_waddr ==:. idx), core_wdata
          ; bit_we &: (bu.rf_waddr ==:. idx), bu.rf_wdata
          ; lo |: hi, host_v
          ]
      in
      let written = reduce ~f:( |: ) (List.map cases ~f:fst) in
      ( written
      , priority_select_with_default
          (List.map cases ~f:(fun (valid, value) -> { With_valid.valid; value }))
          ~default:cur )
    in
    let set_reg idx r extra =
      let written, v = reg_next idx r extra in
      r <== rg v;
      written
    in
    let tag_off r = uresize r (rb + 1) -: uresize bu.tag_lo (rb + 1) in
    List.iteri rf ~f:(fun idx r ->
      let written = set_reg idx r [] in
      let tag = List.nth_exn tags idx in
      let tag_set = bu.tag &: (tag_off (of_int ~width:rb idx) <: uresize bu.tag_n (rb + 1)) in
      tag <== rg (~:written &: (tag_set |: tag)));
    ignore (set_reg (ridx Pr) pr [ exec &: is_sel, a ] : Signal.t);
    List.iteri elv ~f:(fun j r ->
      ignore
        (set_reg (ridx (Elv j)) r [ e_on &: e_elv, select e_val ((16 * j) + 15) (16 * j) ] : Signal.t));
    List.iteri crcv ~f:(fun j r ->
      ignore
        (set_reg (ridx (Crcv j)) r [ bu.crcv_we, select bu.crcv ((16 * j) + 15) (16 * j) ] : Signal.t));
    (* flags *)
    let fl_mask =
      List.init p.flags ~f:(fun j ->
        let byte = 0x100 + (j / 8) in
        let cases =
          [ fl_core_we &: (f_idx ==:. j), f_val
          ; bu.fl_we &: (bu.fl_waddr ==:. j), bu.fl_wdata
          ; hw byte, bit bus.wdata (j % 8)
          ]
        in
        let written = reduce ~f:( |: ) (List.map cases ~f:fst) in
        let v =
          priority_select_with_default
            (List.map cases ~f:(fun (valid, value) -> { With_valid.valid; value }))
            ~default:(bit flags j)
        in
        written, v)
    in
    flags <== rg (concat_lsb (List.map fl_mask ~f:snd));
    let fl_written = concat_lsb (List.map fl_mask ~f:fst) in
    List.iter (List.range 0 ((p.flags + 7) / 8)) ~f:(fun b ->
      expose (0x100 + b) (select flags (Int.min (p.flags - 1) ((8 * b) + 7)) (8 * b)));
    (* CY, CS, ACC *)
    cy <== rg ~enable:(exec &: is_op 1) (msb sum);
    cs <== rg ~enable:(exec &: is_op 3) cs_new;
    acc <== rg ~enable:alu_we dval;
    (* THR, SLD: config, or the ops *)
    let thr_ch = field ~shapes:[ Run_op 13 ] "ch" in
    List.iter thr ~f:(fun (c, t) ->
      let w, v = host_bytes (0x150 + (2 * c)) 16 t in
      let op_w = exec &: is_op 13 &: (thr_ch ==:. c) in
      t <== rg ~enable:(w |: op_w) (mux2 op_w a v);
      expose (0x150 + (2 * c)) t);
    (* ---------------------------------------------------------------- *)
    (* Stables                                                           *)
    (* ---------------------------------------------------------------- *)
    let slot_touched =
      concat_lsb
        (List.map slot_cfg ~f:(fun (ins, _) ->
           reduce
             ~f:( |: )
             (List.map ins ~f:(fun s ->
                (s <:. p.flags) &: pick fl_written (sel_bottom s (Isa.clog2 p.flags))))))
    in
    (* per source: a write to a flag it watches *)
    let touched =
      concat_lsb
        (List.init nsrc ~f:(fun n ->
           match Isa.source_of_index p n with
           | Flag f -> bit fl_written f
           | Slot s -> bit slot_touched s
           | _ -> gnd))
    in
    let sld_i = field ~shapes:[ Run_op 14 ] "i" in
    let sbits = p.stable_bits in
    stable_out
    <== concat_lsb
          (List.init p.stables ~f:(fun j ->
             let c = cfg (0x110 + (8 * j)) cb in
             let sl = wire sbits in
             let w, v = host_bytes (0x110 + (8 * j) + 4) sbits sl in
             let op_w = exec &: is_op 14 &: (sld_i ==:. j) in
             sl <== rg ~enable:(w |: op_w) (mux2 op_w (uresize (b @: a) sbits) v);
             expose (0x110 + (8 * j) + 4) sl;
             let restart = pick touched (sel_bottom c sb) in
             let cnt = wire sbits in
             let held = cond_of vec c &: ~:restart in
             cnt <== rg (mux2 held (mux2 (cnt ==: ones sbits) cnt (cnt +:. 1)) (zero sbits));
             cnt >=: sl));
    (* ---------------------------------------------------------------- *)
    (* Drives                                                            *)
    (* ---------------------------------------------------------------- *)
    let drv = exec &: is_op 15 in
    let drv_pin = field ~shapes:[ Run_op 15 ] "pin" in
    let drv_level = field ~shapes:[ Run_op 15 ] "level" in
    let held_v = wire p.pins in
    let held_e = wire p.pins in
    let rest = List.init p.pins ~f:(fun n -> cfg (0x160 + n) 2) in
    let cur =
      List.init p.pins ~f:(fun n ->
        let l = List.nth_exn pd_l n in
        let new_v = l ==:. 1 and new_e = l <=:. 1 in
        let take = commit &: bit pd_v n in
        let r = List.nth_exn rest n in
        ( mux2 x (lsb r) (mux2 take new_v (bit held_v n))
        , mux2 x (msb r) (mux2 take new_e (bit held_e n)) ))
    in
    let cur_v = concat_lsb (List.map cur ~f:fst) in
    let cur_e = concat_lsb (List.map cur ~f:snd) in
    held_v <== rg cur_v;
    held_e <== rg cur_e;
    List.iteri pd_l ~f:(fun n l ->
      l <== rg ~enable:(drv &: (drv_pin ==:. n)) drv_level);
    let pd_set = mux2 drv (binary_to_onehot drv_pin |> fun o -> uresize o p.pins) (zero p.pins) in
    pd_v <== rg (mux2 (commit |: x) (zero p.pins) pd_v |: pd_set);
    (* ---------------------------------------------------------------- *)
    (* Channels                                                          *)
    (* ---------------------------------------------------------------- *)
    let push = exec &: is_op 12 in
    let push_shapes = [ Isa.Run_op 12; Imm_op 12 ] in
    let j = field ~shapes:(Run_op 11 :: push_shapes) "j" in
    let push_last = field ~shapes:push_shapes "last" in
    let push_fl = field ~shapes:[ Run_op 12 ] "fl" in
    let push_a = field ~shapes:[ Run_op 12 ] "a" in
    let push_data =
      mux2 is_imm imm (mux2 push_fl (uresize (pick flags (sel_bottom push_a (Isa.clog2 p.flags))) 16) a)
    in
    let drop = wire p.channels in
    let dropping = mux2 (j ==:. 0) ~:has_ch (pick drop ch) in
    drop
    <== rg
          (concat_lsb
             (List.init p.channels ~f:(fun c ->
                mux2 (push &: (ch ==:. c)) (dropping &: ~:push_last) (bit drop c))));
    (* ---------------------------------------------------------------- *)
    (* Program store                                                     *)
    (* ---------------------------------------------------------------- *)
    let prog_addr = wire 16 in
    let staging = List.init 7 ~f:(fun b -> rg ~enable:(hw (0x04 + b)) bus.wdata) in
    let pwrite = hw 0x0b in
    let pa_w, pa_v = host_bytes 0x02 16 prog_addr in
    prog_addr <== rg ~enable:(pa_w |: pwrite) (mux2 pwrite (prog_addr +:. 1) pa_v);
    expose 0x02 prog_addr;
    let reads = running |: host_start in
    word
    <== ram
          { Prog_store.a_clk = i.clock
          ; a_men = reads |: pwrite
          ; a_ren = reads
          ; a_wen = pwrite &: ~:reads
          ; a_addr = mux2 reads next_pc (uresize prog_addr pcb)
          ; a_din = bus.wdata @: concat_msb (List.rev staging)
          ; a_bm = ones Isa.word_bits
          };
    (* ---------------------------------------------------------------- *)
    (* Bus read                                                          *)
    (* ---------------------------------------------------------------- *)
    let bytes =
      List.concat_map !readable ~f:(fun (off, v) ->
        List.init ((width v + 7) / 8) ~f:(fun b ->
          off + b, select v (Int.min (width v - 1) ((8 * b) + 7)) (8 * b)))
    in
    let rdata =
      reduce
        ~f:( |: )
        (zero 8 :: List.map bytes ~f:(fun (off, v) -> mux2 (at off) (uresize v 8) (zero 8)))
    in
    let o =
      { O.bus = { rdata = rg rdata }
      ; pin_value = bu.pin_own &: bu.pin_value |: (~:(bu.pin_own) &: cur_v)
      ; pin_enable = bu.pin_own &: bu.pin_enable |: (~:(bu.pin_own) &: cur_e)
      ; chan_ch = ch
      ; chan_j = j
      ; chan_remove = exec &: is_pop &: field ~shapes:[ Run_op 11 ] "last"
      ; chan_push = push &: ~:dropping
      ; chan_push_data = push_data
      ; chan_push_last = push_last
      ; chan_overflow = push &: (j ==:. 0) &: ~:has_ch
      ; busy = running
      ; bit =
          { word
          ; push = item_ok
          ; finish = live &: first &: xfer &: s1_kind
          ; cut
          ; stop = x
          ; rf_a = port_a
          ; rf_b = port_b
          ; flags
          ; sources = vec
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
      ; acting
      ; first
      ; run = run_c
      ; timed = timed_c
      ; cuttable
      ; stop_req
      ; on_hit
      ; stop_now
      ; on_now
      ; cut
      ; on_target
      ; on_targets = List.map on_cfg ~f:snd
      ; event_now
      ; advance
      ; next_pc
      ; lr
      ; exec
      ; rw_last
      ; k
      ; commit
      ; drive_value = cur_v
      ; drive_enable = cur_e
      ; ec
      } )
  ;;

  let create_with_sram ram i = fst (create_with_monitor ram i)
  let create i = create_with_sram Prog_store.model i
end
