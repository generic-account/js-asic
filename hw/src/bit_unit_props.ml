(* Properties of the bit unit (bit_unit.ml), for k-induction
   (formal/bit_unit.sby). Every input is free but for the contract
   [legal]: the configuration (given straight as entries) holds still,
   S2 is reported, and a START pushed, only once S1 is over (no item
   queued, released or continuing), other items are pushed only inside a
   transfer (S to R), and a pulses phase lasts at least a cycle. Reduced
   parameters (one line slot, two contexts, one channel, three pins,
   6-bit timers) keep the proof small; the logic is the same functor.

   ok is the conjunction of:
   - one item current: the queue holds at most 2, a set-up item is in it,
     a descriptor's bit belongs to the set-up current item;
   - release only after the last bit: while an ours bit is classified and
     not yet read, tx and our clock are not released (but for a cut or
     stop, which releases at once);
   - drive / release precedence: a pin the bit unit takes in t is its in
     t (it wins a tie with a PD commit), and a PD commit in t without a
     take hands the pin back (the commit wins over the release);
   - no take without AV: a take strobed in t was decided at D (t - 1)
     with a word shown available;
   - commit only at R: a channel commits only when the core holds the S1
     word (finish), no item is left after the cycle, no event or cut, and
     only what it took;
   - rewind on cut: a cut rewinds every take of the transfer, the one
     being strobed included, and none is left after it;
   - the bit unit's internal invariants (its monitor's [inv], also
     checked every cycle by the tests), which make the properties
     inductive at depth 4. *)
open! Base
open Hardcaml
open Signal

let params : Isa.params =
  let p =
    { Isa.reg_bits = 0
    ; rf_words = 4
    ; pc_bits = 8
    ; flags = 4
    ; pins = 3
    ; lines = 1
    ; slots = 1
    ; stables = 1
    ; on_entries = 1
    ; on_sets = 2
    ; channels = 1
    ; contexts = 2
    ; transactions = 1
    ; crc_configs = 1
    ; copies = 2
    ; queue = 2
    ; timer_bits = 6
    ; elapsed_bits = 4
    ; stable_bits = 4
    ; crc_bits = 8
    ; fifo_words = 4
    }
  in
  { p with reg_bits = Isa.clog2 (p.rf_words + Isa.specials p) }
;;

module B = Bit_unit.Make (struct
    let p = params
    let line_at = 0
    let context_at = 0
    let crc_at = 0
  end)

let line_w = 8 * Bit_config.stride (Bit_config.line_fields params)
let ctx_w = 8 * Bit_config.stride (Bit_config.context_fields params)
let crc_w = 8 * Bit_config.stride (Bit_config.crc_fields params)
let name = "bit_unit_props"

module I = struct
  type 'a t =
    { clock : 'a
    ; clear : 'a
    ; b : 'a B.I.t [@rtlprefix "b_"]
    ; cfg_line : 'a [@bits line_w]
    ; cfg_ctx : 'a list [@length params.contexts] [@bits ctx_w]
    ; cfg_crc : 'a [@bits crc_w]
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

let create (i : _ I.t) : _ O.t =
  let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
  let past d = reg spec d in
  let bi = { i.b with clock = i.clock; clear = i.clear } in
  let cfg = [| i.cfg_line |], Array.of_list i.cfg_ctx, [| i.cfg_crc |] in
  let o, m = B.create_with_monitor ~cfg bi in
  let implies a b = ~:a |: b in
  (* the contract *)
  let cfg_all = concat_msb ((i.cfg_line :: i.cfg_ctx) @ [ i.cfg_crc ]) in
  let started = reg spec vdd in
  let lf n =
    let (f : Bit_config.field) = Bit_config.line_field params n in
    select i.cfg_line (f.lo + f.width - 1) f.lo
  in
  (* a pulses symbol phase lasts at least a cycle (the DSL checker's rule) *)
  let pulses_ok =
    implies (lf "tim" ==:. 3) (List.fold [ "z0"; "z1"; "o0"; "o1" ] ~init:vdd ~f:(fun a s -> a &: (lf (s ^ "_len") <>:. 0)))
  in
  let legal = pulses_ok &: implies started (cfg_all ==: past cfg_all) &: implies bi.s2 (m.q_n ==:. 0) &: implies m.s_push ((m.q_n ==:. 0) &: (o.continues |: o.released)) &: implies m.i_push m.xopen in
  (* one item current *)
  let one_item = (m.q_n <=:. 2) &: implies m.h_set (m.q_n >=:. 1) &: implies m.d_v m.h_set in
  (* release only after the last bit *)
  let release_after = implies (m.d_v &: m.d_ours &: ~:(bi.cut |: bi.stop)) ~:(o.released) in
  (* drive / release precedence *)
  let precedence =
    implies (m.take_pins <>:. 0) ((m.take_pins &: o.pin_own) ==: m.take_pins |: bi.stop)
    &: ((bi.pd_commit &: ~:(m.take_pins) &: o.pin_own) ==:. 0)
  in
  (* no take without AV (a stream word's, decided at its first bit) *)
  let take_av = (o.ch_take &: ~:(past (m.take_now &: m.av_take))) ==:. 0 in
  (* commit only at R *)
  let commit_r =
    implies (o.ch_commit <>:. 0) (bi.finish &: m.q_empty_next &: ~:(o.ev) &: ~:(bi.cut) &: ~:(bi.stop))
    &: ((o.ch_commit &: ~:(m.took |: m.tk_q)) ==:. 0)
  in
  (* rewind on cut *)
  let rewind_cut =
    implies bi.cut ((o.ch_rewind &: (m.took |: m.tk_q)) ==: (m.took |: m.tk_q))
    &: implies (past bi.cut) ((m.took |: m.tk_q) ==:. 0)
  in
  let n s x = x -- s in
  { O.ok =
      n "p_one_item" one_item
      &: n "p_release_after" release_after
      &: n "p_precedence" precedence
      &: n "p_take_av" take_av
      &: n "p_commit_r" commit_r
      &: n "p_rewind_cut" rewind_cut
      &: n "p_inv" (m.inv ==:. -1)
  ; legal
  }
;;
