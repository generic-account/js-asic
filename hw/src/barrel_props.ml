(* Properties of the barrel's scheduler (Barrel.Sched): the slot table,
   the issue and the stage valid / thread registers of D, X and W, which
   are the only pipeline state the rest of barrel.ml reads to know what is
   in flight. All inputs free (running mask, host table writes, commits);
   [clear] is the block's (asynchronous) reset, held in cycle 0 and free
   after. [ok] in every later cycle:

   1. A (interlock): among F's issue and the valid D, X and W, no two
      belong to one thread. B/C: F issues only when the pipeline allows
      it ([allow_f], free here) for a running slot thread ([cand]); D, X,
      W carry exactly what was issued, what D accepted ([accept_d], free)
      and what X held, with their threads. C: the forwarding mux
      (Barrel.Hz.forward) against a word-level model: each 16-bit read
      takes W's write when W writes that word of that thread (decoded from
      a free instruction word), else the RF's.
   2. atomic: the active table changes only between slot 7 and slot 0, and
      then to exactly the table the host had staged at its last commit
      (all 8 entries at once); a pending commit is applied at the next
      round start. The model re-derives the staged and committed tables
      from the host writes.
   3. issue: F issues only for a valid entry of the active table, in the
      slot the counter shows, for a running thread of the package (a
      package with fewer than 8 threads, hw/pkg/pkg.ml: never for an entry
      naming a thread >= Barrel.threads).
   Helpers, for induction: the design's staged / pending / pending flag
   equal the model's; the slot counter steps by 1. *)
open! Base
open Hardcaml
open Signal

let name = "barrel_props"

module S = Barrel.Sched

module I = struct
  type 'a t =
    { clock : 'a
    ; clear : 'a
    ; allow_f : 'a
    ; accept_d : 'a
    ; instr : 'a [@bits 32]
    ; old_pair : 'a [@bits 32]
    ; old_b : 'a [@bits 16]
    ; write_pair : 'a [@bits 5]
    ; write_en : 'a [@bits 2]
    ; write_data : 'a [@bits 32]
    ; running : 'a [@bits Barrel.threads]
    ; st_we : 'a
    ; st_idx : 'a [@bits 2]
    ; st_data : 'a [@bits 8]
    ; commit : 'a
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t = { ok : 'a } [@@deriving hardcaml]
end

let create (i : _ I.t) : _ O.t =
  let accept_d = i.accept_d in
  let o =
    S.create
      { clock = i.clock
      ; reset = i.clear
      ; allow_f = i.allow_f
      ; accept_d
      ; running = i.running
      ; st_we = i.st_we
      ; st_idx = i.st_idx
      ; st_data = i.st_data
      ; commit = i.commit
      }
  in
  let spec = Reg_spec.create ~clock:i.clock ~reset:i.clear () in
  let r ?enable d = reg spec ?enable d in
  let implies a b = ~:a |: b in
  let entry = mux o.slot (List.init 8 ~f:(fun k -> select o.active ((4 * k) + 3) (4 * k))) in
  (* the package's threads (hw/pkg/pkg.ml): an entry naming a thread >=
     Barrel.threads never issues *)
  let in_pkg t = if Barrel.threads = 8 then vdd else t <:. Barrel.threads in
  (* 1 *)
  let stages = [ o.issue, o.tid; o.vd, o.tidd; o.vx, o.tidx; o.vw, o.tidw ] in
  let rec pairs = function
    | [] -> []
    | x :: rest -> List.map rest ~f:(fun y -> x, y) @ pairs rest
  in
  let no_overlap =
    List.fold (pairs stages) ~init:vdd ~f:(fun acc ((va, ta), (vb, tb)) ->
      acc &: ~:(va &: vb &: (ta ==: tb)))
  in
  let ordered =
    let step v t prev tag = (v ==: r prev) &: implies v (t ==: r tag) in
    step o.vd o.tidd o.issue o.tid
    &: step o.vx o.tidx (o.vd &: accept_d) o.tidd
    &: step o.vw o.tidw o.vx o.tidx
  in
  let safe =
    match Barrel.variant with
    | A -> no_overlap
    | B | C -> ordered &: implies o.issue (i.allow_f &: o.cand) &: (o.cand ==: (bit entry 3 &: in_pkg o.tid &: mux o.tid (bits_lsb i.running)))
  in
  (* Check word freshness independently of the pair mux implementation.
     A W write can affect either half, both halves, or neither. *)
  let bypass_ok = match Barrel.variant with
    | A | B -> vdd
    | C ->
      let d = Bdecode.decode i.instr in
      let pair, b =
        Barrel.Hz.forward ~w_lo:(lsb i.write_en) ~w_hi:(msb i.write_en)
          ~w_pair:i.write_pair ~w_data:i.write_data ~tid:o.tidd ~pa:d.pa ~rb:d.rb i.old_pair i.old_b
      in
      let expected addr old =
        let tag = o.tidd @: addr in
        let hit lane = bit i.write_en lane &: (tag ==: (i.write_pair @: of_int ~width:1 lane)) in
        mux2 (hit 0) (sel_bottom i.write_data 16)
          (mux2 (hit 1) (sel_top i.write_data 16) old)
      in
      let p = select d.pa 2 1 in
      (b ==: expected d.rb i.old_b)
      &: (sel_bottom pair 16 ==: expected (p @: gnd) (sel_bottom i.old_pair 16))
      &: (sel_top pair 16 ==: expected (p @: vdd) (sel_top i.old_pair 16))
  in
  (* 2: the model *)
  let m_staged =
    concat_lsb
      (List.init 4 ~f:(fun k -> r ~enable:(i.st_we &: (i.st_idx ==:. k)) i.st_data))
  in
  let m_committed = r ~enable:i.commit m_staged in
  let m_pend = wire 1 in
  let prev_slot = r o.slot in
  let apply = m_pend &: (o.slot ==:. 7) in
  m_pend <== r (i.commit |: (m_pend &: ~:apply));
  let prev_active = r o.active in
  let prev_committed = r m_committed in
  let prev_pend = r m_pend in
  let changed = o.active <>: prev_active in
  let round_start = (o.slot ==:. 0) &: (prev_slot ==:. 7) in
  (* after reset every register is 0, the counter included *)
  let after_reset = r vdd in
  let atomic =
    implies changed (round_start &: (o.active ==: prev_committed))
    &: implies (after_reset &: round_start &: prev_pend) (o.active ==: prev_committed)
  in
  (* 3 *)
  let issue_ok =
    implies
      o.issue
      (bit entry 3 &: (sel_bottom entry 3 ==: o.tid) &: in_pkg o.tid &: mux o.tid (bits_lsb i.running))
  in
  let helpers =
    (o.staged ==: m_staged)
    &: (o.tpend ==: m_pend)
    &: implies m_pend (o.pending ==: m_committed)
    &: implies after_reset (o.slot ==: prev_slot +:. 1)
  in
  { ok =
      (safe -- "ok_1_order")
      &: (bypass_ok -- "ok_bypass")
      &: (atomic -- "ok_2_atomic")
      &: (issue_ok -- "ok_3_issue")
      &: (helpers -- "ok_h")
  }
;;
