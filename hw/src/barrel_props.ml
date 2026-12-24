(* Properties of the barrel's scheduler (Barrel.Sched): the slot table,
   the issue and the stage valid / thread registers of D, X and W, which
   are the only pipeline state the rest of barrel.ml reads to know what is
   in flight. All inputs free (running mask, host table writes, commits);
   [clear] is the block's (asynchronous) reset, held in cycle 0 and free
   after. [ok] in every later cycle:

   1. no_overlap: among F's issue and the valid D, X, W stages, no two
      belong to one thread: a thread's instructions never overlap in flight.
   2. atomic: the active table changes only between slot 7 and slot 0, and
      then to exactly the table the host had staged at its last commit
      (all 8 entries at once); a pending commit is applied at the next
      round start. The model re-derives the staged and committed tables
      from the host writes.
   3. issue: F issues only for a valid entry of the active table, in the
      slot the counter shows, for a running thread.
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
  let o =
    S.create
      { clock = i.clock
      ; reset = i.clear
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
  let entry = mux o.slot (List.init 8 ~f:(fun k -> select o.active ((4 * k) + 3) (4 * k))) in
  let issue_ok =
    implies
      o.issue
      (bit entry 3 &: (sel_bottom entry 3 ==: o.tid) &: mux o.tid (bits_lsb i.running))
  in
  let helpers =
    (o.staged ==: m_staged)
    &: (o.tpend ==: m_pend)
    &: implies m_pend (o.pending ==: m_committed)
    &: implies after_reset (o.slot ==: prev_slot +:. 1)
  in
  { ok =
      (no_overlap -- "ok_1_no_overlap")
      &: (atomic -- "ok_2_atomic")
      &: (issue_ok -- "ok_3_issue")
      &: (helpers -- "ok_h")
  }
;;
