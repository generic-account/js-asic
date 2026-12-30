(* The barrel's issue rule (variant C; hw/src/barrel.ml "The issue
   policy", docs/barrel-rtl.md "Slots and hazards"): the one definition of
   the fewest cycles from the issue (F) of a thread's op [j] to that of a
   later op [i] of the same thread, from the two ops' facts. Read by the
   checker and compiler at [bool] / [int] (dsl/src/barrel_model.ml
   [separation]; compile/barrel_time.ml takes the facts from the ops) and by
   the RTL proof at Hardcaml signals (hw/src/barrel_isa_props.ml, task
   ISSUE of make formal-isa: the barrel issues every op of a thread at the
   first slot of the thread at or after the rule's bound).
   Over any domain: [b] booleans, [m] register-word masks (bit k: rk), [n]
   small counts. *)
module type D = sig
  type b
  type m
  type n

  val ( &: ) : b -> b -> b
  val ( |: ) : b -> b -> b
  val hit : m -> m -> b (* the masks share a word *)
  val mux2 : b -> n -> n -> n
  val n : int -> n
end

module Make (D : D) = struct
  type facts = {
    reads : D.m; (* register words read *)
    writes : D.m; (* register words written *)
    late : D.b; (* the result is made in W: LD, LDX, POP, CRC *)
    port_op : D.b; (* changes port / channel state *)
    port_user : D.b; (* reads port / channel / event state in X *)
    control : D.b; (* branch, CALL, RET, WAIT, ON, OFF, SETT, ADDT, DONE, FAIL *)
  }

  (* a control op holds the thread's next fetch until it has left X (3);
     D rejects a reader of a late result still in X, and a port user right
     behind a port op in X (2: retried in the next cycle); else 1 *)
  let separation (j : facts) (i : facts) =
    D.(mux2 j.control (n 3) (mux2 ((hit j.writes i.reads &: j.late) |: (j.port_op &: i.port_user)) (n 2) (n 1)))
end

(* at [bool] / [int] (the checker's and the compiler's) *)
module Int = Make (struct
  type b = bool
  type m = int
  type n = int

  let ( &: ) = ( && )
  let ( |: ) = ( || )
  let hit a b = a land b <> 0
  let mux2 c a b = if c then a else b
  let n k = k
end)

(* The issue cycles of one thread's ops at [bool] / [int] (the compilers'
   schedule checks: compile/core/core_time.ml, compile/barrel_time.ml via
   dsl/src/barrel_model.ml): each op at its thread's first slot (every [g]
   cycles from [base]) at or after the previous op's + 1 and every older
   op's + [separation]. A thread with k slot entries is counted at its
   evenly spaced part, m = the largest power of two <= k, one slot every
   8 / m cycles (H6: the image's slot table, compile/barrel_image.ml,
   gives every thread m entries exactly 8 / m apart, so this bounds the
   real table: exact for k = 1, 2, 4, 8). Starts as if an op had issued
   at 0. *)
(* a blocked op issued at [t0] that can go from cycle [r]: at t0 if r <= t0,
   else at its thread's first slot at or after r (g the thread's slot gap) *)
let go ~g ~t0 ~r = if r <= t0 then t0 else t0 + ((r - t0 + g - 1) / g * g)

module Track = struct
  type facts = Int.facts

  let plain = { Int.reads = 0; writes = 0; late = false; port_op = false; port_user = false; control = false }

  let even_slots k =
    if k < 1 || k > 8 then invalid_arg "slot count";
    if k >= 8 then 8 else if k >= 4 then 4 else if k >= 2 then 2 else 1

  let slot_gap k = 8 / even_slots k

  type t = { g : int; mutable base : int; mutable last : (int * facts) list (* newest first, the 3 newest *) }

  let start k = { g = slot_gap k; base = 0; last = [ (0, plain) ] }
  let copy s = { g = s.g; base = s.base; last = s.last }
  let now st = match st.last with (t, _) :: _ -> t | [] -> 0

  let issue st f =
    let lower = List.fold_left (fun m (t, j) -> max m (t + Int.separation j f)) (now st + 1) st.last in
    let t = st.base + ((lower - st.base + st.g - 1) / st.g * st.g) in
    st.last <- (t, f) :: (match st.last with a :: b :: _ -> [ a; b ] | l -> l);
    t

  (* the thread's newest op blocks until it can go at [t]: it goes at
     the first slot of the thread's grid at or after t ([go], the
     barrel's rule for a blocked op: the one definition, which [Go]
     states over symbolic times for the validator). Was: it went at t,
     its slots counted afresh from there (a second grid rule, up to g - 1
     cycles early) *)
  let wait st t =
    match st.last with
    | (t0, f) :: older when t > t0 ->
        let t' = go ~g:st.g ~t0 ~r:t in
        st.last <- (t', f) :: older;
        t'
    | _ -> now st
end

(* A blocked op (the barrel retries it at each of its thread's slots)
   issued at [t0] that can go from cycle [r] goes at [t0] if r <= t0, else
   at the first slot of the thread's grid at or after r: r <= t < r + g, t -
   t0 a multiple of g (g the thread's slot gap, a power of two: Track.g).
   Over a domain of times ([A.t]) and facts ([A.b]): the validator's
   symbolic times (verif/cert/cc.ml) take it as constraints on a fresh t;
   [go] is it at int *)
module Go (A : sig
  type t
  type b

  val le : t -> t -> b (* a <= b *)
  val lt : t -> t -> b
  val add : t -> int -> t
  val low_zero : t -> t -> int -> b (* the low k bits of a - b are 0 *)
end) =
struct
  (* t is where the op goes, given it does not go at t0 (t0 < r) *)
  let slot ~g ~t0 ~r t =
    let rec lg k = if 1 lsl k >= g then k else lg (k + 1) in
    [ A.le r t; A.lt t (A.add r g) ] @ if g > 1 then [ A.low_zero t t0 (lg 0) ] else []
end


(* yield (F3; Pkg token "yield", 1P packages): the threads' data SRAM
   request is an op of X that goes (hw/src/barrel.ml [mem_req]), so a
   cycle whose X holds no memory op going is the host's (hw/src/data1p.ml:
   its writes and read fetches take those). data1p's contract (data1p_props
   7, 8) asks for such a free cycle at least once in every 8. The one
   definition of when an image gives it (compile/barrel_image.ml applies it
   to every image, both compilers'; Pkg.slot_entries is 8 under yield):
   - an empty slot entry is such a cycle in every 8 (the table repeats
     every 8 cycles);
   - a thread with k entries has k X cycles in any 8; they are all memory
     ops going only if it goes k memory ops (Bisa.data_sram_op) in a row:
     no other op, no bubble, no blocked op between (a blocked op retries:
     no request). From one op to its next: the next address, a branch's
     target, or an ~on vector (a fire replaces the fetch; each fire
     disarms its entry and arming it again is an ON, no memory op). So the
     thread's run is at most [run_bound] = the longest run of consecutive
     memory ops in its reachable code + its ~on entries x the longest run
     at a vector's start. A thread with all 8 entries issues each cycle at
     most, so two ops [separation] puts 2 or more apart have an empty X
     cycle between them ([ends_run]: they end a run); with fewer entries
     no such split is counted (a bound).
   - [free_cycle]: an empty entry, or a thread whose run bound is below its
     entry count. Else the image keeps one entry empty (7 for threads). *)
module Yield = struct
  let ends_run ~entries (j : Int.facts) (i : Int.facts) = entries >= 8 && Int.separation j i > 1
  let run_bound ~straight ~ons ~vector = straight + (ons * vector)

  (* [runs]: (run bound, entries) per thread *)
  let free_cycle ~empty_entry (runs : (int * int) list) = empty_entry || List.exists (fun (r, k) -> r < k) runs
end
