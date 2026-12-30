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

  (* the thread's newest op blocks until [t]: it goes then, and its slots
     are counted from there *)
  let wait st t =
    match st.last with
    | (t0, f) :: older when t > t0 ->
        st.base <- t;
        st.last <- (t, f) :: older
    | _ -> ()
end
