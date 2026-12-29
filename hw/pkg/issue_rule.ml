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
