(* The value of a core expression (core.ml [expr]): the one definition,
   over a Hardcaml Comb.S (the Ir_eval pattern, docs/single-source.md).
   The core interpreter is [Make (Hardcaml.Bits)]; the validator's
   symbolic form [Make (Smt_comb)]; a Signal instance gives the logic.

   Every value is a 16-bit word. The operators are the barrel ALU's
   (hw/src/bisa_sem.ml), so the core and ISA A agree by construction:
   Add Sub (mod 2^16), And Or Xor Andn, Shl Shr (by b's low 4 bits, as
   SHL / SHR), Ext (EXT: pos = lsb, len), Par (PAR's 0/1), Rev (BREV of
   the low n bits). The comparisons Eq Ne Ltu Geu give 0 or 1 (SET's
   form). Ext needs lsb in 0..15 and len in 1..16; Rev n in 1..16 (else
   [Invalid_argument]).

   The leaves belong to the instance and are given by [leaf], called in
   the expression's left-to-right order: a register (its value,
   zero-extended), a table element (the index is evaluated first and
   passed), a pin (its level as a port reads it), an event's level. Each
   must return 16 bits (a 1-bit level: [C.uresize] to 16 is the caller's
   choice; [word1] below). *)
open Core

type 'a leaf = {
  reg : reg -> 'a;
  idx : table -> 'a -> 'a; (* the element at the (16-bit) index; past the end: 0 *)
  pin : pin -> 'a; (* 1 bit *)
  ev : event -> 'a; (* 1 bit *)
}

module Make (C : Hardcaml.Comb.S) = struct
  module S = Js_asic.Bisa_sem.Make (C)

  let k16 v = C.of_int ~width:16 (v land 0xFFFF)
  let word1 b = C.uresize b 16
  let nofl = { S.z = C.gnd; c = C.gnd; n = C.gnd; p = C.gnd }

  let alu op a b ~aux =
    match S.alu op ~rd:(k16 0) ~a ~b ~aux nofl with Some v, _ -> v | None, _ -> assert false

  let op2 (o : op2) a b =
    let open C in
    match o with
    | Add -> alu ADD a b ~aux:(k16 0)
    | Sub -> alu SUB a b ~aux:(k16 0)
    | And -> alu AND a b ~aux:(k16 0)
    | Or -> alu OR a b ~aux:(k16 0)
    | Xor -> alu XOR a b ~aux:(k16 0)
    | Andn -> alu ANDN a b ~aux:(k16 0)
    | Shl -> alu SHL a b ~aux:(k16 0)
    | Shr -> alu SHR a b ~aux:(k16 0)
    | Eq -> word1 (a ==: b)
    | Ne -> word1 (a <>: b)
    | Ltu -> word1 (a <: b)
    | Geu -> word1 (a >=: b)

  let ext a ~lsb ~len =
    if lsb < 0 || lsb > 15 || len < 1 || len > 16 then invalid_arg (Printf.sprintf "Core_eval: Ext lsb %d len %d" lsb len);
    alu EXT a (k16 0) ~aux:(k16 (lsb lor ((len - 1) lsl 4)))

  let rev a n =
    if n < 1 || n > 16 then invalid_arg (Printf.sprintf "Core_eval: Rev %d" n);
    S.brev ~n:(C.of_int ~width:5 n) a

  let par a = alu PAR a (k16 0) ~aux:(k16 0)

  let eval ~(leaf : C.t leaf) (x : expr) : C.t =
    let rec ev = function
      | K v -> k16 v
      | R r -> C.uresize (leaf.reg r) 16
      | Op (o, a, b) ->
          let a = ev a in
          let b = ev b in
          op2 o a b
      | Ext (a, lsb, len) -> ext (ev a) ~lsb ~len
      | Par a -> par (ev a)
      | Rev (a, n) -> rev (ev a) n
      | Idx (t, i) ->
          let i = ev i in
          C.uresize (leaf.idx t i) 16
      | Pin p -> word1 (leaf.pin p)
      | Ev e -> word1 (leaf.ev e)
    in
    ev x

  (* a register's new value: the low r_width bits *)
  let set (r : reg) v = C.uresize (C.sel_bottom v r.r_width) 16

  (* the CRC step (Crc r spec e n): the state r over the low n bits of e,
     fed first to last in the spec's order (lsb: bit 0 first; else bit
     n - 1 first), width <= 16. The barrel's CRC op (Bisa_sem.crc), byte
     by byte (n up to 16: the low byte's n bits then the rest, or MSB
     first: the high part first) *)
  let crc (c : crc) ~state v n =
    if n < 1 || n > 16 then invalid_arg "Core_eval: Crc n";
    if c.width < 1 || c.width > 16 then invalid_arg "Core_eval: Crc width (> 16: C11, open)";
    (* the chip table entry: the poly MSB-aligned in 32 bits (narrow: the high half) *)
    let poly32 = C.of_int ~width:32 ((c.poly lsl (32 - c.width)) land 0xFFFFFFFF) in
    (* the narrow state: MSB-aligned (msb) or as is (lsb, reflected) in 16 bits *)
    let st = if c.lsb then state else C.(log_shift sll state (of_int ~width:5 (16 - c.width))) in
    let step st ~byte ~bits =
      let rb = C.uresize byte 16 in
      let nm1 = C.of_int ~width:3 (bits - 1) in
      fst (S.crc ~wide:C.gnd ~poly32 ~rd:st ~rd1:(k16 0) ~rb ~nm1 ~lsb:(C.of_bool c.lsb) ~hi:C.gnd)
    in
    (* the barrel's CRC feeds the byte's bits: lsb from bit 0 up; msb from
       bit nm1 down (its byte's low bits+1, MSB first) *)
    let chunks =
      (* (lsb of the chunk, bits) in feed order *)
      if c.lsb then if n <= 8 then [ (0, n) ] else [ (0, 8); (8, n - 8) ]
      else if n <= 8 then [ (0, n) ]
      else [ (8, n - 8); (0, 8) ]
    in
    let st =
      List.fold_left (fun st (lo, bits) -> step st ~byte:(C.select (C.log_shift C.srl v (C.of_int ~width:4 lo)) 7 0) ~bits) st chunks
    in
    if c.lsb then C.(st &: k16 ((1 lsl c.width) - 1)) else C.(log_shift srl st (of_int ~width:5 (16 - c.width)))
end
