(* ISA A's data semantics (bisa.ml section 3) as one definition over a
   value domain: the ALU (result and flags), the condition codes, the
   CRC op, the immediate-compare branches, DBNZ, OUT's wire word and IN's
   alignment. A functor over Hardcaml's Comb.S, so the same text is

   - [Make (Hardcaml.Bits)]: concrete, compile/barrel_check.ml's
     interpreter;
   - [Make (Jsverif.Smt_comb)]: symbolic (SMT terms), verif/tv's ISA
     executor (verif/tv/isa_sem.ml);
   - [Make (Hardcaml.Signal)]: logic, the reference the barrel RTL is
     proven to refine instruction by instruction (r4-hwformal).

   Nothing else in the repo may define what an ALU op, a cc, the CRC op
   or IN's alignment computes (docs/single-source.md). Words are 16 bits,
   flags 1 bit. Where section 3 is silent the rule is written here and in
   bisa.ml, and follows the RTL:
   - ADDC, SUBC and CMPC chain Z (Z := Z and the result is 0); C is the
     carry (ADD, ADDC) or the borrow (SUB, SUBC, CMP, CMPC);
   - EXT, INS and BREV set Z N; SEL, SET write no flags; PAR sets Z
     only (Z = even parity); TST, CMP, CMPC write no register;
   - SHL SHR SAR shift by b's low 4 bits; C = the last bit out (0 for a
     shift by 0);
   - the aux of an op that takes one (SEL SET EXT INS BREV) is word bits
     15:0 in both forms (Bisa.decode_a gives it as [aux]);
   - a wide CRC's state is rd+1 (high) : rd (low) (section 1: the odd
     register the high half). *)

module Make (C : Hardcaml.Comb.S) = struct
  type t = C.t
  type flags = { z : t; c : t; n : t; p : t }

  let k16 v = C.of_int ~width:16 (v land 0xFFFF)
  let mask n = if n >= 16 then 0xFFFF else (1 lsl n) - 1
  let zn fl v = { fl with z = C.(v ==:. 0); n = C.msb v }

  let cc fl (c : Bisa.cc) =
    match c with
    | Always -> C.vdd
    | Z -> fl.z
    | NZ -> C.( ~: ) fl.z
    | C -> fl.c
    | NC -> C.( ~: ) fl.c
    | N -> fl.n
    | P -> fl.p
    | NP -> C.( ~: ) fl.p

  (* the low n bits of v reversed, as 16 bits *)
  let brev n v = C.uresize (C.reverse (C.select v (n - 1) 0)) 16

  (* rd's new value (None: not written) and the flags; [b] is rb's value
     or the immediate, [rd] rd's old value (INS) *)
  let alu (f : Bisa.alu) ~rd ~a ~b ~aux fl : t option * flags =
    let open C in
    let z17 x = uresize x 17 in
    let arith ~sub ~cin ~chain =
      let cin = if cin then uresize fl.c 17 else zero 17 in
      let v = if sub then z17 a -: z17 b -: cin else z17 a +: z17 b +: cin in
      let r = select v 15 0 in
      let fl' = zn { fl with c = bit v 16 } r in
      (r, if chain then { fl' with z = fl.z &: fl'.z } else fl')
    in
    let logic v = (Some v, zn fl v) in
    let shift_amount = select b 3 0 in
    let nz_amount = shift_amount <>:. 0 in
    match f with
    | ADD -> let r, fl = arith ~sub:false ~cin:false ~chain:false in (Some r, fl)
    | ADDC -> let r, fl = arith ~sub:false ~cin:true ~chain:true in (Some r, fl)
    | SUB -> let r, fl = arith ~sub:true ~cin:false ~chain:false in (Some r, fl)
    | SUBC -> let r, fl = arith ~sub:true ~cin:true ~chain:true in (Some r, fl)
    | CMP -> let _, fl = arith ~sub:true ~cin:false ~chain:false in (None, fl)
    | CMPC -> let _, fl = arith ~sub:true ~cin:true ~chain:true in (None, fl)
    | AND -> logic (a &: b)
    | OR -> logic (a |: b)
    | XOR -> logic (a ^: b)
    | ANDN -> logic (a &: ~:b)
    | MOV -> logic a
    | TST -> (None, zn fl (a &: b))
    | SHL ->
        let w = log_shift sll (uresize a 32) shift_amount in
        let v = select w 15 0 in
        (Some v, zn { fl with c = nz_amount &: bit w 16 } v)
    | SHR | SAR ->
        let top = if f = SAR then msb a else gnd in
        let a33 = concat_msb [ repeat top 16; a; gnd ] in
        let sh = log_shift srl a33 shift_amount in
        let v = select sh 16 1 in
        (Some v, zn { fl with c = nz_amount &: bit sh 0 } v)
    | SEL -> (Some (mux2 (if aux land 1 = 1 then fl.c else fl.z) a b), fl)
    | SET -> (Some (uresize (cc fl (Bisa.cc_of (aux land 7))) 16), fl)
    | EXT ->
        let pos = aux land 15 and len = ((aux lsr 4) land 15) + 1 in
        logic (srl a pos &: k16 (mask len))
    | INS ->
        let pos = aux land 15 and len = ((aux lsr 4) land 15) + 1 in
        let m = (mask len lsl pos) land 0xFFFF in
        logic ((rd &: k16 (lnot m)) |: (sll a pos &: k16 m))
    | BREV -> logic (brev ((aux land 15) + 1) a)
    | PAR ->
        let v = uresize (reduce ~f:( ^: ) (bits_lsb a)) 16 in
        (Some v, { fl with z = v ==:. 0 })

  (* CRC rd (wide: rd+1 high : rd low) over n bits of rb's low (hi: high)
     byte with the chip table entry [poly32] (32 bits, MSB-aligned; a
     narrow op uses its high half). The RTL's form (barrel.ml crc_steps):
     a 32-bit engine, the narrow state at the top (msb) or reversed at the
     top (lsb); step k = 1..n feeds byte bit 8 - k (lsb: of the reversed
     byte, so its low n bits LSB first): c = s xor b << 31; s = c << 1
     xor (c[31] ? poly : 0); lsb reverses the state back. Returns rd's
     and rd+1's new values (rd+1 unchanged when narrow). *)
  let crc ~wide ~poly32 ~rd ~rd1 ~rb ~n ~lsb ~hi =
    let reflect = lsb and high = hi in
    let open C in
    let pv = of_int ~width:32 (if wide then poly32 land 0xFFFFFFFF else poly32 land 0xFFFF0000) in
    let s32 = if wide then rd1 @: rd else if reflect then zero 16 @: rd else rd @: zero 16 in
    let s0 = if reflect then reverse s32 else s32 in
    let byte = if high then select rb 15 8 else select rb 7 0 in
    let byte = if reflect then reverse byte else byte in
    let s = ref s0 in
    for k = 1 to n do
      let c = !s ^: (bit byte (8 - k) @: zero 31) in
      let sh = sll c 1 in
      s := mux2 (msb c) (sh ^: pv) sh
    done;
    let out = if reflect then reverse !s else !s in
    if wide then (select out 15 0, select out 31 16)
    else ((if reflect then select out 15 0 else select out 31 16), rd1)

  (* BEQI BNEI BLTUI: taken *)
  let bi (kind : Bisa.bi) a imm =
    let open C in
    let i = k16 imm in
    match kind with Beq -> a ==: i | Bne -> a <>: i | Bltu -> a <: i

  (* DBNZ: ra's new value, taken *)
  let dbnz a =
    let v = C.(a -: k16 1) in
    (v, C.(v <>:. 0))

  (* OUT / OUTC: the word as the port gets it, wire order (LSB first):
     the low n bits of r, reversed with msb *)
  let out_word ~msb ~n r = if msb then brev n r else C.(r &: k16 (mask n))

  (* IN / INC: the port's q (first bit at q[16 - n]) as the op returns it *)
  let align (al : Bisa.align) ~n q =
    match al with Lsb -> C.srl q (16 - n) | Msb -> C.(brev 16 q &: k16 (mask n)) | Raw -> q
end

(* the bit count of OUT / IN with n from register rs: rs[3:0] - 1 is what
   W sends, so 0 means 16 *)
let count_of_reg v = ((v - 1) land 15) + 1
