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
     register the high half).

   Every operand is a domain value, the instruction's fields included
   (aux, counts, flags of the op, the CRC table entry): in the RTL proof
   the word is symbolic. Callers with concrete fields pass constants
   ([k], [b1]); Bits and Smt fold them. *)

module Make (C : Hardcaml.Comb.S) = struct
  type t = C.t
  type flags = { z : t; c : t; n : t; p : t }

  let k w v = C.of_int ~width:w (v land ((1 lsl w) - 1))
  let k16 v = k 16 v
  let b1 b = C.of_bool b
  let zn fl v = { fl with z = C.(v ==:. 0); n = C.msb v }

  (* the 16-bit mask of the low n bits, n (any width) 0..16 *)
  let mask16 n = C.(select (log_shift sll (one 32) (uresize n 5) -:. 1) 15 0)

  (* cc by its 3-bit code (Bisa.cc_code) *)
  let cc_code fl code = C.(mux code [ vdd; fl.z; ~:(fl.z); fl.c; ~:(fl.c); fl.n; fl.p; ~:(fl.p) ])
  let cc fl (c : Bisa.cc) = cc_code fl (k 3 (Bisa.cc_code c))

  (* the low n bits of v (16 bits) reversed, n (5 bits) 1..16 *)
  let brev ~n v = C.(log_shift srl (reverse v) (k 5 16 -: uresize n 5))

  (* rd's new value (None: not written) and the flags; [b] is rb's value
     or the immediate, [rd] rd's old value (INS), [aux] word bits 15:0 *)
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
    let pos = select aux 3 0 and len = uresize (select aux 7 4) 5 +:. 1 in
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
    | SEL -> (Some (mux2 (mux2 (bit aux 0) fl.c fl.z) a b), fl)
    | SET -> (Some (uresize (cc_code fl (select aux 2 0)) 16), fl)
    | EXT -> logic (log_shift srl a pos &: mask16 len)
    | INS ->
        let m = log_shift sll (mask16 len) pos in
        logic ((rd &: ~:m) |: (log_shift sll a pos &: m))
    | BREV -> logic (brev ~n:(uresize (select aux 3 0) 5 +:. 1) a)
    | PAR ->
        let v = uresize (reduce ~f:( ^: ) (bits_lsb a)) 16 in
        (Some v, { fl with z = v ==:. 0 })

  (* CRC rd (wide: rd+1 high : rd low) over nm1 + 1 bits (nm1: 3 bits) of
     rb's low (hi: high) byte with the chip table entry [poly32] (32 bits,
     MSB-aligned; a narrow op uses its high half); wide, lsb, hi: 1 bit.
     The RTL's form (barrel.ml crc_steps): a 32-bit engine, the narrow
     state at the top (msb) or reversed at the top (lsb); step k = 1..n
     feeds byte bit 8 - k (lsb: of the reversed byte, so its low n bits
     LSB first): c = s xor b << 31; s = c << 1 xor (c[31] ? poly : 0); lsb
     reverses the state back. Returns rd's and rd+1's new values (rd+1
     unchanged when narrow). *)
  let crc ~wide ~poly32 ~rd ~rd1 ~rb ~nm1 ~lsb ~hi =
    let reflect = lsb and high = hi in
    let open C in
    let pv = mux2 wide poly32 (poly32 &: of_int ~width:32 0xFFFF0000) in
    let s32 = mux2 wide (rd1 @: rd) (mux2 reflect (zero 16 @: rd) (rd @: zero 16)) in
    let s0 = mux2 reflect (reverse s32) s32 in
    let byte = mux2 high (select rb 15 8) (select rb 7 0) in
    let byte = mux2 reflect (reverse byte) byte in
    let s = ref s0 in
    for k = 1 to 8 do
      let c = !s ^: (bit byte (8 - k) @: zero 31) in
      let sh = sll c 1 in
      s := mux2 (nm1 >=:. k - 1) (mux2 (msb c) (sh ^: pv) sh) !s
    done;
    let out = mux2 reflect (reverse !s) !s in
    (mux2 wide (select out 15 0) (mux2 reflect (select out 15 0) (select out 31 16)), mux2 wide (select out 31 16) rd1)

  (* BEQI BNEI BLTUI: taken; imm the 8-bit field *)
  let bi (kind : Bisa.bi) a ~imm =
    let open C in
    let i = uresize imm 16 in
    match kind with Beq -> a ==: i | Bne -> a <>: i | Bltu -> a <: i

  (* DBNZ: ra's new value, taken *)
  let dbnz a =
    let v = C.(a -: k16 1) in
    (v, C.(v <>:. 0))

  (* OUT / OUTC: the word as the port gets it, wire order (LSB first):
     the low n bits of r (n: 5 bits, 1..16), reversed with msb (1 bit) *)
  let out_word ~msb ~n r = C.mux2 msb (brev ~n r) C.(r &: mask16 n)

  (* IN / INC: the port's q (first bit at q[16 - n]) as the op returns it:
     lsb q >> (16 - n); msb: q reversed, the low n bits; raw: q *)
  let align ~msb ~raw ~n q =
    C.mux2 raw q (C.mux2 msb C.(reverse q &: mask16 n) C.(log_shift srl q (k 5 16 -: uresize n 5)))

  let align_of (al : Bisa.align) ~n q = align ~msb:(b1 (al = Msb)) ~raw:(b1 (al = Raw)) ~n q

  (* [event_src]: a 7-bit event source's level (bisa.ml section 1's
     table, decoded by Bisa.decode_src): [txr] [rxv] [event] [pin_low] one
     bit per port, [data] [room] per channel, [level] [fired] per cond
     entry, [treached] the thread's T reached *)
  let event_src ?(thr = C.zero Bisa.thr_channels) ~txr ~rxv ~event ~pin_low ~data ~room ~level ~fired ~treached src =
    let b v i = if i < C.width v then C.bit v i else C.gnd in
    C.mux src
      (List.init 128 (fun s ->
         match Bisa.decode_src s with
         | S_txr p -> b txr p
         | S_rxv p -> b rxv p
         | S_event p -> b event p
         | S_data c -> b data c
         | S_room c -> b room c
         | S_thr j -> b thr j
         | S_pin_low p -> b pin_low p
         | S_level k -> b level k
         | S_fired k -> b fired k
         | S_t -> treached
         | S_always -> C.vdd
         | S_never | S_free -> C.gnd))

  (* Channels (bisa.ml section 3, "Memory", "Channel cursor", "Byte
     rings"; version 6). The ring state is bchan.ml's (the spec of record
     for the pointers, the take cursor and the thresholds); these are the
     op's data: *)
  (* CHK, every sub-op: Z := the thread's empty, C := has room, before
     the op ([data]: the thread's view) *)
  let chk_flags fl ~data ~room = { fl with z = C.( ~: ) data; c = room }

  (* a byte ring ([bytes]: the channel's bytes bit, [lane]: the byte's
     pointer bit 0): the word a thread POP (OUTC) gets from the ring word
     [w] *)
  let ring_pop ~bytes ~lane w = C.(mux2 bytes (uresize (mux2 lane (select w 15 8) (select w 7 0)) 16) w)

  (* the word a PUSH (INC) of [v] writes, and its bit mask (1: written) *)
  let ring_push ~bytes v = C.(mux2 bytes (select v 7 0 @: select v 7 0) v)
  let ring_mask ~bytes ~lane = C.(mux2 bytes (mux2 lane (of_int ~width:16 0xFF00) (of_int ~width:16 0x00FF)) (ones 16))

  (* the host window: the byte a read gets from the head word [w] ([odd]:
     address bit 0), and the word a push writes from the staged even byte
     and the odd byte *)
  let ring_host_read ~bytes ~lane ~odd w =
    C.(mux2 (mux2 bytes lane odd) (select w 15 8) (select w 7 0) &: repeat (~:(bytes &: odd)) 8)
  let ring_host_push ~bytes ~staged ~byte = C.(mux2 bytes (staged @: staged) (byte @: staged))
end

(* the bit count of OUT / IN with n from register rs: rs[3:0] - 1 is what
   W sends, so 0 means 16 *)
let count_of_reg v = ((v - 1) land 15) + 1
