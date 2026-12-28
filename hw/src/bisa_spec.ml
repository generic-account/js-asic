(* ISA A's data semantics, the one executable definition (bisa.ml section
   3's text, made exact): the ALU ops, the condition codes, the CRC step
   and the event-source map. A functor over a value domain, Hardcaml's
   [Comb.S]:
   - [Make (Signal)]: the reference the barrel RTL is proven against, one
     instruction at a time (bisa_step.ml, barrel_isa_props.ml,
     formal/barrel_isa.sby; docs/verification.md layer 1);
   - [Make (Bits)]: concrete values, for interpreters
     (compile/barrel_check.ml);
   - [Make (Comb.Make (smt primitives))]: symbolic terms, for translation
     validation (verif/tv/isa_sem.ml).
   Written from the ISA text, not from the RTL. Where the text leaves a
   detail open, the choice is marked "choice".

   ALU (rd := a f b; flags Z C N P, P is never an ALU flag):
   - ADD: C = carry out. ADDC: + C. SUB / CMP: a - b, C = borrow (a < b
     unsigned). SUBC / CMPC: a - b - C, C = borrow. ADDC SUBC CMPC chain Z
     (Z := old Z and result = 0). CMP CMPC TST write no register.
   - AND OR XOR ANDN MOV TST, EXT INS BREV: Z N of the result; C kept.
   - SHL SHR SAR by k = b's low 4 bits; C = the last bit shifted out
     (choice: k = 0 shifts none out, C := 0); Z N.
   - SEL: rd := (aux0 ? C : Z) ? a : b. SET: rd := cc(aux 2:0) ? 1 : 0.
     Neither writes flags.
   - EXT: rd := (a >> pos) & mask(len); INS: rd[pos +: len] := a[len-1:0]
     (bits past 15 dropped); pos = aux 3:0, len = aux 7:4 + 1. BREV: rd :=
     a's low n bits reversed, n = aux 3:0 + 1.
   - PAR: rd := xor of a's bits; Z := (rd = 0) (even); C N kept.
   - The I form has no aux (Bisa.decode_a: aux = 0).

   CRC (one step of n = 1..8 bits of a byte): over an R-bit state, R = 16
   (rd) or 32 (wide: rd+1 high, rd low; Bisa section 1), and the table
   entry P (32 bits, MSB-aligned; R = 16: its high half).
   - MSB first (lsb = 0): the byte's top n bits, bit 7 first; per bit b:
     c := s xor (b << R-1); s := (c << 1) xor (c[R-1] ? P : 0).
   - LSB first (lsb = 1, the reflected form): the byte's low n bits, bit 0
     first; per bit b: c := s xor b; s := (c >> 1) xor (c[0] ? rev P : 0).

   Event sources (7 bits, Bisa section 1), from the levels the chip gives. *)
open! Base
open Hardcaml
module B = Bisa

module Make (C : Comb.S) = struct
  open C

  type flags =
    { z : t
    ; c : t
    ; n : t
    ; p : t
    }

  let k16 v = of_int ~width:16 v
  let zn fl v = { fl with z = v ==:. 0; n = msb v }

  (* cc by its 3-bit code (Bisa.cc_code) *)
  let cc_code fl code = mux code [ vdd; fl.z; ~:(fl.z); fl.c; ~:(fl.c); fl.n; fl.p; ~:(fl.p) ]
  let cc fl (x : B.cc) = cc_code fl (of_int ~width:3 (B.cc_code x))

  (* a 16-bit mask of [len] ones, len = 1..16 (5 bits) *)
  let mask len = concat_msb (List.rev (List.init 16 ~f:(fun j -> len >:. j)))

  (* shifts by a symbolic amount, bit by bit: x[j] moves to j + k / j - k *)
  let shl x k = concat_msb (List.rev (List.init 16 ~f:(fun j -> mux k (List.init 16 ~f:(fun m -> if j - m >= 0 then bit x (j - m) else gnd)))))
  let shr ~fill x k = concat_msb (List.rev (List.init 16 ~f:(fun j -> mux k (List.init 16 ~f:(fun m -> if j + m < 16 then bit x (j + m) else fill)))))

  (* the last bit out: SHL by k: a[16-k]; SHR / SAR: a[k-1]; k = 0: 0 *)
  let out_left a k = mux k (gnd :: List.init 15 ~f:(fun j -> bit a (15 - j)))
  let out_right a k = mux k (gnd :: List.init 15 ~f:(fun j -> bit a j))
  let parity x = List.fold (bits_lsb x) ~init:gnd ~f:( ^: )

  (* [alu f ~rd ~a ~b ~aux fl]: rd's new value (None: not written) and the
     flags; [aux] 16 bits (0 for the I form), [rd] the old value (INS) *)
  let alu (f : B.alu) ~rd ~a ~b ~aux fl =
    let a17 = uresize a 17
    and b17 = uresize b 17 in
    let lo v = sel_bottom v 16 in
    let k = sel_bottom b 4 in
    let pos = select aux 3 0
    and len = uresize (select aux 7 4) 5 +:. 1 in
    let chain fl' = { fl' with z = fl.z &: fl'.z } in
    match f with
    | ADD ->
      let v = a17 +: b17 in
      Some (lo v), zn { fl with c = msb v } (lo v)
    | ADDC ->
      let v = a17 +: b17 +: uresize fl.c 17 in
      Some (lo v), chain (zn { fl with c = msb v } (lo v))
    | SUB | CMP ->
      let v = a17 -: b17 in
      let fl' = zn { fl with c = a <: b } (lo v) in
      (match f with CMP -> None | _ -> Some (lo v)), fl'
    | SUBC | CMPC ->
      let v = a17 -: b17 -: uresize fl.c 17 in
      let fl' = chain (zn { fl with c = msb v } (lo v)) in
      (match f with CMPC -> None | _ -> Some (lo v)), fl'
    | AND -> let v = a &: b in Some v, zn fl v
    | OR -> let v = a |: b in Some v, zn fl v
    | XOR -> let v = a ^: b in Some v, zn fl v
    | ANDN -> let v = a &: ~:b in Some v, zn fl v
    | TST -> None, zn fl (a &: b)
    | MOV -> Some a, zn fl a
    | SHL -> let v = shl a k in Some v, zn { fl with c = out_left a k } v
    | SHR -> let v = shr ~fill:gnd a k in Some v, zn { fl with c = out_right a k } v
    | SAR -> let v = shr ~fill:(msb a) a k in Some v, zn { fl with c = out_right a k } v
    | SEL -> Some (mux2 (mux2 (lsb aux) fl.c fl.z) a b), fl
    | SET -> Some (uresize (cc_code fl (select aux 2 0)) 16), fl
    | EXT -> let v = shr ~fill:gnd a pos &: mask len in Some v, zn fl v
    | INS ->
      let m = shl (mask len) pos in
      let v = rd &: ~:m |: (shl a pos &: m) in
      Some v, zn fl v
    | BREV ->
      let nm1 = select aux 3 0 in
      (* bit j = a[n-1-j] for j < n *)
      let v =
        concat_msb
          (List.rev
             (List.init 16 ~f:(fun j -> mux nm1 (List.init 16 ~f:(fun m -> if j <= m then bit a (m - j) else gnd)))))
      in
      Some v, zn fl v
    | PAR ->
      let v = uresize (parity a) 16 in
      Some v, { fl with z = v ==:. 0 }
  ;;

  (* one CRC op over an R-bit [state] (R = width state, 16 or 32), entry
     [poly] (R bits, MSB-aligned), [byte] 8 bits, [nm1] = n - 1 (3 bits),
     [lsb] (1 bit) *)
  let crc ~state ~poly ~byte ~nm1 ~lsb:refl =
    let r = width state in
    let rpoly = reverse poly in
    let msb_first =
      List.fold (List.init 8 ~f:Fn.id) ~init:state ~f:(fun s k ->
        let c = s ^: (bit byte (7 - k) @: zero (r - 1)) in
        let s' = (sll c 1) ^: mux2 (msb c) poly (zero r) in
        mux2 (nm1 >=:. k) s' s)
    and lsb_first =
      List.fold (List.init 8 ~f:Fn.id) ~init:state ~f:(fun s k ->
        let c = s ^: uresize (bit byte k) r in
        let s' = (srl c 1) ^: mux2 (lsb c) rpoly (zero r) in
        mux2 (nm1 >=:. k) s' s)
    in
    mux2 refl lsb_first msb_first
  ;;

  (* the CRC op as the ISA has it: [lo] = rd, [hi] = rd+1 (wide only),
     [rb], [entry] the 32-bit table entry; returns (rd', rd+1') *)
  let crc_op ~wide ~lo ~hi ~rb ~entry ~nm1 ~lsb ~hi_byte =
    let byte = mux2 hi_byte (select rb 15 8) (select rb 7 0) in
    let w = crc ~state:(hi @: lo) ~poly:entry ~byte ~nm1 ~lsb in
    let n = crc ~state:lo ~poly:(select entry 31 16) ~byte ~nm1 ~lsb in
    mux2 wide (select w 15 0) n, mux2 wide (select w 31 16) hi
  ;;

  (* the event sources (7 bits) over the chip's levels: [txr] [rxv]
     [event] [pin_low] one bit per port (20), [data] [room] per channel
     (8), [level] [fired] per cond entry (8), [treached] the thread's T.
     Free sources read 0 (choice). *)
  let source ~txr ~rxv ~event ~pin_low ~data ~room ~level ~fired ~treached src =
    let kind = select src 6 5
    and idx = select src 4 0 in
    let by l = List.init 32 ~f:(fun j -> l j) in
    let b v j = if j < width v then bit v j else gnd in
    let ports v ~hi = by (fun j -> if j < 20 then b v j else hi j) in
    mux
      kind
      [ mux idx (ports txr ~hi:(fun j -> if j >= 24 then b data (j - 24) else gnd))
      ; mux idx (ports rxv ~hi:(fun j -> if j >= 24 then b room (j - 24) else gnd))
      ; mux
          idx
          (ports event ~hi:(fun j ->
             if j < 24 then b fired (j - 20) else if j = 24 then treached else if j = 25 then vdd else gnd))
      ; mux idx (ports pin_low ~hi:(fun j -> if j < 24 then b fired (j - 16) else b level (j - 24)))
      ]
  ;;
end

(* the source map above against Bisa's numbering *)
let () =
  assert (B.src_t = 88 && B.src_always = 89 && B.src_fired 0 = 84 && B.src_fired 4 = 116 && B.src_level 0 = 120);
  assert (B.src_port 3 2 = 67 && B.src_chan 2 1 = 58 && B.src_pin_low 5 = 101)
;;

module Bits_sem = Make (Bits)
