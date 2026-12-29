(* ISA A's data semantics over symbolic words (Smt terms): the ALU, the
   condition codes and the CRC step. The one place verif/tv takes the
   meaning of an op from. Today it is compile/barrel_check.ml's
   interpreter (its [alu], case for case, made symbolic; the differential
   test [selftest] checks the two agree on random operands); the CRC op,
   which barrel_check leaves as a hash, follows bisa.ml section 3's text.
   When hw/src/bisa_spec.ml lands (the RTL refines it, layer 1), replace
   this module's body by an instance of it: the signature below is what
   the checker uses. *)
module S = Jsverif.Smt
module B = Js_asic.Bisa

type flags = { z : S.t; c : S.t; n : S.t; p : S.t } (* 1-bit terms *)

module type SEM = sig
  (* rd's new value (None: not written) and the flags *)
  val alu : B.alu -> rd:S.t -> a:S.t -> b:S.t -> aux:int -> flags -> S.t option * flags
  val cc : flags -> B.cc -> S.t

  (* CRC rd(:rd+1) over n bits of rb's low (hi: high) byte; [width] and
     [poly] the table entry; [acc] 16 bits, or 32 (rd high) when wide *)
  val crc : width:int -> poly:int -> acc:S.t -> rb:S.t -> n:int -> lsb:bool -> hi:bool -> S.t
  (* [acc]: 16 bits, or 32 (rd high, rd+1 low) for a wide op *)
end

let w16 = 16
let k16 v = S.of_int ~width:16 v

let zn fl v = { fl with z = S.eq v (k16 0); n = S.bit v 15 }

(* bit reversal of a term *)
let rev t = S.concat_list (List.init t.S.width (fun i -> S.bit t i))

module Barrel_check_sem : SEM = struct
  let cc fl (c : B.cc) =
    match c with Always -> S.tru | Z -> fl.z | NZ -> S.bnot fl.z | C -> fl.c | NC -> S.bnot fl.c | N -> fl.n | NP -> S.bnot fl.p | P -> fl.p

  let mask n = if n >= 16 then 0xFFFF else (1 lsl n) - 1

  let alu (f : B.alu) ~rd ~a ~b ~aux fl =
    let z17 x = S.zext x 17 in
    match f with
    | ADD | ADDC ->
        let cin = if f = ADDC then S.zext fl.c 17 else S.zero 17 in
        let v = S.add (S.add (z17 a) (z17 b)) cin in
        let r = S.extract v 15 0 in
        let fl' = zn { fl with c = S.bit v 16 } r in
        (* ADDC SUBC CMPC chain Z (bisa.ml section 3) *)
        (Some r, if f = ADDC then { fl' with z = S.band fl.z fl'.z } else fl')
    | SUB | SUBC | CMP ->
        let cin = if f = SUBC then S.zext fl.c 17 else S.zero 17 in
        let v = S.sub (S.sub (z17 a) (z17 b)) cin in
        let r = S.extract v 15 0 in
        let fl' = zn { fl with c = S.bit v 16 } r in
        ((if f = CMP then None else Some r), if f = SUBC then { fl' with z = S.band fl.z fl'.z } else fl')
    | CMPC ->
        let v = S.sub (S.sub (z17 a) (z17 b)) (S.zext fl.c 17) in
        let r = S.extract v 15 0 in
        let fl' = zn { fl with c = S.bit v 16 } r in
        (None, { fl' with z = S.band fl.z fl'.z })
    | AND -> let v = S.and_ a b in (Some v, zn fl v)
    | OR -> let v = S.or_ a b in (Some v, zn fl v)
    | XOR -> let v = S.xor a b in (Some v, zn fl v)
    | ANDN -> let v = S.and_ a (S.not_ b) in (Some v, zn fl v)
    | MOV -> (Some a, zn fl a)
    | SHL ->
        (* Bisa rev 2: by b's low 4 bits; C = the last bit out *)
        let k = S.and_ b (k16 15) in
        let wide = S.shl (S.zext a 32) (S.zext k 32) in
        let v = S.extract wide 15 0 in
        let c = S.band (S.neq k (k16 0)) (S.bit wide 16) in
        (Some v, zn { fl with c } v)
    | SHR | SAR ->
        let k = S.and_ b (k16 15) in
        let top = if f = SAR then S.bit a 15 else S.fls in
        let a33 = S.concat_list [ S.concat_list (List.init 16 (fun _ -> top)); a; S.fls ] in
        let sh = S.lshr a33 (S.zext k 33) in
        let v = S.extract sh 16 1 in
        let c = S.band (S.neq k (k16 0)) (S.bit sh 0) in
        (Some v, zn { fl with c } v)
    | TST -> (None, zn fl (S.and_ a b))
    | SEL -> (Some (S.ite (if aux land 1 = 1 then fl.c else fl.z) a b), fl)
    | SET -> (Some (S.ite (cc fl (B.cc_of (aux land 7))) (k16 1) (k16 0)), fl)
    | EXT ->
        let pos = aux land 15 and len = (aux lsr 4) + 1 in
        let v = S.and_ (S.lshr a (k16 pos)) (k16 (mask len)) in
        (Some v, zn fl v)
    | INS ->
        let pos = aux land 15 and len = (aux lsr 4) + 1 in
        let m = (mask len lsl pos) land 0xFFFF in
        let v = S.or_ (S.and_ rd (k16 (lnot m land 0xFFFF))) (S.and_ (S.shl a (k16 pos)) (k16 m)) in
        (Some v, zn fl v)
    | BREV ->
        let n = (aux land 15) + 1 in
        let v = S.concat_list (List.init 16 (fun i -> let j = 15 - i in if j < n then S.bit a (n - 1 - j) else S.fls)) in
        (Some v, zn fl v)
    | PAR ->
        let v = S.zext (S.parity a) 16 in
        (Some v, { fl with z = S.eq v (k16 0) })

  (* bisa.ml section 3, as the RTL builds it (barrel.ml crc_steps): a
     32-bit engine; wide: the state rd:rd+1 (rd the high half), narrow: rd
     at the top (msb) or rd reversed at the top (lsb); the poly entry
     MSB-aligned in 32 bits (narrow: its high half); step k = 1..n feeds
     byte bit 8 - k (lsb: of the reversed byte, so its low n bits LSB
     first): c = s xor b << 31; s = c << 1 xor (c[31] ? poly : 0); lsb
     reverses the state back. [acc]: 16 bits (rd) or 32 (rd:rd+1). *)
  let crc ~width ~poly ~acc ~rb ~n ~lsb ~hi =
    let wide = acc.S.width = 32 in
    let p32 = (poly lsl (32 - width)) land 0xFFFFFFFF in
    let p32 = if wide then p32 else p32 land 0xFFFF0000 in
    let pv = S.of_int ~width:32 p32 in
    let s32 = if wide then acc else if lsb then S.concat (S.zero 16) acc else S.concat acc (S.zero 16) in
    let s0 = if lsb then rev s32 else s32 in
    let byte = if hi then S.extract rb 15 8 else S.extract rb 7 0 in
    let byte = if lsb then rev byte else byte in
    let s = ref s0 in
    for k = 1 to n do
      let c = S.xor !s (S.concat (S.bit byte (8 - k)) (S.zero 31)) in
      let sh = S.shl c (S.of_int ~width:32 1) in
      s := S.ite (S.bit c 31) (S.xor sh pv) sh
    done;
    let out = if lsb then rev !s else !s in
    if wide then out else if lsb then S.extract out 15 0 else S.extract out 31 16
end

module Sem : SEM = Barrel_check_sem

(* ---- the differential test against barrel_check's interpreter ---- *)

let selftest () =
  let module Bc = Jscompile.Barrel_check in
  let rnd = Random.State.make [| 7 |] in
  let bad = ref [] in
  let ops = B.alu_ops in
  for _ = 1 to 400 do
    List.iter
      (fun f ->
        let a = Random.State.int rnd 0x10000 and b = (if Random.State.bool rnd then Random.State.int rnd 20 else Random.State.int rnd 0x10000) in
        let rd0 = Random.State.int rnd 0x10000 in
        let aux = match (f : B.alu) with EXT | INS -> Random.State.int rnd 256 | BREV -> Random.State.int rnd 16 | SEL -> Random.State.int rnd 2 | SET -> Random.State.int rnd 8 | _ -> 0 in
        let z = Random.State.bool rnd and c = Random.State.bool rnd and n = Random.State.bool rnd and p = Random.State.bool rnd in
        let s : Bc.st =
          { ops = [||]; r = [| a; b; rd0; 0; 0; 0; 0; 0 |]; z; c; n; p; pc = 0; lr = 0; page = Hashtbl.create 1; ons = Array.make 4 None; draws = 0; seed = 0;
            log = Buffer.create 1; crc_wide = (fun _ -> false) }
        in
        Bc.alu s f 2 0 b aux;
        (* CMP CMPC TST write no register: barrel_check leaves rd as it was *)
        let fl = { z = S.of_bool z; c = S.of_bool c; n = S.of_bool n; p = S.of_bool p } in
        let r, fl' = Sem.alu f ~rd:(k16 rd0) ~a:(k16 a) ~b:(k16 b) ~aux fl in
        let rv = match r with Some v -> Option.get (S.to_int v) | None -> rd0 in
        let fb x = Option.get (S.to_bool x) in
        let flags_ok =
          (* barrel_check sets Z N on PAR differently (Z only): compare what both define *)
          fb fl'.z = s.z && fb fl'.c = s.c && (f = PAR || fb fl'.n = s.n)
        in
        if rv <> s.r.(2) || not flags_ok then
          bad := Printf.sprintf "%s a=%d b=%d aux=%d: sym %d z%b c%b n%b, interp %d z%b c%b n%b" (B.alu_name f) a b aux rv (fb fl'.z) (fb fl'.c) (fb fl'.n) s.r.(2) s.z s.c s.n :: !bad)
      ops
  done;
  List.rev !bad
