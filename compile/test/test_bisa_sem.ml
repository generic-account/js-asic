(* Regression tests for the three divergences the duplicated ISA
   semantics hid (docs/single-source.md, findings):
   1. a wide CRC's state is rd+1 (high) : rd (low) (TV had them swapped);
   2. ADDC and SUBC chain Z, like CMPC (barrel_check did not);
   3. the I form of SEL SET EXT INS BREV carries aux in imm16 (decode_a
      gave aux = 0, the RTL reads imm16): encode/decode round trip. *)
module B = Js_asic.Bisa
module Sem = Js_asic.Bisa_sem.Make (Hardcaml.Bits)
module Bt = Hardcaml.Bits

let fails = ref 0
let check name ok = if not ok then (incr fails; Printf.printf "FAIL %s\n" name)
let k = Sem.k16
let i b = Bt.to_int b
let fl ?(z = false) ?(c = false) () : Sem.flags = { z = Bt.of_bool z; c = Bt.of_bool c; n = Bt.gnd; p = Bt.gnd }

(* 2. Z chains through ADDC / SUBC / CMPC; not through ADD / SUB / CMP *)
let () =
  List.iter
    (fun (f : B.alu) ->
      let chain = match f with ADDC | SUBC | CMPC -> true | _ -> false in
      (* a zero result with Z clear before: Z stays clear only when chained *)
      let _, f0 = Sem.alu f ~rd:(k 0) ~a:(k 0) ~b:(k 0) ~aux:0 (fl ~z:false ()) in
      check (Printf.sprintf "%s: Z after a zero result, Z was 0" (B.alu_name f)) (Bt.to_bool f0.z = not chain);
      let _, f1 = Sem.alu f ~rd:(k 0) ~a:(k 0) ~b:(k 0) ~aux:0 (fl ~z:true ()) in
      check (Printf.sprintf "%s: Z after a zero result, Z was 1" (B.alu_name f)) (Bt.to_bool f1.z))
    [ ADD; ADDC; SUB; SUBC; CMP; CMPC ];
  (* a 32-bit add as ADD lo; ADDC hi: Z of the pair *)
  let r, f1 = Sem.alu ADD ~rd:(k 0) ~a:(k 0x0001) ~b:(k 0xFFFF) ~aux:0 (fl ()) in
  let _, f2 = Sem.alu ADDC ~rd:(k 0) ~a:(k 0x0000) ~b:(k 0x0000) ~aux:0 f1 in
  check "ADD/ADDC pair 0x0000FFFF + 1: low 0, carry, pair not zero" (i (Option.get r) = 0 && Bt.to_bool f1.c && not (Bt.to_bool f2.z))

(* 1. CRC-32 (MSB first, poly 0x04C11DB7) of one byte, state in rd+1:rd *)
let crc32_ref state byte =
  let s = ref state in
  for b = 7 downto 0 do
    let top = (!s lsr 31) land 1 lxor ((byte lsr b) land 1) in
    s := ((!s lsl 1) land 0xFFFFFFFF) lxor if top = 1 then 0x04C11DB7 else 0
  done;
  !s

let () =
  let st = Random.State.make [| 11 |] in
  for _ = 1 to 200 do
    let state = Random.State.bits st land 0xFFFFFFFF and byte = Random.State.int st 256 in
    let lo, hi = Sem.crc ~wide:true ~poly32:0x04C11DB7 ~rd:(k (state land 0xFFFF)) ~rd1:(k (state lsr 16)) ~rb:(k byte) ~n:8 ~lsb:false ~hi:false in
    let want = crc32_ref state byte in
    check (Printf.sprintf "wide CRC state %08x byte %02x" state byte) (i lo = want land 0xFFFF && i hi = want lsr 16)
  done

(* 3. ALU encode/decode round trip, both forms; an I-form aux op's aux is its immediate *)
let () =
  let st = Random.State.make [| 13 |] in
  List.iter
    (fun f ->
      for _ = 1 to 50 do
        let rd = Random.State.int st 8 and ra = Random.State.int st 8 and imm = Random.State.int st 0x10000 in
        let aux = if B.takes_aux f then imm else 0 in
        let oi = B.Alu { f; rd; ra; b = I imm; aux } in
        check (Printf.sprintf "%s I round trip" (B.alu_name f)) (B.decode_a (B.encode_a oi) = oi);
        let w = B.encode_a oi in
        (match B.decode_a w with
        | Alu { aux = a; b = I m; _ } -> check (Printf.sprintf "%s I aux = imm16" (B.alu_name f)) (a = (if B.takes_aux f then m else 0) && m = w land 0xFFFF)
        | _ -> check "I decodes to ALU" false);
        let orr = B.Alu { f; rd; ra; b = R (Random.State.int st 8); aux = Random.State.int st 0x10000 } in
        check (Printf.sprintf "%s R round trip" (B.alu_name f)) (B.decode_a (B.encode_a orr) = orr)
      done)
    B.alu_ops;
  (* an I-form aux op whose aux is not its immediate does not encode *)
  check "EXT I with aux <> imm refused" (match B.encode_a (Alu { f = EXT; rd = 0; ra = 0; b = I 5; aux = 0 }) with _ -> false | exception Invalid_argument _ -> true)

let () =
  if !fails = 0 then print_endline "test_bisa_sem: ok" else (Printf.printf "test_bisa_sem: %d failures\n" !fails; exit 1)
