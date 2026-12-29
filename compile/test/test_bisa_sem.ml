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
      let _, f0 = Sem.alu f ~rd:(k 0) ~a:(k 0) ~b:(k 0) ~aux:(k 0) (fl ~z:false ()) in
      check (Printf.sprintf "%s: Z after a zero result, Z was 0" (B.alu_name f)) (Bt.to_bool f0.z = not chain);
      let _, f1 = Sem.alu f ~rd:(k 0) ~a:(k 0) ~b:(k 0) ~aux:(k 0) (fl ~z:true ()) in
      check (Printf.sprintf "%s: Z after a zero result, Z was 1" (B.alu_name f)) (Bt.to_bool f1.z))
    [ ADD; ADDC; SUB; SUBC; CMP; CMPC ];
  (* a 32-bit add as ADD lo; ADDC hi: Z of the pair *)
  let r, f1 = Sem.alu ADD ~rd:(k 0) ~a:(k 0x0001) ~b:(k 0xFFFF) ~aux:(k 0) (fl ()) in
  let _, f2 = Sem.alu ADDC ~rd:(k 0) ~a:(k 0x0000) ~b:(k 0x0000) ~aux:(k 0) f1 in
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
    let state = (Random.State.bits st lxor (Random.State.bits st lsl 30)) land 0xFFFFFFFF and byte = Random.State.int st 256 in
    let lo, hi = Sem.crc ~wide:Bt.vdd ~poly32:(Sem.k 32 0x04C11DB7) ~rd:(k (state land 0xFFFF)) ~rd1:(k (state lsr 16)) ~rb:(k byte) ~nm1:(Sem.k 3 7) ~lsb:Bt.gnd ~hi:Bt.gnd in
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

(* known answers for the symbolic-operand mask / shift trees, against
   bisa.ml section 3's text worked by hand *)
let () =
  let v f ?(rd = 0) a aux = i (Option.get (fst (Sem.alu f ~rd:(k rd) ~a:(k a) ~b:(k 0) ~aux:(k aux) (fl ())))) in
  check "EXT pos 4 len 8" (v EXT 0xABCD (4 lor (7 lsl 4)) = 0xBC);
  check "EXT pos 0 len 16" (v EXT 0xABCD (0 lor (15 lsl 4)) = 0xABCD);
  check "EXT pos 15 len 1" (v EXT 0x8000 15 = 1);
  check "INS pos 4 len 4" (v INS ~rd:0xFFFF 0x0003 (4 lor (3 lsl 4)) = 0xFF3F);
  check "INS pos 12 len 8 (cut at 16)" (v INS ~rd:0 0x00FF (12 lor (7 lsl 4)) = 0xF000);
  check "BREV n 4" (v BREV 0x0001 3 = 0x0008);
  check "BREV n 16" (v BREV 0x0001 15 = 0x8000);
  check "BREV n 3 drops high bits" (v BREV 0xFFF8 2 = 0);
  let ow msb n r = i (Sem.out_word ~msb:(Sem.b1 msb) ~n:(Sem.k 5 n) (k r)) in
  check "OUT lsb n 4" (ow false 4 0xFFF5 = 0x5);
  check "OUT msb n 4" (ow true 4 0x0001 = 0x8);
  check "OUT n 16" (ow false 16 0xFFFF = 0xFFFF);
  let al a n q = i (Sem.align_of a ~n:(Sem.k 5 n) (k q)) in
  check "IN lsb n 4" (al Lsb 4 0xA000 = 0xA);
  check "IN lsb n 16" (al Lsb 16 0x1234 = 0x1234);
  check "IN msb n 4" (al Msb 4 0xA000 = 0x5);
  check "IN raw" (al Raw 4 0x1234 = 0x1234);
  let sc c z = Bt.to_bool (Sem.cc (fl ~z ()) c) in
  check "cc" (sc Z true && (not (sc NZ true)) && sc Always false && sc NC false)

(* the event-source map: decode_src inverts every encoder *)
let () =
  let ok name want s = check (Printf.sprintf "decode_src %s (%d)" name s) (B.decode_src s = want) in
  for p = 0 to B.ports - 1 do
    ok "txr" (B.S_txr p) (B.src_port p 0); ok "rxv" (B.S_rxv p) (B.src_port p 1); ok "event" (B.S_event p) (B.src_port p 2);
    ok "pin_low" (B.S_pin_low p) (B.src_pin_low p)
  done;
  for c = 0 to 7 do ok "data" (B.S_data c) (B.src_chan c 0); ok "room" (B.S_room c) (B.src_chan c 1) done;
  for e = 0 to B.cond_entries - 1 do ok "level" (B.S_level e) (B.src_level e); ok "fired" (B.S_fired e) (B.src_fired e) done;
  ok "t" B.S_t B.src_t; ok "always" B.S_always B.src_always; ok "never" B.S_never B.src_none;
  (* every source decodes to one thing: 128 values, the encoders' images disjoint *)
  let used = Hashtbl.create 128 in
  for s = 0 to 127 do match B.decode_src s with B.S_free -> () | d -> check "decode_src injective" (not (Hashtbl.mem used d)); Hashtbl.replace used d () done

let () =
  if !fails = 0 then print_endline "test_bisa_sem: ok" else (Printf.printf "test_bisa_sem: %d failures\n" !fails; exit 1)
