(* Regressions found by the per-instruction proofs (barrel_isa_props.ml,
   docs/verification.md layer 1): words Bisa.decode_a defines whose decode
   differed in bdecode. *)
open! Base

let ctl w = Bdecode_eval.ctl w

(* INC (and OUTC) take no nr: aux bit 1 is ignored (decode_a), the count is
   the n field. bdecode used rs's register as the count. *)
let%expect_test "INC ignores aux bit 1 (nr)" =
  let w = Js_asic.Bisa.encode_a (Inc { ch = 5; p = 9; n = 8; al = Msb }) in
  let w_nr = w lor (1 lsl Js_asic.Bisa.F.a_nr) in
  let a = ctl w and b = ctl w_nr in
  Stdio.printf "same k_src %b, same len_nr %b, same sh_len %b\n" (a "k_src" = b "k_src") (a "len_nr" = b "len_nr") (a "sh_len" = b "sh_len");
  [%expect {| same k_src true, same len_nr true, same sh_len true |}]
;;

(* IN takes no at: aux bit 0 is ignored (decode_a), so an IN with nr still
   reads rs (a RAW for B / C's hazards). bdecode dropped the read. *)
let%expect_test "IN with aux bit 0 still reads its nr register" =
  let w = Js_asic.Bisa.encode_a (In { r = 1; p = 3; n = Nr 2; al = Msb }) in
  let w0 = w lor (1 lsl Js_asic.Bisa.F.a_at) in
  let a = ctl w and b = ctl w0 in
  Stdio.printf "rd_b %d %d, same k_src %b\n" (a "rd_b") (b "rd_b") (a "k_src" = b "k_src");
  [%expect {| rd_b 1 1, same k_src true |}]
;;

(* CIN: r := the entry's word as it is; decode_a reads no n, aux or rs.
   bdecode aligned it as an IN (msb, nr, n). *)
let%expect_test "CIN ignores IN's alignment fields" =
  let w = Js_asic.Bisa.encode_a (Cin { r = 5; k = 2; cnt = true }) in
  let open Js_asic.Bisa.F in
  let clear (hi, lo) w = w land lnot (((1 lsl (hi - lo + 1)) - 1) lsl lo) in
  let w' = clear aux w lor (0b0110 lsl snd aux) |> clear n |> fun w -> w lor (3 lsl snd n) lor (2 lsl snd rs) in
  let a = ctl w and b = ctl w' in
  let same = List.for_all [ "r_in"; "k_src"; "sh_k"; "sh_len"; "len_nr"; "rd_b" ] ~f:(fun f -> a f = b f) in
  Stdio.printf "same decode %b\n" same;
  [%expect {| same decode true |}]
;;

(* INS reads rd (the merge) in both forms: the I form's RAW was missing *)
let%expect_test "INS I form reads rd" =
  let w = Js_asic.Bisa.encode_a (Alu { f = INS; rd = 3; ra = 5; b = I 0x0054; aux = 0x0054 }) in
  Stdio.printf "rd_b %d rb %d\n" (ctl w "rd_b") (ctl w "rb");
  [%expect {| rd_b 1 rb 3 |}]
;;

(* SEL's aux bit 0 picks C in both forms (aux = imm16 in the I form) *)
let%expect_test "SEL I form selects on imm bit 0" =
  let w = Js_asic.Bisa.encode_a (Alu { f = SEL; rd = 0; ra = 0; b = I 1; aux = 1 }) in
  Stdio.printf "sel_c %d\n" (ctl w "sel_c");
  [%expect {| sel_c 1 |}]
;;
