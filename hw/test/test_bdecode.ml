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
