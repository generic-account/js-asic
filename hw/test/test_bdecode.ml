(* Regressions found by the per-instruction proofs (barrel_isa_props.ml,
   docs/verification.md layer 1): words Bisa.decode_a defines whose decode
   differed in bdecode. *)
open! Base

let ctl w = Bdecode_eval.ctl w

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
  let w = Js_asic.Bisa.encode_a (Cin { r = 5; k = 2 }) in
  let open Js_asic.Bisa.F in
  let clear (hi, lo) w = w land lnot (((1 lsl (hi - lo + 1)) - 1) lsl lo) in
  let w' = clear aux w lor (0b0110 lsl snd aux) |> clear n |> fun w -> w lor (3 lsl snd n) lor (2 lsl snd rs) in
  let a = ctl w and b = ctl w' in
  let same = List.for_all [ "r_in"; "k_src"; "sh_k"; "sh_len"; "len_nr"; "rd_b" ] ~f:(fun f -> a f = b f) in
  Stdio.printf "same decode %b\n" same;
  [%expect {| same decode true |}]
;;

(* Bisa 9: the removed ops' opcodes (the ALU gaps, INC's 39) run as FAIL #255 *)
let%expect_test "removed opcodes decode as FAIL #255" =
  let fails = List.map [ 2; 4; 11; 13; 14; 16; 19; 39 ] ~f:(fun op -> ctl (op lsl 26 lor 0x1234) "fail" = 1 && ctl (op lsl 26 lor 0x1234) "imm8" = 255) in
  Stdio.printf "%s\n" (String.concat ~sep:" " (List.map fails ~f:Bool.to_string));
  [%expect {| true true true true true true true true |}]
;;
