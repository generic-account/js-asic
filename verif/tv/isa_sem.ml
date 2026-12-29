(* ISA A's data semantics over symbolic words: the instance of the one
   definition, hw/src/bisa_sem.ml, over Smt terms (verif/lib/smt_comb.ml).
   verif/tv takes the meaning of an op from here and from nowhere else;
   compile/barrel_check.ml is the same functor over Hardcaml.Bits
   (docs/single-source.md). *)
module S = Jsverif.Smt
module Sem = Js_asic.Bisa_sem.Make (Jsverif.Smt_comb)

type flags = Sem.flags = { z : S.t; c : S.t; n : S.t; p : S.t } (* 1-bit terms *)

let k16 = Sem.k16
