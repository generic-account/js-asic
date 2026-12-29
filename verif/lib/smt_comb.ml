(* Smt terms as a Hardcaml Comb.S, so definitions written once over
   Comb.S (hw/src/bisa_sem.ml) run symbolically. The primitives map one
   to one onto Smt's folding builders; everything else is Hardcaml's
   derivation from them. Multiplication is not used and raises. *)
module S = Smt

include Hardcaml.Comb.Make (struct
  type t = S.t

  let sexp_of_t t = Sexplib0.Sexp.Atom (S.show t)
  let equal (a : t) (b : t) = a == b
  let empty : t = { S.node = S.Const ""; width = 0; id = -1 }
  let is_empty (t : t) = t.width = 0
  let width (t : t) = t.width
  let of_constant c = S.const_bits (Hardcaml.Constant.to_binary_string c)

  let to_constant t =
    match S.const_string t with
    | Some s -> Hardcaml.Constant.of_binary_string s
    | None -> invalid_arg "Smt_comb.to_constant: not a constant"

  let concat_msb l = S.concat_list (List.filter (fun (t : t) -> t.width > 0) l)
  let select t hi lo = S.extract t hi lo
  let ( -- ) t _ = t
  let ( &: ) = S.and_
  let ( |: ) = S.or_
  let ( ^: ) = S.xor
  let ( ~: ) = S.not_
  let to_string = S.show

  (* Hardcaml's mux: an index past the list selects the last *)
  let mux s l =
    let n = List.length l in
    let last = List.nth l (n - 1) in
    let rec build i = function
      | [] | [ _ ] -> last
      | v :: rest -> S.ite (S.eq s (S.of_int ~width:s.S.width i)) v (build (i + 1) rest)
    in
    build 0 l

  let ( +: ) = S.add
  let ( -: ) = S.sub
  let ( *: ) _ _ = invalid_arg "Smt_comb: *:"
  let ( *+ ) _ _ = invalid_arg "Smt_comb: *+"
  let ( ==: ) = S.eq
  let ( <: ) = S.ult
end)
