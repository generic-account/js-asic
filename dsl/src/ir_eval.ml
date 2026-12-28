(* The value of an IR expression (ir.ml): the one definition, over a
   Hardcaml Comb.S. The reference interpreter (dsl/interp/interp.ml) is
   [Make (Hardcaml.Bits)], the symbolic IR semantics of the verification
   layers (verif/lib/irsem.ml) [Make (Jsverif.Smt_comb)]
   (docs/single-source.md).

   The operators are Hardcaml's, by name (Ir.Op); a mux whose selector
   passes its cases selects the last (Hardcaml's mux); a shift whose
   amount passes its list gives 0s (ir.ml Shift). The leaves (vars,
   params, results, pins, edges, stables, channel levels) belong to the
   instance: [leaf] gets each, in the expression's left-to-right order,
   and the order is part of the contract (a symbolic instance names its
   inputs as it reads them). *)
open Ir

exception Unsupported of string

module Make (C : Hardcaml.Comb.S) = struct
  let mux s = function [ v ] -> v | l -> C.mux s l

  let eval ~(leaf : expr -> C.t) (x : expr) : C.t =
    let rec ev (x : expr) =
      match x.e with
      | Const b -> C.of_constant (Hardcaml.Constant.of_binary_string b)
      | Op ("~:", [ a ]) -> C.( ~: ) (ev a)
      | Op (o, [ a; b ]) -> (
          let a = ev a in
          let b = ev b in
          match o with
          | "&:" -> C.( &: ) a b
          | "|:" -> C.( |: ) a b
          | "^:" -> C.( ^: ) a b
          | "+:" -> C.( +: ) a b
          | "-:" -> C.( -: ) a b
          | "==:" -> C.( ==: ) a b
          | "<:" -> C.( <: ) a b
          | o -> raise (Unsupported ("operator " ^ o)))
      | Op (o, _) -> raise (Unsupported ("operator " ^ o))
      | Mux (s, l) ->
          let s = ev s in
          let l = evs l in
          mux s (if C.width s < 30 && List.length l > 1 lsl C.width s then List.filteri (fun i _ -> i < 1 lsl C.width s) l else l)
      | Select (a, hi, lo) -> C.select (ev a) hi lo
      | Concat l -> C.concat_msb (evs l)
      | Shift (amt, l) ->
          let a = ev amt in
          let l = evs l in
          let reach = if C.width a < 30 then 1 lsl C.width a else max_int in
          (* past the list: 0s (the extra case only where the amount reaches it) *)
          mux a (if List.length l < reach then l @ [ C.zero x.width ] else List.filteri (fun i _ -> i < reach) l)
      | Index ({ tkind = `Const elts; elt; _ }, i) ->
          (* a constant table (IR v2); an index past the end reads 0 *)
          let i = ev i in
          let l = List.map (fun b -> C.of_constant (Hardcaml.Constant.of_binary_string b)) elts in
          let reach = if C.width i < 30 then 1 lsl C.width i else max_int in
          mux i (if List.length l < reach then l @ [ C.zero elt ] else List.filteri (fun k _ -> k < reach) l)
      (* a var or host array: the instance's state *)
      | Index _ -> leaf x
      | Reg _ | Is _ | Rises _ | Falls _ | Stable _ | Has_data _ | Has_room _ -> leaf x
    and evs l = List.rev (List.fold_left (fun acc y -> ev y :: acc) [] l) in
    ev x
end
