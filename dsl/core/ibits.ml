(* Hardcaml.Comb.S over native ints: values of at most [max_width] bits,
   a (width, value) pair. The same operators as Hardcaml.Bits (Comb.Make
   over these primitives, the generic part Hardcaml's own), only the
   representation differs: no bytes allocated per operator. The core
   interpreter (core_interp.ml) runs the one definition of a port
   (Port_spec.Make), an entry (Cond_spec.Make), the ALU (Bisa_sem.Make)
   and expressions (Core_eval.Make) over it; a value wider than
   [max_width] raises. The hot operators are given directly below (same
   results, same width checks: test_ibits.ml holds them to Bits on random
   operands). *)
let max_width = 62

type v = { w : int; x : int }

let[@inline] mask w = (1 lsl w) - 1
let[@cold] too_wide w = invalid_arg (Printf.sprintf "Ibits: %d bits (at most %d)" w max_width)
let[@inline] mk w x = if w > max_width then too_wide w else { w; x = x land mask w }

module P = struct
  type t = v

  let to_string a = String.init a.w (fun i -> if (a.x lsr (a.w - 1 - i)) land 1 = 1 then '1' else '0')
  let sexp_of_t a = Sexplib0.Sexp.Atom (to_string a)
  let equal a b = a.w = b.w && a.x = b.x
  let empty = { w = 0; x = 0 }
  let is_empty a = a.w = 0
  let width a = a.w

  let of_constant c =
    let w = Hardcaml.Constant.width c in
    if w > max_width then too_wide w;
    { w; x = Hardcaml.Constant.to_int c land mask w }

  let to_constant a = Hardcaml.Constant.of_int ~width:a.w a.x

  let concat_msb l =
    List.fold_left (fun acc b ->
        let w = acc.w + b.w in
        if w > max_width then too_wide w;
        { w; x = (acc.x lsl b.w) lor b.x })
      empty l

  let select a hi lo = { w = hi - lo + 1; x = (a.x lsr lo) land mask (hi - lo + 1) }
  let ( -- ) a _ = a
  let ( &: ) a b = { w = a.w; x = a.x land b.x }
  let ( |: ) a b = { w = a.w; x = a.x lor b.x }
  let ( ^: ) a b = { w = a.w; x = a.x lxor b.x }
  let ( ~: ) a = { w = a.w; x = lnot a.x land mask a.w }

  let mux sel l =
    let rec find i = function [] -> invalid_arg "Ibits.mux: empty" | [ h ] -> h | h :: t -> if i = 0 then h else find (i - 1) t in
    find sel.x l

  let ( +: ) a b = { w = a.w; x = (a.x + b.x) land mask a.w }
  let ( -: ) a b = { w = a.w; x = (a.x - b.x) land mask a.w }
  let ( *: ) a b = mk (a.w + b.w) (a.x * b.x)

  let ( *+ ) a b =
    let s v = if v.w > 0 && (v.x lsr (v.w - 1)) land 1 = 1 then v.x - (1 lsl v.w) else v.x in
    mk (a.w + b.w) (s a * s b)

  let ( ==: ) a b = { w = 1; x = Bool.to_int (a.x = b.x) }
  let ( <: ) a b = { w = 1; x = Bool.to_int (a.x < b.x) }
end

include Hardcaml.Comb.Make (P)

(* ---- the hot operators, direct (Comb.Make's results and checks) ---- *)

let gnd = { w = 1; x = 0 }
let vdd = { w = 1; x = 1 }
let of_bool b = if b then vdd else gnd
let[@cold] widths fn a b = invalid_arg (Printf.sprintf "Ibits: %s widths %d %d" fn a.w b.w)
let[@inline] same fn a b = if a.w <> b.w then widths fn a b
let[@cold] bad_width fn w = invalid_arg (Printf.sprintf "Ibits: %s width %d" fn w)

let of_int ~width v =
  if width <= 0 then bad_width "of_int" width;
  mk width v

let zero w = if w = 0 then empty else mk w 0
let ones w = if w = 0 then empty else mk w (-1)
let to_int a = a.x
let to_bool a = if a.w <> 1 then bad_width "to_bool" a.w else a.x <> 0

let select a hi lo =
  if hi < lo || hi >= a.w || lo < 0 then invalid_arg (Printf.sprintf "Ibits: select %d [%d:%d]" a.w hi lo);
  if lo = 0 && hi = a.w - 1 then a else P.select a hi lo

let bit a n = select a n n
let msb a = select a (a.w - 1) (a.w - 1)
let lsb a = select a 0 0
let sel_bottom a n = select a (n - 1) 0
let ( &: ) a b = same "&:" a b; P.( &: ) a b
let ( |: ) a b = same "|:" a b; P.( |: ) a b
let ( ^: ) a b = same "^:" a b; P.( ^: ) a b
let ( ~: ) = P.( ~: )
let ( +: ) a b = same "+:" a b; P.( +: ) a b
let ( -: ) a b = same "-:" a b; P.( -: ) a b
let ( ==: ) a b = same "==:" a b; P.( ==: ) a b
let ( <>: ) a b = same "<>:" a b; { w = 1; x = Bool.to_int (a.x <> b.x) }
let ( <: ) a b = same "<:" a b; P.( <: ) a b
let ( >: ) a b = b <: a
let ( <=: ) a b = ~:(a >: b)
let ( >=: ) a b = ~:(a <: b)
let ( ==:. ) a k = a ==: of_int ~width:a.w k
let ( <>:. ) a k = a <>: of_int ~width:a.w k
let ( <:. ) a k = a <: of_int ~width:a.w k
let ( >:. ) a k = a >: of_int ~width:a.w k
let ( <=:. ) a k = a <=: of_int ~width:a.w k
let ( >=:. ) a k = a >=: of_int ~width:a.w k
let ( +:. ) a k = a +: of_int ~width:a.w k
let ( -:. ) a k = a -: of_int ~width:a.w k

let mux sel l =
  match l with
  | [] | [ _ ] -> mux sel l (* Comb.Make's error *)
  | h :: t ->
      let n = List.length l in
      if n > 1 lsl sel.w then mux sel l (* Comb.Make's error *)
      else (
        List.iter (fun x -> if x.w <> h.w then widths "mux" h x) t;
        P.mux sel l)

let mux2 s a b =
  if s.w <> 1 then bad_width "mux2" s.w;
  same "mux2" a b;
  if s.x = 1 then a else b

let concat_msb l =
  match l with
  | [] -> concat_msb l (* Comb.Make's error *)
  | _ ->
      List.iter (fun x -> if x.w = 0 then invalid_arg "Ibits: concat of empty") l;
      P.concat_msb l

let concat_lsb l = concat_msb (List.rev l)
let ( @: ) a b = concat_msb [ a; b ]
let bits_lsb a = List.init a.w (fun i -> { w = 1; x = (a.x lsr i) land 1 })
let bits_msb a = List.rev (bits_lsb a)

let repeat a n =
  if n <= 0 then empty
  else if n = 1 then a
  else (
    if a.w = 0 then invalid_arg "Ibits: repeat of empty";
    let w = a.w * n in
    if w > max_width then too_wide w;
    let rec go k acc = if k = 0 then acc else go (k - 1) ((acc lsl a.w) lor a.x) in
    { w; x = go n 0 })

let uresize a w =
  if w = a.w then a
  else if w > a.w then (if a.w = 0 then concat_msb [ a ] else mk w a.x)
  else select a (w - 1) 0

let sll a k =
  if k < 0 then invalid_arg "Ibits: sll negative";
  if k = 0 then a else if k >= a.w then zero a.w else mk a.w (a.x lsl k)

let srl a k =
  if k < 0 then invalid_arg "Ibits: srl negative";
  if k = 0 then a else if k >= a.w then zero a.w else { w = a.w; x = a.x lsr k }

let sresize a w =
  if w = a.w then a else if w > a.w then concat_msb [ repeat (msb a) (w - a.w); a ] else select a (w - 1) 0

let sra a k =
  if k < 0 then invalid_arg "Ibits: sra negative";
  if k = 0 then a else if k >= a.w then repeat (msb a) a.w else concat_msb [ repeat (msb a) k; select a (a.w - 1) k ]

let ue a = uresize a (a.w + 1)
let se a = sresize a (a.w + 1)

(* to and from Hardcaml.Bits (the interpreter's interface) *)
let of_bits b = of_constant (Hardcaml.Bits.to_constant b)
let to_bits a = Hardcaml.Bits.of_int ~width:a.w a.x
