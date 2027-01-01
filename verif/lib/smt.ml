(* Bit-vector terms for the verification pipeline, and an SMT solver over a
   pipe (SMT-LIB2 text; no OCaml bindings). Terms are hash-consed and fold
   constants as they are built, so concrete parts of a symbolic run stay
   concrete and branch on them needs no solver. Booleans are 1-bit
   vectors throughout (one sort to think about); [holds] makes the
   formula.

   Solver: $JS_SMT, one of z3 (default), bitwuzla, cvc5, yices,
   boolector; the binaries come from ~/.local/opt/oss-cad-suite/bin or
   PATH. One process per [Solver.t], incremental (push/pop); every term
   is defined once at the outer level (define-fun), so DAGs stay DAGs. *)

type node =
  | Var of string
  | Const of string (* binary, MSB first; length = width *)
  | Not of t
  | And of t * t
  | Or of t * t
  | Xor of t * t
  | Add of t * t
  | Sub of t * t
  | Eq of t * t (* 1 bit *)
  | Ult of t * t (* 1 bit *)
  | Concat of t * t (* a is the high part *)
  | Extract of t * int * int (* hi, lo *)
  | Ite of t * t * t (* 1-bit condition *)
  | Shl of t * t
  | Lshr of t * t

and t = { node : node; width : int; id : int }

(* ---------------- Hash-consing ---------------- *)

type term = t

module Key = struct
  type t = node * int

  let equal (a, wa) (b, wb) =
    wa = wb
    &&
    match (a, b) with
    | Var x, Var y -> x = y
    | Const x, Const y -> x = y
    | Not x, Not y -> x == y
    | And (a1, b1), And (a2, b2)
    | Or (a1, b1), Or (a2, b2)
    | Xor (a1, b1), Xor (a2, b2)
    | Add (a1, b1), Add (a2, b2)
    | Sub (a1, b1), Sub (a2, b2)
    | Eq (a1, b1), Eq (a2, b2)
    | Ult (a1, b1), Ult (a2, b2)
    | Concat (a1, b1), Concat (a2, b2)
    | Shl (a1, b1), Shl (a2, b2)
    | Lshr (a1, b1), Lshr (a2, b2) -> a1 == a2 && b1 == b2
    | Extract (a1, h1, l1), Extract (a2, h2, l2) -> a1 == a2 && h1 = h2 && l1 = l2
    | Ite (c1, a1, b1), Ite (c2, a2, b2) -> c1 == c2 && a1 == a2 && b1 == b2
    | _ -> false

  let hash (n, w) =
    let i (t : term) = t.id in
    Hashtbl.hash
      ( w,
        match n with
        | Var x -> Hashtbl.hash x
        | Const x -> Hashtbl.hash x
        | Not a -> 1 + (7 * i a)
        | And (a, b) -> 2 + (7 * i a) + (31 * i b)
        | Or (a, b) -> 3 + (7 * i a) + (31 * i b)
        | Xor (a, b) -> 4 + (7 * i a) + (31 * i b)
        | Add (a, b) -> 5 + (7 * i a) + (31 * i b)
        | Sub (a, b) -> 6 + (7 * i a) + (31 * i b)
        | Eq (a, b) -> 7 + (7 * i a) + (31 * i b)
        | Ult (a, b) -> 8 + (7 * i a) + (31 * i b)
        | Concat (a, b) -> 9 + (7 * i a) + (31 * i b)
        | Shl (a, b) -> 10 + (7 * i a) + (31 * i b)
        | Lshr (a, b) -> 11 + (7 * i a) + (31 * i b)
        | Extract (a, h, l) -> 12 + (7 * i a) + (31 * h) + (131 * l)
        | Ite (c, a, b) -> 13 + (7 * i c) + (31 * i a) + (131 * i b) )
end

module H = Hashtbl.Make (Key)

let table : t H.t = H.create 4096
let counter = ref 0

let mk node width =
  if width <= 0 then invalid_arg "Smt.mk: width";
  match H.find_opt table (node, width) with
  | Some t -> t
  | None ->
      incr counter;
      let t = { node; width; id = !counter } in
      H.add table (node, width) t;
      t

(* ---------------- Constants ---------------- *)

let const_bits s = mk (Const s) (String.length s)

let of_int ~width v =
  const_bits (String.init width (fun i -> if (v lsr (width - 1 - i)) land 1 = 1 && width - 1 - i < 63 then '1' else '0'))

let zero w = of_int ~width:w 0
let ones w = const_bits (String.make w '1')
let tru = of_int ~width:1 1
let fls = of_int ~width:1 0
let of_bool b = if b then tru else fls
let is_const t = match t.node with Const _ -> true | _ -> false
let ite_parts t = match t.node with Ite (c, a, b) -> Some (c, a, b) | _ -> None
let const_string t = match t.node with Const s -> Some s | _ -> None

(* the value of a constant of at most 62 bits *)
let to_int t =
  match t.node with
  | Const s when String.length s <= 62 -> Some (String.fold_left (fun acc c -> (acc lsl 1) lor if c = '1' then 1 else 0) 0 s)
  | _ -> None

let to_bool t = match t.node with Const "1" -> Some true | Const "0" -> Some false | _ -> None
let is_zero t = match t.node with Const s -> String.for_all (( = ) '0') s | _ -> false
let is_ones t = match t.node with Const s -> String.for_all (( = ) '1') s | _ -> false

let var name width = mk (Var name) width

(* ---------------- Builders (folding) ---------------- *)

let same a b = if a.width <> b.width then invalid_arg (Printf.sprintf "Smt: widths %d and %d" a.width b.width)
let map2 f a b = String.init (String.length a) (fun i -> f a.[i] b.[i])
let bitop f a b = map2 (fun x y -> if f (x = '1') (y = '1') then '1' else '0') a b

(* forward: extract and concat (defined below), for splitting bitwise ops
   over concatenations (bit-level facts stay visible: a sentinel shifted
   down, a byte zero-extended) *)
let extract_f : (t -> int -> int -> t) ref = ref (fun _ _ _ -> assert false)
let concat_f : (t -> t -> t) ref = ref (fun _ _ -> assert false)

(* the width of the low part to split [a] and [b] at: a concat (or a
   constant beside one) on either side *)
let split_at a b =
  let lo t = match t.node with Concat (_, l) -> Some l.width | _ -> None in
  let is_c t = match t.node with Const _ | Concat _ -> true | _ -> false in
  if not (is_c a && is_c b) then None
  else match (lo a, lo b) with Some w, _ | None, Some w -> Some w | None, None -> None

let split2 f a b =
  match split_at a b with
  | Some w when w > 0 && w < a.width ->
      let hi t = !extract_f t (t.width - 1) w and lo t = !extract_f t (w - 1) 0 in
      Some (f (hi a) (hi b), f (lo a) (lo b))
  | _ -> None

let rec not_ a =
  match a.node with
  | Const s -> const_bits (String.map (fun c -> if c = '1' then '0' else '1') s)
  | Not x -> x
  | _ -> mk (Not a) a.width

and and_ a b =
  same a b;
  match (a.node, b.node) with
  | Const x, Const y -> const_bits (bitop ( && ) x y)
  | _ when is_zero a || is_ones b -> a
  | _ when is_zero b || is_ones a -> b
  | _ when a == b -> a
  | _ -> (
      match split2 and_ a b with
      | Some (h, l) -> !concat_f h l
      | None -> mk (if a.id < b.id then And (a, b) else And (b, a)) a.width)

and or_ a b =
  same a b;
  match (a.node, b.node) with
  | Const x, Const y -> const_bits (bitop ( || ) x y)
  | _ when is_zero a || is_ones b -> b
  | _ when is_zero b || is_ones a -> a
  | _ when a == b -> a
  | _ -> (
      match split2 or_ a b with
      | Some (h, l) -> !concat_f h l
      | None -> mk (if a.id < b.id then Or (a, b) else Or (b, a)) a.width)

let rec xor a b =
  same a b;
  match (a.node, b.node) with
  | Const x, Const y -> const_bits (bitop ( <> ) x y)
  | _ when is_zero a -> b
  | _ when is_zero b -> a
  | _ when a == b -> zero a.width
  | _ when is_ones a -> not_ b
  | _ when is_ones b -> not_ a
  | _ -> (
      match split2 xor a b with
      | Some (h, l) -> !concat_f h l
      | None -> mk (if a.id < b.id then Xor (a, b) else Xor (b, a)) a.width)

(* arithmetic on constant strings of any width *)
let add_bits ?(carry = false) x y =
  let n = String.length x in
  let r = Bytes.make n '0' in
  let c = ref carry in
  for i = n - 1 downto 0 do
    let a = x.[i] = '1' and b = y.[i] = '1' in
    let s = a <> b <> !c in
    c := (a && b) || (a && !c) || (b && !c);
    Bytes.set r i (if s then '1' else '0')
  done;
  Bytes.to_string r

let flip s = String.map (fun c -> if c = '1' then '0' else '1') s

let add a b =
  same a b;
  match (a.node, b.node) with
  | Const x, Const y -> const_bits (add_bits x y)
  | _ when is_zero a -> b
  | _ when is_zero b -> a
  (* x + x = x << 1 (a shift into a register: its carry is a bit of x) *)
  | _ when a == b -> if a.width = 1 then const_bits "0" else !concat_f (!extract_f a (a.width - 2) 0) (const_bits "0")
  | _ -> mk (if a.id < b.id then Add (a, b) else Add (b, a)) a.width

let sub a b =
  same a b;
  match (a.node, b.node) with
  | Const x, Const y -> const_bits (add_bits ~carry:true x (flip y))
  | _ when is_zero b -> a
  | _ when a == b -> zero a.width
  | _ -> mk (Sub (a, b)) a.width

let rec eq a b =
  same a b;
  match (a.node, b.node) with
  | Const x, Const y -> of_bool (x = y)
  | _ when a == b -> tru
  | _ when a.width = 1 && is_ones b -> a
  | _ when a.width = 1 && is_ones a -> b
  | _ when a.width = 1 && is_zero b -> not_ a
  | _ when a.width = 1 && is_zero a -> not_ b
  | _ -> (
      match split2 eq a b with
      | Some (h, l) -> and_ h l
      | None -> mk (if a.id < b.id then Eq (a, b) else Eq (b, a)) 1)

let ult a b =
  same a b;
  match (a.node, b.node) with
  | Const x, Const y -> of_bool (x < y) (* same length binary strings: lexicographic = numeric *)
  | _ when a == b -> fls
  | _ when is_zero b -> fls
  | _ -> mk (Ult (a, b)) 1

(* extract pushes through the term (a DAG): memoised, so a shared node
   is visited once per slice, not once per path to it *)
let extract_memo : (int * int * int, t) Hashtbl.t = Hashtbl.create 4096

let rec extract a hi lo =
  if hi < lo || hi >= a.width || lo < 0 then invalid_arg (Printf.sprintf "Smt.extract %d %d of %d" hi lo a.width);
  if lo = 0 && hi = a.width - 1 then a
  else
    match a.node with
    | Var _ | Const _ -> extract1 a hi lo
    | _ -> (
        match Hashtbl.find_opt extract_memo (a.id, hi, lo) with
        | Some r -> r
        | None ->
            let r = extract1 a hi lo in
            Hashtbl.add extract_memo (a.id, hi, lo) r;
            r)

and extract1 a hi lo =
    match a.node with
    | Const s -> const_bits (String.sub s (a.width - 1 - hi) (hi - lo + 1))
    | Concat (h, l) ->
        if hi < l.width then extract l hi lo
        else if lo >= l.width then extract h (hi - l.width) (lo - l.width)
        else concat (extract h (hi - l.width) 0) (extract l (l.width - 1) lo)
    | Extract (x, _, l0) -> extract x (hi + l0) (lo + l0)
    | Not x -> not_ (extract x hi lo)
    | And (x, y) -> and_ (extract x hi lo) (extract y hi lo)
    | Or (x, y) -> or_ (extract x hi lo) (extract y hi lo)
    | Xor (x, y) -> xor (extract x hi lo) (extract y hi lo)
    | Ite (c, x, y) -> ite c (extract x hi lo) (extract y hi lo)
    | Add (x, y) when lo = 0 -> add (extract x hi 0) (extract y hi 0)
    | Sub (x, y) when lo = 0 -> sub (extract x hi 0) (extract y hi 0)
    | _ -> mk (Extract (a, hi, lo)) (hi - lo + 1)

and concat a b =
  match (a.node, b.node) with
  | Const x, Const y -> const_bits (x ^ y)
  | Extract (x, h1, l1), Extract (y, h2, l2) when x == y && l1 = h2 + 1 -> extract x h1 l2
  | _ -> (
      (* right-associate constants into neighbours *)
      match (a.node, b.node) with
      | Const x, Concat ({ node = Const y; _ }, r) -> concat (const_bits (x ^ y)) r
      | _ -> mk (Concat (a, b)) (a.width + b.width))

and ite c a b =
  if c.width <> 1 then invalid_arg "Smt.ite: condition width";
  same a b;
  match c.node with
  | Const "1" -> a
  | Const "0" -> b
  | _ when a == b -> a
  | Not c' -> ite c' b a
  | _ ->
      if a.width = 1 && is_ones a && is_zero b then c
      else if a.width = 1 && is_zero a && is_ones b then not_ c
      else mk (Ite (c, a, b)) a.width

let () = extract_f := extract; concat_f := concat
let concat_list = function [] -> invalid_arg "Smt.concat_list" | x :: r -> List.fold_left concat x r
let zext a w = if w = a.width then a else if w < a.width then extract a (w - 1) 0 else concat (zero (w - a.width)) a
let resize a w = zext a w
let bit a i = extract a i i

let shl a b =
  same a b;
  match to_int b with
  | Some k -> if k >= a.width then zero a.width else if k = 0 then a else concat (extract a (a.width - 1 - k) 0) (zero k)
  | None -> mk (Shl (a, b)) a.width

let lshr a b =
  same a b;
  match to_int b with
  | Some k -> if k >= a.width then zero a.width else if k = 0 then a else concat (zero k) (extract a (a.width - 1) k)
  | None -> mk (Lshr (a, b)) a.width

(* booleans (1-bit) *)
let band a b = and_ a b
let bor a b = or_ a b
let bnot a = not_ a
let implies a b = bor (bnot a) b
let ands l = List.fold_left band tru l
let ors l = List.fold_left bor fls l
let neq a b = bnot (eq a b)
let ule a b = bnot (ult b a)

(* the xor of a vector's bits *)
let parity a = List.fold_left (fun acc i -> xor acc (bit a i)) fls (List.init a.width Fun.id)

(* ---------------- Inspection ---------------- *)

let children t =
  match t.node with
  | Var _ | Const _ -> []
  | Not a | Extract (a, _, _) -> [ a ]
  | And (a, b) | Or (a, b) | Xor (a, b) | Add (a, b) | Sub (a, b) | Eq (a, b) | Ult (a, b) | Concat (a, b) | Shl (a, b) | Lshr (a, b) -> [ a; b ]
  | Ite (c, a, b) -> [ c; a; b ]

(* the vars of a term *)
let vars t =
  let seen = Hashtbl.create 64 and out = ref [] in
  let rec go t =
    if not (Hashtbl.mem seen t.id) then (
      Hashtbl.replace seen t.id ();
      match t.node with Var x -> out := (x, t.width) :: !out | _ -> List.iter go (children t))
  in
  go t;
  !out

let mentions name t = List.exists (fun (x, _) -> x = name) (vars t)

(* substitute vars by name *)
let subst (f : string -> t option) t =
  let memo = Hashtbl.create 64 in
  let rec go t =
    match Hashtbl.find_opt memo t.id with
    | Some r -> r
    | None ->
        let r =
          match t.node with
          | Var x -> ( match f x with Some r -> r | None -> t)
          | Const _ -> t
          | Not a -> not_ (go a)
          | And (a, b) -> and_ (go a) (go b)
          | Or (a, b) -> or_ (go a) (go b)
          | Xor (a, b) -> xor (go a) (go b)
          | Add (a, b) -> add (go a) (go b)
          | Sub (a, b) -> sub (go a) (go b)
          | Eq (a, b) -> eq (go a) (go b)
          | Ult (a, b) -> ult (go a) (go b)
          | Concat (a, b) -> concat (go a) (go b)
          | Extract (a, h, l) -> extract (go a) h l
          | Ite (c, a, b) -> ite (go c) (go a) (go b)
          | Shl (a, b) -> shl (go a) (go b)
          | Lshr (a, b) -> lshr (go a) (go b)
        in
        Hashtbl.replace memo t.id r;
        r
  in
  go t

let rec show t =
  match t.node with
  | Var x -> x
  | Const s -> if String.length s <= 16 then (match to_int t with Some v -> Printf.sprintf "%d'%d" t.width v | None -> s) else "#b" ^ s
  | Not a -> "~" ^ show a
  | And (a, b) -> "(" ^ show a ^ " & " ^ show b ^ ")"
  | Or (a, b) -> "(" ^ show a ^ " | " ^ show b ^ ")"
  | Xor (a, b) -> "(" ^ show a ^ " ^ " ^ show b ^ ")"
  | Add (a, b) -> "(" ^ show a ^ " + " ^ show b ^ ")"
  | Sub (a, b) -> "(" ^ show a ^ " - " ^ show b ^ ")"
  | Eq (a, b) -> "(" ^ show a ^ " == " ^ show b ^ ")"
  | Ult (a, b) -> "(" ^ show a ^ " < " ^ show b ^ ")"
  | Concat (a, b) -> "{" ^ show a ^ ", " ^ show b ^ "}"
  | Extract (a, h, l) -> if h = l then Printf.sprintf "%s[%d]" (show a) h else Printf.sprintf "%s[%d:%d]" (show a) h l
  | Ite (c, a, b) -> "(" ^ show c ^ " ? " ^ show a ^ " : " ^ show b ^ ")"
  | Shl (a, b) -> "(" ^ show a ^ " << " ^ show b ^ ")"
  | Lshr (a, b) -> "(" ^ show a ^ " >> " ^ show b ^ ")"

(* ---------------- Evaluation (models, tests) ---------------- *)

(* a term's value under [env] (var -> binary string); unknown vars: 0 *)
let eval (env : string -> string option) t =
  let memo = Hashtbl.create 64 in
  let rec go t =
    match Hashtbl.find_opt memo t.id with
    | Some r -> r
    | None ->
        let r =
          match t.node with
          | Var x -> ( match env x with Some s when String.length s = t.width -> const_bits s | _ -> zero t.width)
          | _ -> (
              let g = go in
              match t.node with
              | Var _ | Const _ -> t
              | Not a -> not_ (g a)
              | And (a, b) -> and_ (g a) (g b)
              | Or (a, b) -> or_ (g a) (g b)
              | Xor (a, b) -> xor (g a) (g b)
              | Add (a, b) -> add (g a) (g b)
              | Sub (a, b) -> sub (g a) (g b)
              | Eq (a, b) -> eq (g a) (g b)
              | Ult (a, b) -> ult (g a) (g b)
              | Concat (a, b) -> concat (g a) (g b)
              | Extract (a, h, l) -> extract (g a) h l
              | Ite (c, a, b) -> ite (g c) (g a) (g b)
              | Shl (a, b) -> (
                  let a = g a and b = g b in
                  match to_int b with Some _ -> shl a b | None -> if is_zero b then a else zero a.width (* huge shift *))
              | Lshr (a, b) -> (
                  let a = g a and b = g b in
                  match to_int b with Some _ -> lshr a b | None -> if is_zero b then a else zero a.width))
        in
        Hashtbl.replace memo t.id r;
        r
  in
  go t

(* ---------------- SMT-LIB2 ---------------- *)

let sort_of w = Printf.sprintf "(_ BitVec %d)" w
let sanitize x = "|" ^ String.map (fun c -> if c = '|' || c = '\\' then '_' else c) x ^ "|"

(* a var's solver name carries its width: one name may be a var of two
   widths in two checks of one solver (two programs, two runs) *)
let var_name x w = sanitize (Printf.sprintf "%s~%d" x w)

let sexp name t =
  let n = name in
  match t.node with
  | Var x -> var_name x t.width
  | Const s -> "#b" ^ s
  | Not a -> Printf.sprintf "(bvnot %s)" (n a)
  | And (a, b) -> Printf.sprintf "(bvand %s %s)" (n a) (n b)
  | Or (a, b) -> Printf.sprintf "(bvor %s %s)" (n a) (n b)
  | Xor (a, b) -> Printf.sprintf "(bvxor %s %s)" (n a) (n b)
  | Add (a, b) -> Printf.sprintf "(bvadd %s %s)" (n a) (n b)
  | Sub (a, b) -> Printf.sprintf "(bvsub %s %s)" (n a) (n b)
  | Eq (a, b) -> Printf.sprintf "(ite (= %s %s) #b1 #b0)" (n a) (n b)
  | Ult (a, b) -> Printf.sprintf "(ite (bvult %s %s) #b1 #b0)" (n a) (n b)
  | Concat (a, b) -> Printf.sprintf "(concat %s %s)" (n a) (n b)
  | Extract (a, h, l) -> Printf.sprintf "((_ extract %d %d) %s)" h l (n a)
  | Ite (c, a, b) -> Printf.sprintf "(ite (= %s #b1) %s %s)" (n c) (n a) (n b)
  | Shl (a, b) -> Printf.sprintf "(bvshl %s %s)" (n a) (n b)
  | Lshr (a, b) -> Printf.sprintf "(bvlshr %s %s)" (n a) (n b)

and _unused = ()

module Solver = struct
  type s = {
    name : string;
    to_s : out_channel;
    of_s : in_channel;
    defined : (int, unit) Hashtbl.t;
    log : Buffer.t option;
    mutable checks : int;
    mutable time : float;
  }

  let bin_dir = Filename.concat (Option.value (Sys.getenv_opt "HOME") ~default:"/nonexistent") ".local/opt/oss-cad-suite/bin"

  let command name =
    let exe x = if Sys.file_exists (Filename.concat bin_dir x) then Filename.concat bin_dir x else x in
    match name with
    | "z3" -> (exe "z3", [| "z3"; "-in" |])
    | "cvc5" -> (exe "cvc5", [| "cvc5"; "--incremental"; "--lang"; "smt2" |])
    | "bitwuzla" -> (exe "bitwuzla", [| "bitwuzla" |])
    | "yices" -> (exe "yices-smt2", [| "yices-smt2"; "--incremental" |])
    | "boolector" -> (exe "boolector", [| "boolector"; "--smt2"; "-i" |])
    | x -> failwith ("Smt: unknown solver " ^ x ^ " (z3 bitwuzla cvc5 yices boolector)")

  let default () = match Sys.getenv_opt "JS_SMT" with Some s when s <> "" -> s | _ -> "z3"

  let send s line =
    (match s.log with Some b -> Buffer.add_string b line; Buffer.add_char b '\n' | None -> ());
    output_string s.to_s line;
    output_char s.to_s '\n'

  let create ?(name = default ()) ?(log = false) () =
    let exe, argv = command name in
    (* close-on-exec: a solver must not hold another's pipe (or its own
       stdin's write end), or it outlives this process *)
    let i_r, i_w = Unix.pipe ~cloexec:true () and o_r, o_w = Unix.pipe ~cloexec:true () in
    let pid = Unix.create_process exe argv i_r o_w Unix.stderr in
    at_exit (fun () -> try Unix.kill pid Sys.sigkill with _ -> ());
    Unix.close i_r;
    Unix.close o_w;
    let s =
      { name; to_s = Unix.out_channel_of_descr i_w; of_s = Unix.in_channel_of_descr o_r; defined = Hashtbl.create 1024; log = (if log then Some (Buffer.create 4096) else None);
        checks = 0; time = 0. }
    in
    send s "(set-option :produce-models true)";
    send s "(set-logic QF_BV)";
    s

  let close s =
    (try send s "(exit)"; flush s.to_s with _ -> ());
    (try close_out s.to_s with _ -> ());
    try close_in s.of_s with _ -> ()

  (* define every subterm once, at the outer level *)
  let rec define s t =
    if not (Hashtbl.mem s.defined t.id) then (
      Hashtbl.replace s.defined t.id ();
      match t.node with
      | Const _ -> ()
      | Var x -> send s (Printf.sprintf "(declare-const %s %s)" (var_name x t.width) (sort_of t.width))
      | _ ->
          List.iter (define s) (children t);
          send s (Printf.sprintf "(define-fun t%d () %s %s)" t.id (sort_of t.width) (sexp (name_of s) t)))

  and name_of _s t = match t.node with Var x -> var_name x t.width | Const c -> "#b" ^ c | _ -> Printf.sprintf "t%d" t.id

  let read_line s = String.trim (input_line s.of_s)

  (* read one s-expression (possibly over several lines) *)
  let read_sexp s =
    let b = Buffer.create 64 in
    let depth = ref 0 and started = ref false in
    while not (!started && !depth = 0) do
      let l = input_line s.of_s in
      String.iter
        (fun c ->
          if c = '(' then (incr depth; started := true) else if c = ')' then decr depth)
        l;
      Buffer.add_string b l;
      Buffer.add_char b ' ';
      if not !started && String.trim l <> "" then started := true
    done;
    Buffer.contents b

  type answer = Unsat | Sat of (string * string) list (* var -> binary *) | Unknown of string

  (* parse ((|x| #b0101) (|y| #x0f)) *)
  let parse_values txt =
    let toks = ref [] in
    let b = Buffer.create 16 in
    let flush () = if Buffer.length b > 0 then (toks := Buffer.contents b :: !toks; Buffer.clear b) in
    let inbar = ref false in
    String.iter
      (fun c ->
        if !inbar then (Buffer.add_char b c; if c = '|' then (inbar := false; flush ()))
        else if c = '|' then (flush (); Buffer.add_char b c; inbar := true)
        else if c = '(' || c = ')' || c = ' ' || c = '\n' || c = '\t' then flush ()
        else Buffer.add_char b c)
      txt;
    flush ();
    let toks = List.rev !toks in
    let unbar x = if String.length x >= 2 && x.[0] = '|' then String.sub x 1 (String.length x - 2) else x in
    let bin v =
      if String.length v > 2 && String.sub v 0 2 = "#b" then String.sub v 2 (String.length v - 2)
      else if String.length v > 2 && String.sub v 0 2 = "#x" then
        String.concat ""
          (List.map
             (fun c ->
               let d = int_of_string ("0x" ^ String.make 1 c) in
               String.init 4 (fun i -> if (d lsr (3 - i)) land 1 = 1 then '1' else '0'))
             (List.of_seq (String.to_seq (String.sub v 2 (String.length v - 2)))))
      else v
    in
    let rec pairs = function x :: v :: r -> (unbar x, bin v) :: pairs r | _ -> [] in
    pairs toks

  (* is [f] (1 bit) satisfiable? with [assumptions] (1-bit terms) *)
  (* [model:false]: sat / unsat only (no get-value) *)
  let check ?(want = []) ?(model = true) s (f : t) =
    let t0 = Unix.gettimeofday () in
    define s f;
    List.iter (define s) want;
    send s "(push 1)";
    send s (Printf.sprintf "(assert (= %s #b1))" (name_of s f));
    send s "(check-sat)";
    flush s.to_s;
    let r = read_line s in
    let ans =
      match r with
      | "unsat" -> Unsat
      | "sat" ->
          let vs = List.sort_uniq compare (vars f @ List.concat_map vars want) in
          if vs = [] || not model then Sat []
          else (
            send s (Printf.sprintf "(get-value (%s))" (String.concat " " (List.map (fun (x, w) -> var_name x w) vs)));
            flush s.to_s;
            let back = List.map (fun (x, w) -> let n = var_name x w in (String.sub n 1 (String.length n - 2), x)) vs in
            Sat (List.map (fun (k, v) -> ((match List.assoc_opt k back with Some x -> x | None -> k), v)) (parse_values (read_sexp s))))
      | x -> Unknown x
    in
    send s "(pop 1)";
    s.checks <- s.checks + 1;
    s.time <- s.time +. (Unix.gettimeofday () -. t0);
    ans

  (* is [f] valid (true for every assignment)? None: yes; Some model: a counterexample *)
  let prove s f = match check s (bnot f) with Unsat -> `Proved | Sat m -> `Refuted m | Unknown x -> `Unknown x
end

(* a model as an environment for [eval] *)
let env_of (m : (string * string) list) x = List.assoc_opt x m
