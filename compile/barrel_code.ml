(* The barrel back end's code: ops of hw/src/bisa.ml with label targets,
   laid out as ISA A (one op a word). *)
module B = Js_asic.Bisa

type ins = Op of B.op | Lab of int

type t = { mutable rev : ins list; mutable labels : int }

let create () = { rev = []; labels = 0 }

let new_label c =
  c.labels <- c.labels + 1;
  c.labels

let emit c o = c.rev <- Op o :: c.rev
let place c l = c.rev <- Lab l :: c.rev
let code c = List.rev c.rev

(* ---------------- Targets ---------------- *)

let target (o : B.op) =
  match o with
  | B { target; _ } | Bi { target; _ } | Dbnz { target; _ } | Jmp { target } | Call { target } | On { target; _ } -> Some target
  | Wait { src1; target; _ } when src1 <> B.src_none -> Some target
  | _ -> None

let retarget f (o : B.op) : B.op =
  match o with
  | B r -> B { r with target = f r.target }
  | Bi r -> Bi { r with target = f r.target }
  | Dbnz r -> Dbnz { r with target = f r.target }
  | Wait r when r.src1 <> B.src_none -> Wait { r with target = f r.target }
  | Jmp { target } -> Jmp { target = f target }
  | Call { target } -> Call { target = f target }
  | On r -> On { r with target = f r.target }
  | o -> o

let ops_of l = List.filter_map (function Op o -> Some o | Lab _ -> None) l

(* ---------------- Layout ---------------- *)

type laid_a = { a_ops : B.op array; a_label : (int, int) Hashtbl.t }

let resolve tbl l = match Hashtbl.find_opt tbl l with Some a -> a | None -> failwith (Printf.sprintf "Barrel_code: label %d not placed" l)

let layout_a (l : ins list) =
  let tbl = Hashtbl.create 64 in
  let n = ref 0 in
  List.iter (function Lab x -> Hashtbl.replace tbl x !n | Op _ -> incr n) l;
  let ops = Array.of_list (List.map (retarget (resolve tbl)) (ops_of l)) in
  { a_ops = ops; a_label = tbl }

(* ---------------- Peephole ---------------- *)

let neg_cc (cc : B.cc) : B.cc option =
  match cc with Z -> Some NZ | NZ -> Some Z | C -> Some NC | NC -> Some C | P -> Some NP | NP -> Some P | N | Always -> None

let terminal (o : B.op) = match o with Jmp _ | Ret | Done | Fail _ | B { cc = Always; _ } -> true | _ -> false

(* Jump threading, jumps to the next op, inverted branches over a jump,
   unreachable ops, unused labels; [keep]: labels referenced from outside
   (entries). Repeated to a fixed point. *)
let optimize ~keep (l : ins list) =
  let once l =
    let a = Array.of_list l in
    let n = Array.length a in
    (* label -> the first op at or after it *)
    let first = Hashtbl.create 64 in
    let next_op = Array.make (n + 1) None in
    for i = n - 1 downto 0 do
      next_op.(i) <- (match a.(i) with Op o -> Some o | Lab _ -> next_op.(i + 1))
    done;
    Array.iteri (fun i x -> match x with Lab l -> Hashtbl.replace first l next_op.(i) | Op _ -> ()) a;
    (* thread: a label whose first op is JMP L2 *)
    let rec final seen lb =
      if List.mem lb seen then lb
      else match Hashtbl.find_opt first lb with Some (Some (Jmp { target })) -> final (lb :: seen) target | _ -> lb
    in
    let l = List.map (function Op o -> Op (retarget (final []) o) | x -> x) l in
    (* JMP to a terminal op: the op itself *)
    let l =
      List.map
        (function
          | Op (Jmp { target }) as x -> (
              match Hashtbl.find_opt first target with Some (Some ((Ret | Done | Fail _) as t)) -> Op t | _ -> x)
          | x -> x)
        l
    in
    (* B cc L1; JMP L2; L1: -> B !cc L2; L1: *)
    let rec inv = function
      | Op (B { cc; target = l1 }) :: Op (Jmp { target = l2 }) :: (Lab l1' :: _ as rest) when l1 = l1' && neg_cc cc <> None ->
          Op (B { cc = Option.get (neg_cc cc); target = l2 }) :: inv rest
      | Op (Bi ({ kind = (Beq | Bne) as k; target = l1; _ } as b)) :: Op (Jmp { target = l2 }) :: (Lab l1' :: _ as rest) when l1 = l1' ->
          Op (Bi { b with kind = (if k = Beq then Bne else Beq); target = l2 }) :: inv rest
      | x :: r -> x :: inv r
      | [] -> []
    in
    let l = inv l in
    (* a jump to the next op *)
    let rec nxt = function
      | (Op (Jmp { target }) | Op (B { target; _ }) | Op (Bi { target; _ })) :: rest
        when let rec labs = function Lab x :: r -> x = target || labs r | _ -> false in
             labs rest ->
          nxt rest
      | x :: r -> x :: nxt r
      | [] -> []
    in
    let l = nxt l in
    (* unreachable: after a terminal op until a label *)
    let rec dead = function
      | Op o :: rest when terminal o ->
          let rec skip = function Op _ :: r -> skip r | r -> r in
          Op o :: dead (skip rest)
      | x :: r -> x :: dead r
      | [] -> []
    in
    let l = dead l in
    (* unused labels *)
    let used = Hashtbl.create 64 in
    List.iter (fun l -> Hashtbl.replace used l ()) keep;
    List.iter (function Op o -> (match target o with Some t -> Hashtbl.replace used t () | None -> ()) | Lab _ -> ()) l;
    List.filter (function Lab x -> Hashtbl.mem used x | Op _ -> true) l
  in
  let rec fix l k =
    let l' = once l in
    if l' = l || k = 0 then l' else fix l' (k - 1)
  in
  fix l 20
