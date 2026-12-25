(* The barrel back end's code: ops of hw/src/bisa.ml with label targets,
   laid out as ISA A (one op a word) or packed into ISA B words (two ops a
   word: a list scheduler per basic block, bisa.ml section 4's rules). *)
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

(* An op after which the next one is not reached in order. *)
let ends_block (o : B.op) = B.jumps o

let ops_of l = List.filter_map (function Op o -> Some o | Lab _ -> None) l

(* ---------------- Basic blocks ---------------- *)

(* Blocks: maximal runs of ops with no label inside and no jump but the last. *)
let blocks (l : ins list) =
  let out = ref [] and cur = ref [] and labs = ref [] in
  let close () =
    if !cur <> [] || !labs <> [] then out := (List.rev !labs, List.rev !cur) :: !out;
    cur := [];
    labs := []
  in
  List.iter
    (function
      | Lab l ->
          if !cur <> [] then close ();
          labs := l :: !labs
      | Op o ->
          cur := o :: !cur;
          if ends_block o then close ())
    l;
  close ();
  List.rev !out

(* ---------------- B scheduling ---------------- *)

let inter a b = List.exists (fun r -> List.mem r b) a

(* [dep a b]: b (later) must go in a later word than a; [same_ok]: they
   may share a word (a WAR pair, or a flag-setting compute op and the
   branch that reads its flags, the compute op in X). *)
let relation ~crc_wide (a : B.op) (b : B.op) =
  let ea = B.effects ~crc_wide a and eb = B.effects ~crc_wide b in
  let raw = inter ea.w eb.r and waw = inter ea.w eb.w and war = inter ea.r eb.w in
  let fraw = ea.wf && eb.rf and fwaw = ea.wf && eb.wf and fwar = ea.rf && eb.wf in
  let ctl_order = B.cls a = B.Control && B.cls b = B.Control in
  let mem_order = B.memory a && B.memory b in
  let jump_b = B.jumps b in
  if raw || waw || ctl_order || mem_order then `After
  else if fraw then if (match b with B.B _ -> true | _ -> false) && B.cls a = B.Compute then `Same_as_x else `After
  else if fwaw then `After
  else if war || fwar || jump_b then `Same_or_after
  else `Free

(* Pack one block into pairs. Order kept for anything dependent; a jump
   stays last. *)
let schedule ?(crc_wide = fun _ -> false) (ops : B.op list) : B.pair list =
  let a = Array.of_list ops in
  let n = Array.length a in
  let rel = Array.make_matrix n n `Free in
  for i = 0 to n - 1 do
    for j = i + 1 to n - 1 do
      rel.(i).(j) <- relation ~crc_wide a.(i) a.(j)
    done
  done;
  (* a jump must come after every op of the block *)
  let word = Array.make n (-1) in
  let slot = Array.make n `None in
  let words = ref [] in
  let w = ref 0 in
  let left = ref n in
  while !left > 0 do
    (* ready for word !w: every predecessor placed in an earlier word, or
       in this word where allowed *)
    let placed_before i = word.(i) >= 0 && word.(i) < !w in
    let ok_now j ~x_in_word ~y_in_word =
      word.(j) < 0
      &&
      let fine = ref true in
      let here i = placed_before i || x_in_word = Some i || y_in_word = Some i in
      for i = 0 to j - 1 do
        if !fine then
          match rel.(i).(j) with
          | `Free -> if B.jumps a.(j) && not (here i) then fine := false
          | `After -> if not (placed_before i) then fine := false
          | `Same_or_after -> if not (here i) then fine := false
          | `Same_as_x -> if not (placed_before i || x_in_word = Some i) then fine := false
      done;
      !fine
    in
    (* pick Y: the first ready op in order (it may be any class); X: a ready compute op *)
    let first_ready pred ~x ~y =
      let r = ref None in
      for j = 0 to n - 1 do
        if !r = None && pred j && ok_now j ~x_in_word:x ~y_in_word:y then r := Some j
      done;
      !r
    in
    (* try X first among compute ops so a Y branch can read its flags *)
    let x0 = first_ready (fun j -> B.cls a.(j) = B.Compute && not (B.jumps a.(j))) ~x:None ~y:None in
    let y0 = first_ready (fun j -> Some j <> x0) ~x:x0 ~y:None in
    let x, y =
      match (x0, y0) with
      | Some x, Some y ->
          let p = { B.x = a.(x); y = a.(y) } in
          if B.pair_error ~crc_wide p = None then (Some x, Some y)
          else
            (* the first ready op alone, as Y unless it is the only compute *)
            let f = min x y in
            if B.cls a.(f) = B.Compute && not (B.jumps a.(f)) then (Some f, None) else (None, Some f)
      | Some x, None -> (Some x, None)
      | None, Some y -> (None, Some y)
      | None, None -> failwith "Barrel_code.schedule: nothing ready"
    in
    (* keep order sane: if Y comes before X in program order and X is
       placed with it, fine (both read at the word's start) *)
    let px = match x with Some i -> word.(i) <- !w; slot.(i) <- `X; decr left; a.(i) | None -> B.Nop in
    let py = match y with Some i -> word.(i) <- !w; slot.(i) <- `Y; decr left; a.(i) | None -> B.Nop in
    words := { B.x = px; y = py } :: !words;
    incr w
  done;
  ignore slot;
  List.rev !words

(* ---------------- Layout ---------------- *)

type laid_a = { a_ops : B.op array; a_label : (int, int) Hashtbl.t }
type laid_b = { b_words : B.pair array; b_label : (int, int) Hashtbl.t; b_blocks : (int * int) list (* start, words *) }

let resolve tbl l = match Hashtbl.find_opt tbl l with Some a -> a | None -> failwith (Printf.sprintf "Barrel_code: label %d not placed" l)

let layout_a (l : ins list) =
  let tbl = Hashtbl.create 64 in
  let n = ref 0 in
  List.iter (function Lab x -> Hashtbl.replace tbl x !n | Op _ -> incr n) l;
  let ops = Array.of_list (List.map (retarget (resolve tbl)) (ops_of l)) in
  { a_ops = ops; a_label = tbl }

let layout_b ?crc_wide (l : ins list) =
  let tbl = Hashtbl.create 64 in
  let packed = List.map (fun (labs, ops) -> (labs, schedule ?crc_wide ops)) (blocks l) in
  let n = ref 0 in
  let starts = ref [] in
  List.iter
    (fun (labs, ws) ->
      List.iter (fun x -> Hashtbl.replace tbl x !n) labs;
      starts := (!n, List.length ws) :: !starts;
      n := !n + List.length ws)
    packed;
  let fix (p : B.pair) = { B.x = retarget (resolve tbl) p.x; y = retarget (resolve tbl) p.y } in
  { b_words = Array.of_list (List.concat_map (fun (_, ws) -> List.map fix ws) packed); b_label = tbl; b_blocks = List.rev !starts }

(* Words of a straight-line op sequence (a timing segment), with jumps as
   block ends, packed as B does. *)
let b_count ?crc_wide (ops : B.op list) =
  let rec split acc cur = function
    | [] -> List.rev (if cur = [] then acc else List.rev cur :: acc)
    | o :: r -> if B.jumps o then split (List.rev (o :: cur) :: acc) [] r else split acc (o :: cur) r
  in
  List.fold_left (fun s b -> s + List.length (schedule ?crc_wide b)) 0 (split [] [] ops)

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
