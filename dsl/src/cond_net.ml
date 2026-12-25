(* Watched conditions into entries of the barrel chip's condition unit
   (hw/src/cond.ml, the spec of record; Bisa section 1). Shared by the
   compiler (compile/barrel_lower.ml, which emits the entries' use and
   configuration) and the checker (barrel_model.ml, which counts them), so
   the two count the same entries.

   An entry: 2 sources (a pin's synchronised level, a soft flag, another
   entry's out), a 16-bit LUT over (a, a', b, b') (a' the previous
   cycle's), a mode (plain; held: f stable for thr + 1 cycles) and a
   12-bit threshold. Entries 0-3 have the counter (and the stamp and the
   filter, unused here), so a held entry, and a net (a port's clock or
   rnet: bchip's nets are the L of entries 0-3, no lag), must be one of them.

   A condition (a 1-bit expression of [is], [rises], [falls], [stable],
   1-bit vars and [&:] [|:] [^:] [~:]) becomes a tree of entries:
   - a sub-expression over at most 2 sources is one LUT; over more, its
     operands are entries of their own (one cycle a hop);
   - [stable c ~for_:n] is a held entry with L = c, thr = n - 1 (n <=
     4096); longer, a chain of held entries (stable (stable c 4096) m =
     stable c (4095 + m)); a run-time length is one held entry whose thr
     the code writes as the watching step starts (capped at 4095);
   - [stable (is p high) n |: stable (is p low) n] (p unchanged for n
     samples) is one held entry over a = a', thr = n - 2;
   - a 1-bit var is a soft flag (the code mirrors every store into it; a
     store restarts the held entries that read it: a CLR of their
     counters, as proto.mli's stable has it).
   Exact timing (cond.ml section 2): an entry's out is its condition [d +
   1] cycles late, d its sources' (a pin: 2, the synchroniser; a flag:
   1 after its SFLG's W; an entry: its own); so a condition over pins
   only is 3 cycles late, each hop above adds 1. A held entry's out is
   exactly [stable] of its input, that late. *)
open Ir

exception Unsupported of string

let unsupported fmt = Printf.ksprintf (fun s -> raise (Unsupported s)) fmt

type src = Pin of pin | Flag of int (* var id *) | Ent of int | Zero
type mode = Plain | Held
type thr = Static of int | Runtime of expr (* the length; thr = its value - 1 *)

type entry = {
  a : src;
  b : src;
  lut : int;
  mode : mode;
  thr : thr;
  restarts : int list; (* vars whose store zeroes this entry's counter *)
}

let entries = 8
let low_entries = 4 (* with counter, stamp and filter; the nets *)
let max_thr = 4095
let max_len = max_thr + 1 (* one held entry *)

type t = {
  mutable es : entry list; (* index order *)
  mutable net : int list; (* entries that are nets *)
  mutable fired : int list; (* entries whose fired bit the code uses (owned by its thread) *)
  mutable flags : int list; (* var ids read, soft flag order *)
}

let create () = { es = []; net = []; fired = []; flags = [] }
let size t = List.length t.es
let entry t i = List.nth t.es i

let src_key = function Pin p -> `P p.pin_id | Flag v -> `F v | Ent e -> `E e | Zero -> `Z
let key e = (src_key e.a, src_key e.b, e.lut, e.mode, e.thr, List.sort compare e.restarts)

let add t e =
  let k = key e in
  let rec ix i = function [] -> None | x :: r -> if key x = k then Some i else ix (i + 1) r in
  match ix 0 t.es with
  | Some i -> i
  | None ->
      t.es <- t.es @ [ e ];
      List.length t.es - 1

(* does an entry need entries 0-3 *)
let low t i = (entry t i).mode = Held || List.mem i t.net

(* ---------------- Boolean functions over (a, a', b, b') ---------------- *)

(* a function of its sources' current and previous values *)
type fn = { srcs : src list; f : (src -> bool -> bool) -> bool (* look s prev *) }

let same a b = src_key a = src_key b
let union a b = List.fold_left (fun acc s -> if List.exists (same s) acc then acc else acc @ [ s ]) a b
let leaf ?(prev = false) s = { srcs = [ s ]; f = (fun look -> look s prev) }
let const v = { srcs = []; f = (fun _ -> v) }
let fnot x = { x with f = (fun l -> not (x.f l)) }
let lift2 op x y = { srcs = union x.srcs y.srcs; f = (fun l -> op (x.f l) (y.f l)) }

(* the LUT: bit {b', b, a', a} (cond.ml section 1) *)
let lut_of (x : fn) =
  let a, b = match x.srcs with [] -> (Zero, Zero) | [ a ] -> (a, Zero) | [ a; b ] -> (a, b) | _ -> assert false in
  let v = ref 0 in
  for idx = 0 to 15 do
    let bit j = (idx lsr j) land 1 = 1 in
    let look s prev = if same s a && a <> Zero then bit (if prev then 1 else 0) else if same s b && b <> Zero then bit (if prev then 3 else 2) else false in
    if x.f look then v := !v lor (1 lsl idx)
  done;
  (a, b, !v)

let plain t (x : fn) =
  let a, b, lut = lut_of x in
  add t { a; b; lut; mode = Plain; thr = Static 0; restarts = [] }

(* x as an entry's out *)
let as_ent t (x : fn) =
  match x.srcs with
  | [ (Ent _ as s) ] when lut_of x = (s, Zero, 0xAAAA) -> s
  | _ -> Ent (plain t x)

let rec vars (x : expr) =
  match x.e with
  | Reg ((Var | Result), _, id) -> [ id ]
  | Op (_, l) -> List.concat_map vars l
  | Stable (c, _) -> vars c
  | _ -> []

let flag t id = if not (List.mem id t.flags) then t.flags <- t.flags @ [ id ]

let rec comb t (x : expr) : fn =
  match x.e with
  | Is (p, High) -> leaf (Pin p)
  | Is (p, (Low | Released)) -> fnot (leaf (Pin p)) (* Released reads as not high, as the interpreter's [is] *)
  | Rises p -> lift2 ( && ) (leaf (Pin p)) (fnot (leaf ~prev:true (Pin p)))
  | Falls p -> lift2 ( && ) (fnot (leaf (Pin p))) (leaf ~prev:true (Pin p))
  | Reg ((Var | Result), _, id) when x.width = 1 ->
      flag t id;
      leaf (Flag id)
  | Reg (Param, n, _) -> unsupported "a param (%s) in a watched condition: store it into a 1-bit var first" n
  | Const "1" -> const true
  | Const "0" -> const false
  | Op ("|:", [ { e = Stable ({ e = Is (p, l1); _ }, Cycles n1); _ }; { e = Stable ({ e = Is (q, l2); _ }, Cycles n2); _ } ])
    when p.pin_id = q.pin_id && n1 = n2 && n1 >= 2 && n1 - 1 <= max_len && (l1 = High) <> (l2 = High) ->
      (* stable (is p high) n |: stable (is p low) n: p unchanged over n
         samples, one held entry over "a = a'" (n - 1 cycles of it) *)
      let a, b, lut = lut_of (lift2 ( = ) (leaf (Pin p)) (leaf ~prev:true (Pin p))) in
      leaf (Ent (add t { a; b; lut; mode = Held; thr = Static (n1 - 2); restarts = [] }))
  | Op ("~:", [ y ]) when x.width = 1 -> fnot (comb t y)
  | Op (("&:" | "|:" | "^:") as o, l) when x.width = 1 && l <> [] ->
      let op = match o with "&:" -> ( && ) | "|:" -> ( || ) | _ -> ( <> ) in
      List.fold_left (fun acc y -> join t op acc (comb t y)) (comb t (List.hd l)) (List.tl l)
  | Stable (c, len) -> leaf (stable t c len)
  | Has_data _ | Has_room _ -> unsupported "a has_data / has_room combined with other inputs by & or ^ (the condition unit has no channel sources)"
  | _ -> unsupported "a watched condition over %s (store it into a 1-bit var first)" (match x.e with Op (o, _) -> o | Mux _ -> "mux" | Select _ -> "a bit select" | _ -> "a wide value")

(* two operands into at most 2 sources: the wider ones become entries *)
and join t op x y =
  let n a b = List.length (union a.srcs b.srcs) in
  if n x y <= 2 then lift2 op x y
  else
    let ex () = leaf (as_ent t x) and ey () = leaf (as_ent t y) in
    if List.length x.srcs >= List.length y.srcs && n (ex ()) y <= 2 then lift2 op (ex ()) y
    else if n x (ey ()) <= 2 then lift2 op x (ey ())
    else if n (ex ()) y <= 2 then lift2 op (ex ()) y
    else lift2 op (ex ()) (ey ())

(* [stable c ~for_:len]: a held entry (a chain past 4096 cycles) *)
and stable t c len : src =
  let fc = comb t c in
  let base = if List.length fc.srcs <= 2 then fc else leaf (as_ent t fc) in
  let restarts = vars c in
  let held ?(restarts = []) (x : fn) thr =
    let a, b, lut = lut_of x in
    Ent (add t { a; b; lut; mode = Held; thr; restarts })
  in
  match len with
  | Cycles n when n <= 1 -> as_ent t base
  | Cycles n when (n - 2) / max_thr + 1 > low_entries ->
      unsupported "stable for %d cycles: %d held entries chained (4096 cycles each); the condition unit has %d with a counter" n ((n - 2) / max_thr + 1) low_entries
  | Cycles n ->
      (* stable (stable c 4096) m = stable c (4095 + m) *)
      let rec chain x n restarts = if n <= max_len then held ~restarts x (Static (n - 1)) else chain (leaf (held ~restarts x (Static max_thr))) (n - max_thr) [] in
      chain base n restarts
  | Cycles_of (e, _) -> held ~restarts base (Runtime e)

(* ---------------- Uses ---------------- *)

(* an edge outside every [stable]: the condition is a pulse; the code
   waits on its fired bit (cleared as the watching step starts) *)
let rec has_edge (x : expr) =
  match x.e with
  | Rises _ | Falls _ -> true
  | Op (_, l) -> List.exists has_edge l
  | _ -> false

(* how the barrel sees a condition *)
type use =
  | Always
  | Never
  | Pin_low of pin (* Bisa.src_pin_low: no entry *)
  | Level of int
  | Fired of int (* the entry's sticky rise *)

let use ?(fired = false) t (x : expr) =
  match x.e with
  | Const "1" -> Always
  | Const "0" -> Never
  | Is (p, (Low | Released)) when not fired -> Pin_low p
  | _ ->
      let fx = comb t x in
      let e = match as_ent t fx with Ent e -> e | _ -> assert false in
      if fired || has_edge x then (
        if not (List.mem e t.fired) then t.fired <- t.fired @ [ e ];
        Fired e)
      else Level e

(* the || terms of a condition (has_data / has_room terms are barrel sources) *)
let rec or_terms (x : expr) = match x.e with Op ("|:", l) when x.width = 1 -> List.concat_map or_terms l | _ -> [ x ]
let is_chan (x : expr) = match x.e with Has_data _ | Has_room _ -> true | _ -> false

(* a port net (a clock we follow, a pin a tx port reads): a plain copy *)
let net t (p : pin) =
  let e = plain t (leaf (Pin p)) in
  if not (List.mem e t.net) then t.net <- t.net @ [ e ];
  e

(* the held entries a store into var [id] restarts *)
let restarted t id = List.concat (List.mapi (fun i e -> if List.mem id e.restarts then [ i ] else []) t.es)

(* the entries with a run-time length under entry [i] (written as the step starts) *)
let rec runtime t i =
  let e = entry t i in
  let sub = function Ent j -> runtime t j | _ -> [] in
  (match e.thr with Runtime x -> [ (i, x) ] | Static _ -> []) @ sub e.a @ sub e.b

let runtime_of_use t = function Level i | Fired i -> runtime t i | _ -> []

(* entries needing 0-3 *)
let lows t = List.filter (low t) (List.init (size t) Fun.id)

(* the condition-unit part of a WAIT's condition (its || terms that are
   not channel sources) *)
let wait_cond (x : expr) =
  match List.filter (fun y -> not (is_chan y)) (or_terms x) with [] -> None | [ c ] -> Some c | c :: _ as l -> Some { c with e = Op ("|:", l) }

(* ---------------- A process's conditions, before its code ---------------- *)

(* Every condition a process watches, as its code uses them: a wait's
   ([wait_cond]), a machine's ~on ([~fired]), a stream's [~until], and
   the edges and stables read in expressions (their levels). Built
   before the code, so a store into a var knows its soft flag and the
   held entries it restarts wherever it comes. *)
let arms = function
  | Expect (_, l) | By_receiver l | Wait (_, _, _, l) | Crc { over = l; _ } -> [ l ]
  | Stuffed { over; else_; _ } | Chars { over; else_; _ } -> over :: Option.to_list else_
  | Stream { else_ = Some l; _ } -> [ l ]
  | Receive (_, Some { else_; _ }, f) -> [ f; else_ ]
  | Monitored { over; else_ } -> [ over; else_ ]
  | Arbitration { over; _ } -> [ over ]
  | Branch (_, a, b) -> [ a; b ]
  | Send (_, f) | Receive (_, None, f) -> [ f ]
  | Machine { states; _ } -> List.map snd states
  | _ -> []

let plain_exprs = function
  | Field { x; bits; into } -> (x :: Option.to_list bits) @ Option.to_list into
  | Expect (c, _) | Reserved c | Skip c -> [ c ]
  | Stream { words; count; _ } -> Option.to_list words @ Option.to_list count
  | Crc { ok; _ } | Chars { ok; _ } -> Option.to_list ok
  | Stuffed { value; _ } -> Option.to_list value
  | Arbitration { won; _ } -> [ won ]
  | Branch (c, _, _) -> [ c ]
  | Assign (_, x) | Pop (_, x) | Push (_, x) -> [ x ]
  | Wait (_, _, el, _) -> Option.to_list el
  | _ -> []

let rec reads (x : expr) =
  match x.e with
  | Rises _ | Falls _ | Stable _ -> [ x ]
  | Op (_, l) | Concat l -> List.concat_map reads l
  | Mux (s, l) | Shift (s, l) -> List.concat_map reads (s :: l)
  | Select (a, _, _) -> reads a
  | _ -> []

let prescan t (p : process) =
  let rec node n =
    (match n with
    | Wait (c, _, _, _) -> Option.iter (fun c -> ignore (use t c)) (wait_cond c)
    | Machine { on; _ } -> List.iter (fun (c, _) -> if not (is_chan c) then ignore (use ~fired:true t c)) on
    | Stream { until = Some u; _ } when not (is_chan u) -> ignore (use t u)
    | _ -> ());
    List.iter (fun x -> List.iter (fun y -> ignore (use t y)) (reads x)) (plain_exprs n);
    List.iter (List.iter node) (arms n)
  in
  List.iter (fun (tr : transaction) -> List.iter node tr.body) p.transactions
