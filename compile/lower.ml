(* Steps, frames and machines into words (isa.ml section 9). Each IR step
   is one [Code.record] of the cycles the checker charges for it; a list of
   steps is lowered with its continuation (what follows it), so a jump to
   a join, the transaction's end or a state folds into the NX of the last
   word, as the ISA allows per format. *)
open Protodsl
open Ir
open Target
module I = Js_asic.Isa
module C = Code
module Cost = Proto.Cost

type cont = Fall (* the next word *) | Jump of C.label | End (* the transaction ends: DONE *)

(* A context (isa.ml section 10), its handlers still labels. *)
type ctx = {
  line : int;
  crc : int option;
  parity : (bool * bool) option;
  stuff : (int * bool option) option;
  chars : ([ `Even | `Odd ] option * int * int option) option;
  mon : bool;
  arb : bool;
  mon_in : bool;
  won : int option;
  h_reg : C.label option;
  h_mon : C.label option;
  mon_dc : bool; (* mon, mon_in: don't care *)
}

(* The machine around a step: its states' labels and the armed set (a
   mask over the ~on table) inside it. *)
type scope = { sid : int; states : (int * C.label) list; set : int }

type region =
  | Rcrc of int
  | Rpar of bool * bool
  | Rstf of int * bool option * C.label option
  | Rchr of [ `Even | `Odd ] option * int * int option * C.label option
  | Rmon of C.label option
  | Rarb

(* A frame being lowered. *)
type frame = {
  line : line;
  ls : int; (* line slot *)
  recv : bool; (* the transfer is a receive *)
  won : int option;
  mutable sends : bool; (* this side sends the items here *)
  mutable rx : bool; (* inside by_receiver *)
  mutable regions : region list; (* innermost first *)
  mutable started : bool;
  mutable last_items : C.cw list; (* the items the next word may follow *)
  mutable pre : (node * (I.payload * leaf option) list) option; (* the first item's, worked out in the setup *)
  after : C.label; (* where the transfer goes on: an until end's T *)
}

(* What a leaf event runs: an item's ~else_ (ends in fail or goto), or a
   hunt's (then the steps after the receive). *)
and leaf = Memo of node list | Cont of node list * cont

type t = {
  env : env;
  c : C.t;
  mutable ons : (I.cond * C.label) list; (* the ~on table *)
  mutable sets : int list; (* the set table: entry k + 1 *)
  mutable ctxs : ctx list;
  mutable deferred : (unit -> unit) list;
  mutable memo : ((node list * int) * C.label) list;
  mutable pending_mid : int;
  mutable mid_at : (C.label * int) list;
  mutable issues : string list;
  mutable next_sid : int;
  mutable done_l : C.label option;
  mutable fails : (int * C.label) list; (* one pure end word per error, for branches and handlers to go to *)
  mutable entries : C.label list;
  mutable tr : string;
}

let issue st fmt = Printf.ksprintf (fun s -> if not (List.mem s st.issues) then st.issues <- st.issues @ [ s ]) fmt

let create env =
  {
    env;
    c = C.create ();
    ons = [];
    sets = [];
    ctxs = [];
    deferred = [];
    memo = [];
    pending_mid = 0;
    mid_at = [];
    issues = [];
    next_sid = 1;
    done_l = None;
    fails = [];
    entries = [];
    tr = "";
  }

(* ---------------- Words ---------------- *)

let can_mid (w : I.word) =
  match w.body with
  | I.Run { inf = false; _ } | I.Imm { inf = false; _ } | I.Timed { cont = false; _ } | I.Item { st = Some _; _ } -> true
  | I.Item { payload = I.Until { header = true; _ }; _ } -> true
  | _ -> false

let emit st ?(tgt = C.No) (w : I.word) =
  let w =
    if st.pending_mid > 0 && can_mid w then (
      let m = st.pending_mid in
      st.pending_mid <- 0;
      { w with head = { w.head with mid = m } })
    else w
  in
  C.emit ~tgt st.c w

let place st l =
  C.place st.c l;
  match List.assoc_opt l st.mid_at with Some m -> st.pending_mid <- m | None -> ()

let head nx = { I.nx; t = 0; mid = 0 }
let word nx body = { I.head = head nx; body }
let emit_bodies st bodies = List.map (fun b -> emit st (word I.Seq b)) bodies

let done_label st =
  match st.done_l with
  | Some l -> l
  | None ->
      let l = C.label st.c in
      st.done_l <- Some l;
      l

let target st = function Jump l -> l | End -> done_label st | Fall -> invalid_arg "target of Fall"

(* The shared pure end word of error [e] (placed after the code). *)
let fail_label st e =
  match List.assoc_opt e st.fails with
  | Some l -> l
  | None ->
      let l = C.label st.c in
      st.fails <- st.fails @ [ (e, l) ];
      l

(* A list that is one fail: it can be the shared word. *)
let only_fail = function [ Fail e ] -> Some e | _ -> None

(* Whether code [e] depends on the machine around it: a goto (to its
   states), or a machine with ~on (its armed set includes the outer's). *)
let rec scoped e =
  List.exists
    (fun n -> match n with Goto _ | Machine { on = _ :: _; _ } -> true | n -> List.exists scoped (arms n))
    e

let set_nx (w : C.cw) nx tgt =
  w.w <- { w.w with head = { w.w.head with nx } };
  w.tgt <- tgt

(* The last word of a step takes its continuation. *)
let finish_k (w : C.cw) = function
  | Fall -> set_nx w I.Next C.No
  | Jump l -> set_nx w I.Jmp (C.L l)
  | End -> set_nx w I.Done C.No

(* A continuation where no word of the step can take it. *)
let bare_k st k =
  match k with
  | Fall -> ()
  | End -> ignore (emit st (C.nop I.Done 0 0))
  | Jump l ->
      issue st "%s: a jump with no word to fold into (1 cycle more than the checker)" st.tr;
      ignore (emit st ~tgt:(C.L l) (C.nop I.Jmp 0 0))

let set_index st mask =
  match List.find_index (( = ) mask) st.sets with
  | Some i -> i + 1
  | None ->
      st.sets <- st.sets @ [ mask ];
      List.length st.sets

let session st ?(inf = false) f =
  let s = Expr.session ~inf st.env in
  let x = f s in
  let bodies, reg, flag = Expr.finish s in
  (bodies, x, reg, flag)

let map_cond flag (c : I.cond) = match c.src with I.Flag f -> { c with src = I.Flag (flag f) } | _ -> c

(* ---------------- Names, for the records ---------------- *)

let short x =
  let s = Irshow.expr x in
  if String.length s > 28 then String.sub s 0 25 ^ "..." else s

let nname n = String.trim (List.hd (String.split_on_char '\n' (Irshow.node 0 n)))

let dest_name d = match d.e with Reg (_, n, _) -> n | Concat l -> String.concat "@" (List.map (fun p -> match p.e with Reg (_, n, _) -> n | _ -> "?") l) | _ -> "?"

(* ---------------- The checker's frame costs (proto.ml gaps, lead) ---------------- *)

let may_be_empty n =
  let zero_or_run_time x = match const_value x with Some k -> k = 0 | None -> true in
  match n with Field { bits = Some x; _ } | Skip x | Stream { words = Some x; _ } -> zero_or_run_time x | _ -> false

let rec gaps ~sending ~at st items =
  let uniq = List.sort_uniq compare in
  match items with
  | [] -> st
  | n :: rest ->
      let st =
        match n with
        | Branch (c, a, b) ->
            let st = List.map (fun (g, seen) -> (Cost.after_test g c, seen)) st in
            uniq (gaps ~sending ~at st a @ gaps ~sending ~at st b)
        | By_receiver l -> gaps ~sending:(not sending) ~at st l
        | Crc { over; _ } ->
            List.iter (fun (g, seen) -> at n (Cost.gap_cost g 0) ~first:(not seen)) (gaps ~sending ~at st over);
            [ (Cost.after_bit, true) ]
        | Stuffed { over; _ } | Chars { over; _ } | Monitored { over; _ } | Arbitration { over; _ } -> gaps ~sending ~at st over
        | _ ->
            let w = Cost.own_work ~sending n in
            List.iter (fun (g, seen) -> at n (Cost.gap_cost g w) ~first:(not seen)) st;
            let bits = (Cost.after_bit, true) in
            if may_be_empty n then uniq (bits :: List.map (fun (g, seen) -> (Cost.after_item g n w, seen)) st) else [ bits ]
      in
      gaps ~sending ~at st rest

let lead ~sending items =
  let most = ref 0 in
  ignore (gaps ~sending ~at:(fun _ k ~first -> if first then most := max !most k) [ (Cost.frame_start, false) ] items);
  !most

let sub_items = function
  | By_receiver l | Crc { over = l; _ } | Chars { over = l; _ } | Stuffed { over = l; _ } | Monitored { over = l; _ } | Arbitration { over = l; _ } -> l
  | Branch (_, a, b) -> a @ b
  | _ -> []

let rec exists_item p n = p n || List.exists (exists_item p) (sub_items n)
let rec untils n = (match n with Stream { until = Some c; _ } -> [ c ] | _ -> []) @ List.concat_map untils (sub_items n)
let counted_stream = function Stream { count = Some _; _ } -> true | _ -> false

let rec ends_counted l =
  match List.rev l with
  | n :: _ -> ( match n with Stream { count = Some _; _ } -> true | Crc { over; _ } | Stuffed { over; _ } | Chars { over; _ } -> ends_counted over | _ -> false)
  | [] -> false

(* The counted stream of a frame, and the ~ok of the crc it ends. *)
let rec find_counted ok l =
  List.find_map
    (fun n ->
      match n with
      | Stream { count = Some count; ch; until; else_; _ } -> Some ((ch, until, count, else_), ok)
      | Crc { ok = o; over; _ } -> find_counted (if ends_counted over then o else ok) over
      | n -> find_counted ok (sub_items n))
    l

(* The first item with bits a frame reaches (through regions), and whether
   this side sends it. *)
let rec first_leaf ~sending l =
  match l with
  | [] -> None
  | n :: _ -> (
      match n with
      | By_receiver l -> first_leaf ~sending:(not sending) l
      | Crc { over; _ } | Stuffed { over; _ } | Chars { over; _ } | Monitored { over; _ } | Arbitration { over; _ } -> first_leaf ~sending over
      | Branch _ -> None
      | n -> Some (n, sending))

(* The frame's items after the first, flattened (to see what follows a
   first item that may have no bits). *)
let rec leaves l = List.concat_map (fun n -> match sub_items n with [] -> [ n ] | s -> (match n with Branch _ -> [ n ] | _ -> leaves s)) l

(* ---------------- Lengths ---------------- *)

let level = function Low -> I.Low | High -> I.High | Released -> I.Released
let max_to p = (1 lsl I.to_bits p) - 1

(* A run-time length's register (a var's, or the value worked out). *)
let length_reg s x =
  match x.e with
  | Reg (_, _, id) -> (
      match (reg_of s.Expr.env id).place with
      | Rf at -> I.R at
      | Fl _ -> unsupported "a length of 1 bit")
  | _ -> ( match Expr.regs s x with r :: _ -> r | [] -> unsupported "length %s" (Irshow.expr x))

let timed_len st s t =
  match t with
  | Cycles k -> [ I.Cycles k ]
  | Cycles_of (x, b) ->
      let floor = match b with None -> 0 | Some (Cycles k) -> k | Some (Cycles_of _) -> unsupported "a run-time ~min" in
      if x.width > 32 then unsupported "a length of %d bits" x.width;
      if floor >= 1 lsl I.floor_bits st.env.p then unsupported "a length floor of %d cycles" floor;
      [ I.From { r = length_reg s x; two = x.width > 16; floor } ]

(* A TS = 0 length over the TO field: a chain of CONT words. *)
let chain st len =
  match len with
  | [ I.Cycles k ] when k > max_to st.env.p ->
      let m = max_to st.env.p in
      let rec go k = if k <= m then [ k ] else m :: go (k - m) in
      List.map (fun k -> I.Cycles k) (go k)
  | l -> l

let map_len reg = function I.From f -> I.From { f with r = reg f.r } | l -> l

(* ---------------- Contexts ---------------- *)

let context st (fr : frame) =
  let find f = List.find_map f fr.regions in
  let rec mon_in = function [] -> false | Rmon _ :: rest -> List.exists (function Rstf _ | Rchr _ -> true | _ -> false) rest | _ :: rest -> mon_in rest in
  (* a monitored region with no handler: this side does not drive its
     bits (don't care) *)
  let mon_dc = List.exists (function Rmon None -> true | _ -> false) fr.regions && not (List.exists (function Rmon (Some _) -> true | _ -> false) fr.regions) in
  let x =
    {
      line = fr.ls;
      crc = find (function Rcrc i -> Some i | _ -> None);
      parity = find (function Rpar (a, b) -> Some (a, b) | _ -> None);
      stuff = find (function Rstf (a, v, _) -> Some (a, v) | _ -> None);
      chars = find (function Rchr (p, s, o, _) -> Some (p, s, o) | _ -> None);
      mon = List.exists (function Rmon _ -> true | _ -> false) fr.regions;
      arb = List.exists (function Rarb -> true | _ -> false) fr.regions;
      mon_in = mon_in fr.regions;
      won = fr.won;
      h_reg = find (function Rstf (_, _, h) | Rchr (_, _, _, h) -> h | _ -> None);
      h_mon = find (function Rmon h -> h | _ -> None);
      mon_dc = false;
    }
  in
  let x = if mon_dc then { x with mon = false; mon_in = false; mon_dc = true } else x in
  (* a handler none (that event cannot happen here) and a don't-care
     monitored match anything *)
  let opt_ok a b = a = None || b = None || a = b in
  let fits (y : ctx) =
    y.line = x.line && y.crc = x.crc && y.parity = x.parity && y.stuff = x.stuff && y.chars = x.chars && y.arb = x.arb && y.won = x.won
    && opt_ok y.h_reg x.h_reg && opt_ok y.h_mon x.h_mon
    && (x.mon_dc || y.mon_dc || (y.mon = x.mon && y.mon_in = x.mon_in))
  in
  let merge (y : ctx) =
    let h a b = match a with Some _ -> a | None -> b in
    let y = if y.mon_dc && not x.mon_dc then { y with mon = x.mon; mon_in = x.mon_in; mon_dc = false } else y in
    { y with h_reg = h y.h_reg x.h_reg; h_mon = h y.h_mon x.h_mon }
  in
  match List.find_index fits st.ctxs with
  | Some i ->
      st.ctxs <- List.mapi (fun j y -> if j = i then merge y else y) st.ctxs;
      i
  | None ->
      st.ctxs <- st.ctxs @ [ x ];
      List.length st.ctxs - 1

(* ---------------- Items ---------------- *)

let chan_ix st ch =
  let i = chan st.env ch in
  i

let amount s x =
  match const_value x with
  | Some k ->
      if k >= 1 lsl 16 then unsupported "a count of %d" k;
      I.N k
  | None -> I.In (length_reg s x)

(* CONST words for a constant, in wire order: from the first bit, the most
   whole repeats of a pattern of at most 16 bits (proto.ml constant_words). *)
let consts (fr : frame) c ~expect =
  let b = match c.e with Const b -> b | _ -> unsupported "expect / reserved %s: not a constant" (Irshow.expr c) in
  let lsb = fr.line.bit_order = Lsb_first in
  let n = String.length b in
  let wire = if lsb then String.init n (fun i -> b.[n - 1 - i]) else b in
  let rec go i =
    if i >= n then []
    else
      let reps p =
        let rec k r = if r < 256 && i + ((r + 1) * p) <= n && String.sub wire (i + (r * p)) p = String.sub wire i p then k (r + 1) else r in
        k 1
      in
      let best, bp = List.fold_left (fun (m, mp) p -> if i + p <= n && p * reps p > m then (p * reps p, p) else (m, mp)) (0, 1) (List.init 16 succ) in
      let p = bp in
      let r = best / p in
      let pat = String.sub wire i p in
      let value =
        if lsb then List.fold_left (fun acc j -> acc lor if pat.[j] = '1' then 1 lsl j else 0) 0 (List.init p Fun.id)
        else int_of_string ("0b" ^ pat)
      in
      I.Const { value; len = p; reps = r; expect } :: go (i + (p * r))
  in
  go 0

let loc_of env x =
  match x.e with
  | Reg (_, _, id) -> ( match (reg_of env id).place with Rf at -> I.Reg (I.R at) | Fl f -> I.Flg f)
  | _ -> unsupported "%s: not a var" (Irshow.expr x)

(* DATA items for a field, in wire order. *)
let field_payloads st s (fr : frame) x bits into =
  let env = st.env in
  let parts_of x = match x.e with Concat l -> l | _ -> [ x ] in
  let is_var p = match (Cond.uninverted p).e with Reg _ -> true | _ -> false in
  let is_const p = match p.e with Const _ -> true | _ -> false in
  if fr.sends && bits = None && into = None && List.length (parts_of x) > 1
     && List.for_all (fun p -> is_var p || is_const p) (parts_of x) && List.exists is_const (parts_of x)
  then
    (* a concatenation of vars and constants: DATA per var, CONST per constant *)
    let parts = if fr.line.bit_order = Lsb_first then List.rev (parts_of x) else parts_of x in
    List.concat_map
      (fun p ->
        if is_const p then consts fr p ~expect:false
        else
          let loc = loc_of env (Cond.uninverted p) in
          if p.width > 255 then unsupported "a part of %d bits" p.width;
          [ I.Data { src = loc; len = p.width; count = I.All; into = None; inv = Cond.inverted p } ])
      parts
  else
  let srcs =
    if not fr.sends then List.map (fun p -> (loc_of env p, p.width, false)) (parts_of x)
    else if List.for_all is_var (parts_of x) then List.map (fun p -> (loc_of env (Cond.uninverted p), p.width, Cond.inverted p)) (parts_of x)
    else
      let v = Expr.operand s x in
      match v.k with
      | Expr.Regs { regs = r :: _; inv; off = 0 } -> [ (I.Reg r, x.width, inv) ]
      | Expr.Bit { src = I.Flag f; inv } -> [ (I.Flg f, 1, inv) ]
      | _ -> unsupported "field %s: not a value in registers" (Irshow.expr x)
  in
  let intos =
    match into with
    | Some i when fr.sends -> List.map (fun p -> Some (loc_of env p)) (parts_of i)
    | _ -> List.map (fun _ -> None) srcs
  in
  if List.length intos <> List.length srcs then unsupported "field ~into %s: not the parts of %s" (Irshow.expr (Option.get into)) (Irshow.expr x);
  let count0 =
    match bits with
    | None -> I.All
    | Some b -> (
        match const_value b with
        | Some k -> if k >= x.width then I.All else I.Fixed k
        | None -> I.Upto (length_reg s b))
  in
  let lsb = fr.line.bit_order = Lsb_first in
  (* isa.ml section 9: pieces of whole register words of at most 240 bits,
     then one of at most 255, in wire order: LSB first from the bottom, MSB
     first from the top (the top word may be part of one) *)
  let cut w = if w <= 255 then [ (0, w) ] else let rec go lo = if w - lo <= 255 then [ (lo, w) ] else (lo, lo + 240) :: go (lo + 240) in go 0 in
  let cut_top w =
    let rec go hi = if hi <= 255 then [ (0, hi) ] else let lo = 16 * ((hi - 240 + 15) / 16) in (lo, hi) :: go lo in
    go w
  in
  let off loc lo = match loc with I.Reg (I.R i) -> I.Reg (I.R (i + (lo / 16))) | l -> l in
  let pieces =
    List.concat_map
      (fun ((src, w, inv), into) ->
        List.map (fun (lo, hi) -> I.Data { src = off src lo; len = hi - lo; count = I.All; into = Option.map (fun i -> off i lo) into; inv }) (if lsb then cut w else cut_top w))
      (let l = List.combine srcs intos in
       if lsb then List.rev l else l)
  in
  List.mapi
    (fun i p ->
      match p with
      | I.Data d ->
          let count =
            if i = 0 then (
              match count0 with
              | I.Fixed k when k >= d.len ->
                  unsupported "field %s ~bits:%d: more than its first DATA piece (%d bits) holds" (Irshow.expr x) k d.len
              | c -> c)
            else if count0 = I.All then I.All
            else I.Rest
          in
          I.Data { d with count }
      | p -> p)
    pieces

(* An item's words, with their leaf events. *)
let payloads st s fr n : (I.payload * leaf option) list =
  match n with
  | Field { x; bits; into; _ } -> List.map (fun p -> (p, None)) (field_payloads st s fr x bits into)
  | Expect (c, e) -> List.map (fun p -> (p, if e = [] then None else Some (Memo e))) (consts fr c ~expect:(e <> []))
  | Reserved c -> List.map (fun p -> (p, None)) (consts fr c ~expect:false)
  | Skip x -> [ (I.Skip (amount s x), None) ]
  | Stream { ch; count = None; words; into; else_; _ } ->
      let words = match words with None -> I.N 1 | Some w -> amount s w in
      let leaf = match else_ with Some e -> Some (Memo e) | None -> None in
      [ (I.Stream { ch = chan_ix st ch; has_else = leaf <> None; words; into = Option.map (chan_ix st) into }, leaf) ]
  | Stream { ch; count = Some _; else_; _ } ->
      let leaf = match else_ with Some e -> Some (Memo e) | None -> None in
      [ (I.Until { ch = chan_ix st ch; has_else = leaf <> None; header = false; until = { inv = false; src = I.False }; count_to = I.Zero; count_w = 1; ok = None }, leaf) ]
  | _ -> unsupported "item %s" (nname n)

let map_payload reg flag (p : I.payload) =
  let loc = function I.Reg r -> I.Reg (reg r) | I.Flg f -> I.Flg (flag f) in
  let am = function I.In r -> I.In (reg r) | a -> a in
  match p with
  | I.Data d -> I.Data { d with src = loc d.src; into = Option.map loc d.into; count = (match d.count with I.Upto r -> I.Upto (reg r) | c -> c) }
  | I.Skip a -> I.Skip (am a)
  | I.Stream x -> I.Stream { x with words = am x.words }
  | I.Hunt ({ bound = I.Within w; _ } as h) -> I.Hunt { h with bound = I.Within { w with r = reg w.r } }
  | p -> p

let set_hs (fr : frame) =
  List.iter (fun (w : C.cw) -> match w.w.body with I.Item it -> w.w <- { w.w with body = I.Item { it with hs = true } } | _ -> ()) fr.last_items

(* ---------------- Steps ---------------- *)

let session_emit st ?inf f =
  let bodies, x, reg, flag = session st ?inf f in
  ignore (emit_bodies st bodies);
  (x, reg, flag)

let rec steps st sc l k =
  match l with
  | [] -> bare_k st k
  | [ n ] -> node st sc n k
  | n :: rest ->
      node st sc n Fall;
      steps st sc rest k

and run_step st ~what ~expect k f =
  let (), r = C.record st.c ~what:(st.tr ^ ": " ^ what) ~kind:C.Run_step ~expect f in
  match List.rev r.words with w :: _ -> finish_k w k | [] -> bare_k st k

and node st sc n k =
  try node' st sc n k
  with Unsupported m when not (String.contains m '|') -> raise (Unsupported (Printf.sprintf "%s | %s | %s" st.tr (nname n) m))

and node' st sc n k =
  let env = st.env in
  match n with
  | Assign (d, x) ->
      run_step st ~what:("assign " ^ dest_name d) ~expect:(Cost.stores d + Cost.assign_ops d x) k (fun () ->
          (* a concatenation's words high first or low first: the one that
             needs fewer words (no temps for a word an op still reads) *)
          let attempt up =
            try
              Ok
                (session st (fun s ->
                     s.Expr.up <- up;
                     Expr.assign s d x))
            with Unsupported m -> Error m
          in
          let best =
            match attempt false, attempt true with
            | Ok (a, (), _, _), Ok (b, (), _, _) -> if List.length b < List.length a then b else a
            | Ok (a, (), _, _), Error _ | Error _, Ok (a, (), _, _) -> a
            | Error m, Error _ -> unsupported "%s" m
          in
          ignore (emit_bodies st best))
  | Push (ch, x) ->
      let ci = chan_ix st ch in
      run_step st ~what:("push " ^ ch.chan_name) ~expect:(chunks x.width + Cost.ops x) k (fun () -> ignore (session_emit st (fun s -> Expr.push s ci x)))
  | Pop (ch, d) ->
      let ci = chan_ix st ch in
      run_step st ~what:("pop " ^ ch.chan_name) ~expect:(Cost.stores d) k (fun () -> ignore (session_emit st (fun s -> Expr.pop s ci d)))
  | Drive (p, l) ->
      let pin = match p.kind with Lanes _ -> unsupported "drive of lanes" | _ -> local_pin env p in
      run_step st ~what:("drive " ^ p.pin_name) ~expect:1 k (fun () ->
          ignore (emit st (word I.Seq (I.Run { c = Expr.cfalse; dl = 0; inf = false; op = I.Drv { pin; level = level l } }))))
  | Goto s ->
      let l = match List.assoc_opt s sc.states with Some l -> l | None -> unsupported "goto %d: no such state" s in
      ignore
        (C.record st.c ~what:(Printf.sprintf "%s: goto %d" st.tr s) ~kind:C.Run_step ~expect:1 (fun () ->
             ignore (emit st ~tgt:(C.L l) (C.nop I.Jmp 0 0))))
  | Fail e -> fail st e
  | Branch (c, a, b) -> branch st sc c a b k
  | Machine { start; states; on } -> machine st sc start states on k
  | Hold t -> hold st n t k
  | Wait (c, t, el, e) -> wait st sc n c t el e k
  | Send _ | Receive _ -> transfer st sc n k
  | _ -> unsupported "%s outside a frame" (nname n)

and fail st e =
  let foldable =
    C.ends_in_word st.c
    &&
    match C.last_word st.c with
    | Some w -> (
        w.w.head.nx = I.Next && w.w.head.mid = 0 && st.pending_mid = 0
        && match w.w.body with I.Run { inf = false; _ } | I.Imm { inf = false; _ } -> true | _ -> false)
    | None -> false
  in
  match C.last_word st.c with
  | Some w when foldable -> set_nx w I.Fail (C.Err e)
  | _ -> ignore (emit st ~tgt:(C.Err e) (C.nop I.Fail 0 0))

(* c's ops and BR on it (folded into a compare's word), to [t] when c holds
   ([neg]: when it does not). *)
and br_word st ?(inf = false) ~kind ~what ~expect c ~neg t =
  ignore
    (C.record st.c ~what:(st.tr ^ ": " ^ what) ~kind ~expect (fun () ->
         let bodies, cv, _, flag = session st ~inf (fun s -> Expr.cond s c) in
         let cv = map_cond flag cv in
         let cv = if neg then { cv with inv = not cv.inv } else cv in
         match List.rev bodies with
         | (I.Run r as last) :: before when (match Ops.br_foldable last with Some f -> cv.src = I.Flag f | None -> false) ->
             ignore (emit_bodies st (List.rev before));
             ignore (emit st ~tgt:(C.L t) (word I.Br (I.Run { r with c = cv; dl = max 1 r.dl })))
         | _ ->
             ignore (emit_bodies st bodies);
             ignore (emit st ~tgt:(C.L t) (C.nop ~c:cv ~inf I.Br 0 0))))

and branch st sc c a b k =
  let expect = 1 + Cost.ops c in
  let what = "branch " ^ short c in
  if a = [] && b = [] then run_step st ~what ~expect k (fun () -> ignore (session_emit st (fun s -> ignore (Expr.cond s c))))
  else
    match only_fail a, only_fail b with
    | Some e, _ when b <> [] || k = Fall ->
        (* an arm that only fails: BR to the error's shared end word *)
        br_word st ~kind:C.Run_step ~what ~expect c ~neg:false (fail_label st e);
        steps st sc b k
    | None, Some e when a <> [] ->
        br_word st ~kind:C.Run_step ~what ~expect c ~neg:true (fail_label st e);
        steps st sc a k
    | _ ->
    let join = C.label st.c in
    let tk = match k with Fall -> join | k -> target st k in
    (if a = [] then (
       br_word st ~kind:C.Run_step ~what ~expect c ~neg:false tk;
       steps st sc b k)
     else if b = [] then (
       br_word st ~kind:C.Run_step ~what ~expect c ~neg:true tk;
       steps st sc a k)
     else
       let else_l = C.label st.c in
       br_word st ~kind:C.Run_step ~what ~expect c ~neg:true else_l;
       steps st sc a (match k with Fall -> Jump join | k -> k);
       place st else_l;
       steps st sc b k);
    if k = Fall then place st join

and machine st sc start states on k =
  let env = st.env in
  let sid = st.next_sid in
  st.next_sid <- sid + 1;
  let labels = List.map (fun (s, _) -> (s, C.label st.c)) states in
  let exit = match k with Fall -> C.label st.c | k -> target st k in
  let base = List.length st.ons in
  if base + List.length on > env.p.on_entries then unsupported "%d ~on entries; the engine has %d" (base + List.length on) env.p.on_entries;
  let mask = List.fold_left (fun m i -> m lor (1 lsl (base + i))) sc.set (List.init (List.length on) Fun.id) in
  st.ons <- st.ons @ List.map (fun (c, s) -> (Cond.watched env c, List.assoc s labels)) on;
  let sc' = { sid; states = labels; set = mask } in
  let expect = List.fold_left (fun n (c, _) -> n + Cost.timer_ops c) 0 on in
  if expect > 0 then
    run_step st ~what:"machine ~on lengths" ~expect Fall (fun () -> ignore (session_emit st (fun s -> List.iter (fun (c, _) -> Expr.timer_lengths s c) on)));
  if on <> [] then st.pending_mid <- set_index st mask;
  let rec has_on n = match n with Machine { on = _ :: _; _ } -> true | n -> List.exists (List.exists has_on) (arms n) in
  let inner = List.exists (fun (_, b) -> List.exists has_on b) states in
  let order = List.filter (fun (s, _) -> s = start) states @ List.filter (fun (s, _) -> s <> start) states in
  let n = List.length order in
  List.iteri
    (fun i (s, body) ->
      let l = List.assoc s labels in
      if body = [] then C.alias st.c l ~to_:exit
      else (
        place st l;
        if inner && List.exists (fun (_, t) -> t = s) on then st.pending_mid <- set_index st mask;
        steps st sc' body (if i = n - 1 then k else match k with Fall -> Jump exit | k -> k)))
    order;
  if k = Fall then place st exit;
  if on <> [] then
    match k with
    | Fall -> st.pending_mid <- set_index st sc.set
    | Jump l -> st.mid_at <- (l, set_index st sc.set) :: st.mid_at
    | End -> ()

and hold st n t k =
  let len = ref [] in
  let (), _ =
    C.record st.c ~what:(st.tr ^ ": hold setup") ~kind:C.Setup ~expect:(Cost.setup n) (fun () ->
        let l, reg, _ = session_emit st (fun s -> timed_len st s t) in
        len := List.map (map_len reg) l)
  in
  last_next st;
  timed st ~c:{ I.inv = false; src = I.False } ~elapsed:None (chain st !len) ~t
    ~nx:(match k with Fall -> (I.Br, C.No) | k -> (I.Jmp, C.L (target st k)))

(* The setup's last word ends its step. *)
and last_next st =
  match C.last_word st.c with
  | Some w when C.ends_in_word st.c && w.w.head.nx = I.Seq && (match w.w.body with I.Run { inf = false; _ } | I.Imm { inf = false; _ } -> true | _ -> false) ->
      set_nx w I.Next C.No
  | _ -> ()

(* TIMED words (a chain: CONT words after a timeout with NX = BR), the last
   with [nx]. *)
and timed st ~c ~elapsed len ~t ~nx =
  let expect = match t with Cycles k -> k | Cycles_of _ -> 0 in
  ignore
    (C.record st.c ~what:(st.tr ^ ": timed length") ~kind:C.Timed_len ~expect:0 ~checker:expect (fun () ->
         let n = List.length len in
         List.iteri
           (fun i l ->
             let body = I.Timed { c; len = l; elapsed; cont = i > 0 } in
             if i = n - 1 then ignore (emit st ~tgt:(snd nx) (word (fst nx) body)) else ignore (emit st (word I.Br body)))
           len))

and wait st sc n c t el e k =
  let env = st.env in
  let len = ref [] in
  let (), _ =
    C.record st.c ~what:(st.tr ^ ": wait setup") ~kind:C.Setup ~expect:(Cost.setup n) (fun () ->
        let l, reg, _ =
          session_emit st (fun s ->
              Expr.timer_lengths s c;
              match t with Some t -> timed_len st s t | None -> [ I.Cycles 0 ])
        in
        len := List.map (map_len reg) l)
  in
  last_next st;
  let cw = Cond.watched env c in
  let elapsed =
    Option.map
      (fun d ->
        let w = d.width in
        (* proto.mli: all 1s if the count is more than the var holds; EC
           (saturating) is as wide as the widest ~elapsed (the checker's
           elapsed_bits need), so reg := min(EC, 2^w - 1) is that *)
        if w > env.p.elapsed_bits then unsupported "wait ~elapsed:%s: %d bits, EC has %d (the checker's elapsed_bits)" (dest_name d) w env.p.elapsed_bits;
        match words_of env (match d.e with Reg (_, _, id) -> id | _ -> unsupported "~elapsed") with r :: _ -> (r, w) | [] -> assert false)
      el
  in
  let t' = match t with Some t -> t | None -> Cycles 0 in
  match t, e with
  | None, _ -> timed st ~c:cw ~elapsed !len ~t:t' ~nx:(match k with Fall -> (I.Seq, C.No) | k -> (I.Jmp, C.L (target st k)))
  | Some _, [] ->
      let next = C.label st.c in
      timed st ~c:cw ~elapsed (chain st !len) ~t:t' ~nx:(match k with Fall -> (I.Jmp, C.L next) | k -> (I.Jmp, C.L (target st k)));
      place st next
  | Some _, [ Fail x ] when k = Fall && List.length (chain st !len) = 1 ->
      (* the condition to PC+1, the timeout to the error's end word *)
      timed st ~c:cw ~elapsed !len ~t:t' ~nx:(I.Seq, C.L (fail_label st x))
  | Some _, e ->
      (* the condition to the continuation, the timeout to the steps at PC+1 *)
      let join = C.label st.c in
      let tk = match k with Fall -> join | k -> target st k in
      let len = chain st !len in
      if List.length len > 1 then unsupported "wait ~timeout over one TIMED word, with ~else_";
      timed st ~c:cw ~elapsed len ~t:t' ~nx:(I.Br, C.L tk);
      steps st sc e k;
      if k = Fall then place st join

(* ---------------- Transfers ---------------- *)

and transfer st sc n k =
  let env = st.env in
  let sending, l, hunt, f = match n with Send (l, f) -> (true, l, None, f) | Receive (l, h, f) -> (false, l, h, f) | _ -> assert false in
  let ls = line_slot env l in
  if ls >= env.p.lines then unsupported "%d line slots; the engine has %d" (ls + 1) env.p.lines;
  let what = if sending then "send" else "receive" in
  let total = Cost.setup n in
  let ld = lead ~sending f in
  let counted = (not sending) && List.exists (exists_item counted_stream) f in
  let header = if counted then 1 else 0 in
  let common = total - ld - header in
  let after = match k with Fall -> C.label st.c | k -> target st k in
  (* run-time lengths into their own registers, the ~until stables, a ~within *)
  let checker_times =
    match l.timing with
    | Period { bit; sample; resync } -> bit :: (Option.to_list sample @ Option.to_list resync)
    | Clocked { t_low; t_high; t_hold; _ } -> [ t_low; t_high; t_hold ]
    | Clocked_by { t_hold; _ } -> [ t_hold ]
    | Pulses { zero; one; read } -> Option.to_list read @ List.map snd (zero @ one)
    | Symbols _ -> unsupported "IR version 2: symbols (engine target)"
  in
  ignore
    (C.record st.c ~what:(st.tr ^ ": " ^ what ^ " setup") ~kind:C.Setup ~expect:common (fun () ->
         ignore
           (session_emit st (fun s ->
                List.iter (fun x -> if not (is_bare x) then Expr.into_own s x) (List.concat_map time_exprs checker_times);
                List.iter (fun c -> Expr.timer_lengths s c) (List.concat_map untils f);
                match hunt with
                | Some { within = Some w; _ } -> (
                    match const_value w with Some k when k <= Chip.within_constant -> () | _ -> if not (is_bare w) then Expr.into_own s w)
                | _ -> ()))));
  last_next st;
  let won =
    let r = ref None in
    List.iter (iter_node (function Arbitration { won = { e = Reg (_, _, id); _ }; _ } -> r := Some (flag_of env id) | _ -> ())) f;
    !r
  in
  let new_frame () =
    { line = l; ls; recv = not sending; won; sends = sending; rx = false; regions = []; started = false; last_items = []; pre = None; after }
  in
  (* a test at the frame's start inside a region or by_receiver: lifted
     around it *)
  let rec lift items =
    match items with
    | n :: rest -> (
        let wrap over = match n with
          | By_receiver _ -> By_receiver over
          | Crc r -> Crc { r with over }
          | Stuffed r -> Stuffed { r with over }
          | Chars r -> Chars { r with over }
          | Monitored r -> Monitored { r with over }
          | Arbitration r -> Arbitration { r with over }
          | n -> n
        in
        match n with
        | By_receiver over | Crc { over; _ } | Stuffed { over; _ } | Chars { over; _ } | Monitored { over; _ } | Arbitration { over; _ } -> (
            match lift over with
            | Branch (c, a, b) :: more -> Branch (c, [ wrap (a @ more) ], [ wrap (b @ more) ]) :: rest
            | _ -> items)
        | _ -> items)
    | [] -> []
  in
  let rec path items tests k' =
    let items = if hunt = None then lift items else items in
    match items with
    | Branch (c, a, b) :: rest when hunt = None ->
        let ex = 1 + Cost.ops c in
        let else_l = C.label st.c in
        br_word st ~kind:C.Setup ~what:(what ^ " frame-start test") ~expect:ex c ~neg:true else_l;
        path (a @ rest) (tests + ex) (match k' with Fall -> Jump after | k -> k);
        place st else_l;
        path (b @ rest) (tests + ex) k'
    | _ ->
        let fr = new_frame () in
        (* the first item's work, a counted stream's UNTIL header *)
        let first = if hunt = None then first_leaf ~sending items else None in
        let empties =
          match first with
          | Some (m, _) when may_be_empty m && List.length (leaves items) > 1 ->
              let own_first = Cost.own_work ~sending:(snd (Option.get first)) m in
              if ld > own_first + 1 + tests then issue st "%s: work after a first item that may have no bits, charged in the setup, done after the START" st.tr;
              1
          | _ -> 0
        in
        let expect = total - common - tests - empties in
        let (), _ =
          C.record st.c ~what:(st.tr ^ ": " ^ what ^ " lead") ~kind:C.Setup ~expect ~checker:(expect + empties) (fun () ->
              (match first with
              | Some (m, sends) -> (
                  match m with
                  | Field _ | Skip _ | Stream _ ->
                      fr.sends <- sends;
                      let bodies, p, reg, flag = session st (fun s -> payloads st s fr m) in
                      fr.sends <- sending;
                      ignore (emit_bodies st bodies);
                      fr.pre <- Some (m, List.map (fun (p, lf) -> (map_payload reg flag p, lf)) p)
                  | _ -> ())
              | None -> ());
              if counted then (
                match find_counted None items with
                | Some ((sch, suntil, scount, selse), ok) ->
                    let count = match scount with { e = Reg (_, _, id); width; _ } -> (List.hd (words_of env id), width) | _ -> unsupported "stream ~count" in
                    let until = match suntil with Some c -> Cond.watched env c | None -> { I.inv = false; src = I.False } in
                    let ok = Option.map (fun o -> match o.e with Reg (_, _, id) -> flag_of env id | _ -> unsupported "crc ~ok") ok in
                    let p =
                      I.Until
                        { ch = chan_ix st sch; has_else = selse <> None; header = true; until; count_to = fst count; count_w = snd count; ok }
                    in
                    ignore (emit st ~tgt:(C.L after) { I.head = head I.Next; body = I.Item { rc = 0; rx = false; hs = false; st = None; payload = p } })
                | None -> ()))
        in
        last_next st;
        (match hunt with
        | Some h ->
            let pattern = match h.pattern.e with Const b -> int_of_string ("0b" ^ b) | _ -> unsupported "hunt" in
            let bound =
              match h.within with
              | None -> I.Unbounded
              | Some w -> (
                  match const_value w with
                  | Some k when k <= Chip.within_constant -> I.Bits k
                  | _ ->
                      let r =
                        match w.e with
                        | Reg (_, _, id) -> List.hd (words_of env id)
                        | _ -> ( match own_of env w with Some o -> I.R o.at | None -> unsupported "~within %s" (Irshow.expr w))
                      in
                      I.Within { r; two = w.width > 16 })
            in
            let leaf =
              if h.within = None then None else if only_fail h.else_ <> None then Some (Memo h.else_) else Some (Cont (h.else_, k'))
            in
            emit_leaf st sc fr (I.Hunt { pattern; len = h.pattern.width; bound }) leaf (if f = [] then k' else Fall)
        | None -> ());
        if items <> [] then frame_items st sc fr items k'
  in
  path f 0 k;
  if k = Fall then place st after

(* An item word; the frame's first is its START. *)
and emit_item st (fr : frame) ?(tgt = C.No) nx payload =
  let start = if fr.started then None else Some (if fr.recv then I.Receive else I.Send) in
  fr.started <- true;
  let it = { I.rc = context st fr; rx = fr.rx; hs = false; st = start; payload } in
  let cw = emit st ~tgt (word nx (I.Item it)) in
  fr.last_items <- [ cw ];
  cw

and handler st sc e =
  let key = (e, if scoped e then sc.sid else -1) in
  match only_fail e with
  | Some x -> fail_label st x
  | None ->
  match List.assoc_opt key st.memo with
  | Some l -> l
  | None ->
      let l = C.label st.c in
      st.memo <- (key, l) :: st.memo;
      let tr = st.tr in
      st.deferred <-
        st.deferred
        @ [
            (fun () ->
              st.tr <- tr;
              place st l;
              steps st sc e End);
          ];
      l

(* The leaf column: out of line (memoized), or inline at PC+1 when the
   item's NX goes to its continuation. *)
and emit_leaf st sc fr payload leaf k =
  match leaf, k with
  | None, Fall -> ignore (emit_item st fr I.Seq payload)
  | None, k -> ignore (emit_item st fr ~tgt:(C.L (target st k)) I.Jmp payload)
  | Some (Memo e), Fall -> ignore (emit_item st fr ~tgt:(C.L (handler st sc e)) I.Seq payload)
  | Some (Cont (e, ke)), Fall ->
      let l = C.label st.c in
      let tr = st.tr in
      st.deferred <-
        st.deferred
        @ [
            (fun () ->
              st.tr <- tr;
              place st l;
              steps st sc e (match ke with Fall -> Jump fr.after | k -> k));
          ];
      ignore (emit_item st fr ~tgt:(C.L l) I.Seq payload)
  | Some lf, k -> (
      ignore (emit_item st fr ~tgt:(C.L (target st k)) I.Br payload);
      let last = fr.last_items in
      (match lf with
      | Memo e -> (
          (* the key as [handler]'s: per machine only if it has a goto or an ~on *)
          let key = (e, if scoped e then sc.sid else -1) in
          match List.assoc_opt key st.memo with
          | Some _ ->
              (* already out of line: a copy at PC+1 (a jump word would cost a cycle) *)
              steps st sc e End
          | None ->
              let l = C.label st.c in
              st.memo <- (key, l) :: st.memo;
              place st l;
              steps st sc e End)
      | Cont (e, ke) -> steps st sc e ke);
      fr.last_items <- last)

and frame_items st sc fr l k =
  match l with
  | [] -> ( match k with Fall -> () | k -> bare_item_k st fr k)
  | [ n ] -> frame_item st sc fr n k
  | n :: rest ->
      frame_item st sc fr n Fall;
      frame_items st sc fr rest k

(* A continuation after items with no word to carry it: on the last item. *)
and bare_item_k st fr k =
  match C.last_word st.c, fr.last_items with
  | Some w, [ i ] when w == i && C.ends_in_word st.c && w.w.head.nx = I.Seq && not (I.leaf_event w.w.body) -> set_nx w I.Jmp (C.L (target st k))
  | _ -> bare_k st k

and frame_item st sc fr n k =
  let env = st.env in
  let with_region r f =
    fr.regions <- r :: fr.regions;
    f ();
    fr.regions <- List.tl fr.regions
  in
  match n with
  | Crc { width; poly; init; xor_out; ok; over } ->
      let r = if width = 1 then Rpar (init land 1 = 1, xor_out land 1 = 1) else Rcrc (crc_config env (width, poly, init, xor_out)) in
      (match r with Rcrc i when i >= env.p.crc_configs -> unsupported "%d CRC configurations; the engine has %d" (i + 1) env.p.crc_configs | _ -> ());
      with_region r (fun () ->
          if ends_counted over then frame_items st sc fr over k
          else (
            frame_items st sc fr over Fall;
            let ok = Option.map (fun o -> match o.e with Reg (_, _, id) -> flag_of env id | _ -> unsupported "crc ~ok") ok in
            emit_leaf st sc fr (I.Check { parity = width = 1; ok }) None k))
  | Stuffed { after; value; over; else_ } ->
      let v = Option.map (fun v -> const_value v = Some 1) value in
      let h = Option.map (handler st sc) (match else_ with Some (_ :: _ as e) -> Some e | _ -> None) in
      with_region (Rstf (after, v, h)) (fun () -> frame_items st sc fr over k)
  | Chars { parity; stop; ok; over; else_; _ } ->
      let ok = Option.map (fun o -> match o.e with Reg (_, _, id) -> flag_of env id | _ -> unsupported "chars ~ok") ok in
      let h = Option.map (handler st sc) (match else_ with Some (_ :: _ as e) -> Some e | _ -> None) in
      with_region (Rchr (parity, stop, ok, h)) (fun () -> frame_items st sc fr over k)
  | Monitored { over; else_ } ->
      let h = match else_ with [] -> None | e -> Some (handler st sc e) in
      with_region (Rmon h) (fun () -> frame_items st sc fr over k)
  | Arbitration { over; _ } -> with_region Rarb (fun () -> frame_items st sc fr over k)
  | By_receiver l ->
      fr.sends <- not fr.sends;
      fr.rx <- not fr.rx;
      frame_items st sc fr l k;
      fr.sends <- not fr.sends;
      fr.rx <- not fr.rx
  | Branch (c, a, b) ->
      if not fr.started then unsupported "a test before a frame's first item, inside a region";
      if a = [] && b = [] then frame_items st sc fr [] k
      else (
        set_hs fr;
        let expect = 1 + Cost.ops c in
        let what = "frame test " ^ short c in
        let join = C.label st.c in
        let tk = match k with Fall -> join | k -> target st k in
        let sends = fr.sends and rx = fr.rx in
        let arm l k =
          fr.sends <- sends;
          fr.rx <- rx;
          fr.last_items <- [];
          frame_items st sc fr l k;
          fr.last_items
        in
        let lasts =
          if a = [] then (
            br_word st ~inf:true ~kind:C.Frame_work ~what ~expect c ~neg:false tk;
            arm b k)
          else if b = [] then (
            br_word st ~inf:true ~kind:C.Frame_work ~what ~expect c ~neg:true tk;
            arm a k)
          else
            let else_l = C.label st.c in
            br_word st ~inf:true ~kind:C.Frame_work ~what ~expect c ~neg:true else_l;
            let la = arm a (match k with Fall -> Jump join | k -> k) in
            place st else_l;
            la @ arm b k
        in
        fr.last_items <- lasts;
        if k = Fall then place st join)
  | Field _ | Skip _ | Stream _ | Expect _ | Reserved _ ->
      let ps =
        match fr.pre with
        | Some (m, p) when m == n ->
            fr.pre <- None;
            p
        | _ when not fr.started ->
            (* the frame's first item, with no work (a constant) *)
            let bodies, p, reg, flag = session st (fun s -> payloads st s fr n) in
            if bodies <> [] then unsupported "an item's work before the frame's START";
            List.map (fun (p, lf) -> (map_payload reg flag p, lf)) p
        | _ ->
            let expect = Cost.own_work ~sending:fr.sends n in
            let p, r =
              C.record st.c ~what:(st.tr ^ ": item work") ~kind:C.Frame_work ~expect (fun () ->
                  let bodies, p, reg, flag = session st ~inf:true (fun s -> payloads st s fr n) in
                  if bodies <> [] then set_hs fr;
                  ignore (emit_bodies st bodies);
                  List.map (fun (p, lf) -> (map_payload reg flag p, lf)) p)
            in
            if r.words <> [] then set_hs fr;
            p
      in
      let nps = List.length ps in
      List.iteri (fun i (p, lf) -> emit_leaf st sc fr p lf (if i = nps - 1 then k else Fall)) ps
  | _ -> unsupported "%s in a frame" (nname n)

(* ---------------- Transactions ---------------- *)

let flush st =
  while st.deferred <> [] do
    let d = st.deferred in
    st.deferred <- [];
    List.iter (fun f -> f ()) d
  done

let transaction st (t : transaction) =
  let l = C.label st.c in
  st.entries <- st.entries @ [ l ];
  st.tr <- t.t_name;
  st.pending_mid <- 0;
  place st l;
  steps st { sid = 0; states = []; set = 0 } t.body End;
  flush st

let process st (p : process) =
  if List.length p.transactions > st.env.p.transactions then unsupported "%d transactions; the entry table has %d" (List.length p.transactions) st.env.p.transactions;
  List.iter (transaction st) p.transactions;
  (* the end word, if anything goes there (a machine's exit at the end
     asks for it even when no state leaves) *)
  let referenced l =
    let l = C.resolve st.c l in
    let at m = C.resolve st.c m = l in
    let words = ref false in
    for i = 0 to st.c.n - 1 do
      match st.c.items.(i) with C.W { tgt = C.L m; _ } when at m -> words := true | _ -> ()
    done;
    !words || List.exists (fun (_, m) -> at m) st.ons
    || List.exists (fun (x : ctx) -> List.exists at (Option.to_list x.h_reg @ Option.to_list x.h_mon)) st.ctxs
  in
  st.tr <- "end";
  (match st.done_l with
  | Some l when referenced l ->
      place st l;
      ignore (emit st (C.nop I.Done 0 0))
  | _ -> ());
  List.iter
    (fun (e, l) ->
      place st l;
      ignore (emit st ~tgt:(C.Err e) (C.nop I.Fail 0 0)))
    st.fails
