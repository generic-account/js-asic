(* The code being built: words with symbolic targets, labels, and the
   records that tie groups of words to the cycles the checker charges for
   them; then the layout that gives words addresses. *)
module I = Js_asic.Isa

type label = int
type tgt = No | L of label | Err of int (* FAIL's error index *)

(* A word as built; [rid]: the record whose cycles it counts in (-1: none). *)
type cw = { mutable w : I.word; mutable tgt : tgt; mutable rid : int; mutable addr : int; mutable called : bool }

type item = Lbl of label | W of cw

(* What a record's words are, for the cycle check. *)
type kind =
  | Run_step (* an IR step of a run: x := e, push, pop, branch, drive, goto, fail, a machine's ~on lengths *)
  | Setup (* a timed step's setup at the end of the run before it (proto.mli: Time) *)
  | Frame_work (* a test or an item's own work inside a frame (INF words) *)
  | Timed_len (* a hold's or a wait ~timeout's length: TIMED words' TO *)

type record = {
  rid : int;
  what : string;
  kind : kind;
  expect : int; (* the cycles its words must take *)
  checker : int; (* the checker's cycles (expect, plus item words the checker counts as setup work) *)
  mutable raw : int; (* the cycles the lowering needed, before padding *)
  mutable words : cw list; (* in order *)
}

type t = {
  mutable items : item array;
  mutable n : int;
  mutable next_label : int;
  aliases : (label, label) Hashtbl.t;
  mutable records : record list; (* newest first *)
  mutable open_rid : int; (* the open record *)
}

let create () = { items = Array.make 256 (Lbl (-1)); n = 0; next_label = 0; aliases = Hashtbl.create 64; records = []; open_rid = -1 }

let push c it =
  if c.n = Array.length c.items then (
    let a = Array.make (2 * c.n) (Lbl (-1)) in
    Array.blit c.items 0 a 0 c.n;
    c.items <- a);
  c.items.(c.n) <- it;
  c.n <- c.n + 1

let label c =
  c.next_label <- c.next_label + 1;
  c.next_label

let place c l = push c (Lbl l)

let emit ?(tgt = No) c w =
  let cw = { w; tgt; rid = c.open_rid; addr = -1; called = false } in
  push c (W cw);
  cw

let rec resolve c l = match Hashtbl.find_opt c.aliases l with Some m -> resolve c m | None -> l

let alias c l ~to_ =
  let l = resolve c l and m = resolve c to_ in
  if l <> m then Hashtbl.replace c.aliases l m

(* The words emitted since item [from]. *)
let words_since c from =
  let l = ref [] in
  for i = c.n - 1 downto from do
    match c.items.(i) with W w -> l := w :: !l | Lbl _ -> ()
  done;
  !l

let last_word c =
  let rec go i = if i < 0 then None else match c.items.(i) with W w -> Some w | Lbl _ -> go (i - 1) in
  go (c.n - 1)

(* Whether the last item is a word (no label after it). *)
let ends_in_word c = c.n > 0 && match c.items.(c.n - 1) with W _ -> true | Lbl _ -> false

(* Cycles of RUN / IMM words (section 3): 1 + DL, a pure end word none. *)
let pure_end (w : I.word) =
  match w.body with
  | I.Run { op = I.Nop; dl = 0; inf = false; _ } -> ( match w.head.nx with I.Done | I.Fail -> true | _ -> false)
  | _ -> false

let run_cycles (w : I.word) =
  match w.body with
  | I.Run { dl; _ } | I.Imm { dl; _ } -> if pure_end w then 0 else 1 + dl
  | I.Item { payload = I.Until { header = true; _ }; _ } -> 1
  | _ -> 0

let set_dl (w : I.word) dl =
  match w.body with
  | I.Run r -> { w with body = I.Run { r with dl } }
  | I.Imm r -> { w with body = I.Imm { r with dl } }
  | _ -> w

let get_dl (w : I.word) = match w.body with I.Run { dl; _ } | I.Imm { dl; _ } -> dl | _ -> 0
let max_dl = 7

let nop ?(c = { I.inv = false; src = I.False }) ?(inf = false) ?(dl = 0) nx t mid =
  { I.head = { I.nx; t; mid }; body = I.Run { c; dl; inf; op = I.Nop } }

(* Run [f] as one record of [expect] cycles: its words, padded with DL (the
   last words first) or NOP words up to [expect]. [pad_at]: where padding
   NOPs go if the words cannot take DL (default: after them). *)
let record ?checker c ~what ~kind ~expect f =
  let outer = c.open_rid in
  let rid = List.length c.records in
  let checker = Option.value checker ~default:expect in
  let r = { rid; what; kind; expect; checker; raw = 0; words = [] } in
  c.records <- r :: c.records;
  c.open_rid <- rid;
  let from = c.n in
  let x = f () in
  let ws = words_since c from in
  let ws = List.filter (fun (w : cw) -> w.rid = rid) ws in
  let raw = List.fold_left (fun s (w : cw) -> s + run_cycles w.w) 0 ws in
  r.raw <- raw;
  (* pad: DL on the RUN / IMM words that can take it, from the last; but
     not on a last PUSH / POP: the host sees it, and the DSL has it in the
     step's last cycle (so the DL goes before it, or NOP words) *)
  let need = ref (expect - raw) in
  let order =
    match List.rev ws with
    | (l : cw) :: rest -> (
        match l.w.body with
        | I.Run { op = I.Push _ | I.Pop _; _ } | I.Imm { op = I.Ipush _; _ } -> rest
        | _ -> l :: rest)
    | [] -> []
  in
  List.iter
    (fun w ->
      match w.w.body with
      | (I.Run _ | I.Imm _) when !need > 0 && not (pure_end w.w) ->
          let d = get_dl w.w in
          let add = min !need (max_dl - d) in
          w.w <- set_dl w.w (d + add);
          need := !need - add
      | _ -> ())
    order;
  (* then NOP words, before the last RUN / IMM word (it ends the step), or
     at the end if there is none *)
  let pads = ref [] in
  (* frame work pads are frame work (INF), also with no word of its own *)
  let inf = kind = Frame_work || List.exists (fun (w : cw) -> match w.w.body with I.Run { inf = true; _ } | I.Imm { inf = true; _ } -> true | _ -> false) ws in
  while !need > 0 do
    let d = min max_dl (!need - 1) in
    pads := { w = nop ~inf ~dl:d I.Seq 0 0; tgt = No; rid; addr = -1; called = false } :: !pads;
    need := !need - (d + 1)
  done;
  (if !pads <> [] then
     let last_ix =
       let rec go i =
         if i < from then None
         else match c.items.(i) with W w when w.rid = rid && run_cycles w.w > 0 -> Some i | _ -> go (i - 1)
       in
       go (c.n - 1)
     in
     match last_ix with
     | Some i ->
         let tail = Array.sub c.items i (c.n - i) in
         c.n <- i;
         (* an armed set on the displaced word goes to the first pad *)
         (match tail.(0), !pads with
         | W w, p :: _ when w.w.head.mid <> 0 && not inf ->
             p.w <- { p.w with head = { p.w.head with mid = w.w.head.mid } };
             w.w <- { w.w with head = { w.w.head with mid = 0 } }
         | _ -> ());
         List.iter (fun p -> push c (W p)) !pads;
         Array.iter (push c) tail
     | None ->
         (* no word: the pads are the step; the last ends it (frame work
            goes on to the items after it) *)
         let l = List.rev !pads in
         let l = match l with p :: rest when not inf -> { p with w = { p.w with head = { p.w.head with nx = I.Next } } } :: rest | l -> l in
         List.iter (fun p -> push c (W p)) (List.rev l));
  r.words <- List.filter (fun (w : cw) -> w.rid = rid) (words_since c from);
  c.open_rid <- outer;
  (x, r)

(* A TIMED chain's length (TS = 0 words: the sum of their TO). *)
let timed_cycles (w : I.word) = match w.body with I.Timed { len = I.Cycles n; _ } -> n | _ -> 0

(* ---------------- Layout ---------------- *)

let layout c =
  let addr = Hashtbl.create 64 in
  let k = ref 0 in
  for i = 0 to c.n - 1 do
    match c.items.(i) with
    | Lbl l -> Hashtbl.replace addr l !k
    | W w ->
        w.addr <- !k;
        incr k
  done;
  let words = ref [] in
  for i = c.n - 1 downto 0 do
    match c.items.(i) with W w -> words := w :: !words | Lbl _ -> ()
  done;
  let at l = match Hashtbl.find_opt addr (resolve c l) with Some a -> a | None -> failwith (Printf.sprintf "label %d not placed" l) in
  List.iter
    (fun w ->
      let t = match w.tgt with No -> w.w.head.t | L l -> at l | Err e -> e in
      w.w <- { w.w with head = { w.w.head with t } })
    !words;
  (!words, at)
