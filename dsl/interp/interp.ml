(* The reference interpreter. Each engine's transaction runs as a fiber
   (OCaml effects): straight-line code over the IR that performs [Tick] at
   the end of every cycle, and is resumed by [step] in the next. Cycle
   conventions (proto.mli: Time; hw/src/isa.ml section 1 names them):

   - in cycle n the engine sees pin levels of cycle n - 2, and what it
     issues in n (a drive's commit, the bit unit's tx and clock) is on the
     pin in n + 1;
   - a timed step has a first cycle S and a last E; the run after it starts
     at E + 1; a run step of cost k takes k cycles and acts in its last;
   - a watched condition acts in t if it is true in t at the start of its
     watch, else if it was true in t - 1;
   - in each cycle: the host's stop, then an [~on], then the step's own end,
     then a timeout. A cut acts in cycle t (in a timed step at once, in a
     run in the last cycle of its current step), t is the step's last, and
     what comes next starts at t + 1. *)

open Protodsl
open Ir
module B = Hardcaml.Bits
module C = Proto.Cost

exception Unsupported of string
exception Timing_violation of string

let unsupported fmt = Printf.ksprintf (fun s -> raise (Unsupported s)) fmt
let violation fmt = Printf.ksprintf (fun s -> raise (Timing_violation s)) fmt

type out = { value : bool; enable : bool }
type status = Idle | Busy | Done | Failed of int | Stopped

let pins = 24

(* Cycles of pin history kept (a power of 2): every look back (an edge
   search, a resync scan) is shorter. *)
let ring = 1 lsl 21
let index = function Ir.Ui i -> i | Ir.Uo i -> 8 + i | Ir.Uio i -> 16 + i
let chunks w = (w + 15) / 16

let resolve ?(pull = true) l =
  if List.exists (fun o -> o.enable && not o.value) l then false
  else if List.exists (fun o -> o.enable) l then true
  else pull

(* ---------------- State ---------------- *)

type _ Effect.t += Tick : unit Effect.t

type cut = Stop | On of int * int (* a machine's run, and its state *)

exception Cut of cut
exception Fail_ of int
exception Event of Ir.node list * int (* an item's ~else_, and the work before its first step *)
exception Until_end

(* [kept]: the words at the head that kept streams read (stream ~keep),
   removed by a commit; [keep_now]: the frame's takes are a kept stream's. *)
type fifo = {
  ch : Ir.channel;
  q : B.t Queue.t;
  mutable taken : int;
  mutable ovf : bool;
  mutable unf : bool;
  mutable kept : int;
  mutable keep_now : bool;
}

(* An armed [~on] entry: [bf], its value in the cycle before (isa.ml BF);
   [last], the condition in the cycle before. *)
type entry = { cond : Ir.expr; target : int; uid : int; mutable bf : bool; mutable last : bool }

(* A [stable] timer: its input, length (SL) and count. *)
type stable = { sx : Ir.expr; input : Ir.expr; len : Ir.time; mutable sl : int; mutable cnt : int; flags : int list }

(* A line's bit grid. [next]: the next bit's change as this side sees the
   wire (period: a sender issues it 3 cycles before), its first edge
   (clocked), its symbol start (pulses: as issued by a sender, as seen by a
   reader); [scan], the cycles of history looked at; [hi] (clocked, open
   drain) when the last high phase started. *)
type grid = {
  gline : Ir.line;
  mutable fresh : bool;
  mutable next : int;
  mutable scan : int;
  mutable nrzi : bool;
  mutable last_read : bool;
  mutable c_seen : int;
  mutable r_seen : int;
  mutable resynced : bool;
  mutable dominant : bool;
  mutable hi : int;
  mutable tx_driven : bool;
  mutable mid : int; (* Manchester, a reader: the last bit middle taken (as seen) *)
  mutable on_edge : Ir.expr option; (* a fresh receive's ~on_edge, until its first bit *)
  mutable cst : int; (* Coding.cells: the coding's state *)
}

type engine = {
  chip : chip;
  inst : Ir.instance;
  regs : (int, B.t) Hashtbl.t;
  names : (string, Ir.expr) Hashtbl.t; (* params, results, vars *)
  fifos : (int, fifo) Hashtbl.t;
  fifo_names : (string, fifo) Hashtbl.t;
  tables : (int, B.t array) Hashtbl.t; (* tables and arrays by id *)
  table_names : (string, Ir.table) Hashtbl.t;
  phys : (int, int) Hashtbl.t; (* pin id -> physical pin *)
  local : Ir.pin list;
  out : (int, Ir.level) Hashtbl.t; (* pin id -> the level issued *)
  rest : (int, Ir.level) Hashtbl.t;
  stables : stable list; (* inner first *)
  mutable status : status;
  mutable start_req : Ir.transaction option;
  mutable stop_req : bool;
  mutable k : (unit, unit) Effect.Deep.continuation option;
  mutable pd : (Ir.pin * Ir.level) list; (* the run's pending drives *)
  mutable armed : entry list; (* outer first, then as listed *)
  mutable pending : entry list;
  mutable ec_base : int; (* the cycle in which the ~elapsed counter is 1 *)
  mutable written_now : int list;
  mutable written_prev : int list;
  mutable line_out : (Ir.pin * Ir.level) list; (* pins the bit unit drives, with their idle levels *)
  mutable release : ((int -> bool) * (Ir.pin * Ir.level) list) option;
  mutable rel_s2 : bool;
      (* the other side's clock: the release also comes as the next fresh
         timed step or the end reaches S2 (isa.ml 5: Release) *)
  mutable sched : (int * Ir.pin * Ir.level) list; (* symbol levels still to issue *)
  mutable grid : grid option;
  mutable takes : fifo list;
  mutable until : (Ir.expr * bool ref) option;
  marks : (int, int) Hashtbl.t; (* anchor id -> the cycle it marks *)
  mutable to_mark : Ir.anchor option; (* a transfer's ~mark, set at its first bit's change *)
  mutable first_by : (int * Ir.node list) option; (* a window's end for the other side's first bit, and its ~else_ *)
  gaps : (int * int * int ref) list; (* pins with a ~min_gap: id, gap, last edge seen *)
}

and chip = {
  prog : Ir.program;
  mutable engines : engine array;
  mutable now : int;
  hist : Bytes.t; (* the last [ring] cycles of wire levels, 3 bytes (24 pins) a cycle *)
  mutable hist_len : int; (* cycles recorded *)
  mutable cur : out array;
  conflicts : bool array;
  mutable drv : (engine * Ir.pin) list array; (* per physical pin, the engines' pins that can drive it *)
  jitter : (Random.State.t * int) option; (* each run step: 0..extra cycles more *)
  shared : (int, B.t) Hashtbl.t; (* shared vars as the readers see them *)
  mutable shared_next : (int * B.t) list; (* stored this cycle, seen from the next *)
}

type t = chip

let cycle t = t.now
let outputs t = Array.copy t.cur

(* ---------------- Pins as seen ---------------- *)

(* Before the oldest cycle kept, a pin reads as it did then. *)
let wire t i c =
  let n = t.hist_len in
  if n = 0 then true
  else
    let c = max (max 0 (n - ring)) (min c (n - 1)) in
    let byte = Char.code (Bytes.unsafe_get t.hist ((3 * (c land (ring - 1))) + (i lsr 3))) in
    (byte lsr (i land 7)) land 1 = 1

let record t (levels : bool array) =
  let base = 3 * (t.hist_len land (ring - 1)) in
  for k = 0 to 2 do
    let b = ref 0 in
    for j = 0 to 7 do
      if levels.((8 * k) + j) then b := !b lor (1 lsl j)
    done;
    Bytes.unsafe_set t.hist (base + k) (Char.unsafe_chr !b)
  done;
  t.hist_len <- t.hist_len + 1

let phys_of e (p : Ir.pin) =
  match p.kind with
  | Lanes _ -> unsupported "lanes (%s)" p.pin_name
  | _ -> ( try Hashtbl.find e.phys p.pin_id with Not_found -> invalid_arg ("pin not placed: " ^ p.pin_name))

let now e = e.chip.now
let seen_at e p c = wire e.chip (phys_of e p) (c - Chip.latency_in)
let seen e p = seen_at e p (now e)

(* ---------------- Values ---------------- *)

let bool_of b = B.to_int b <> 0
let get_reg e id w = match Hashtbl.find_opt e.regs id with Some v -> v | None -> B.zero w

let set_reg e id (v : B.t) =
  Hashtbl.replace e.regs id v;
  e.written_now <- id :: e.written_now

(* A shared var: its writer sees its own stores at once (in its regs),
   every other engine the cycle after. *)
let shared_get e id w =
  match Hashtbl.find_opt e.regs id with
  | Some v -> v
  | None -> ( match Hashtbl.find_opt e.chip.shared id with Some v -> v | None -> B.zero w)

let shared_set e id v =
  set_reg e id v;
  e.chip.shared_next <- (id, v) :: e.chip.shared_next

let table e (t : Ir.table) =
  match Hashtbl.find_opt e.tables t.tbl_id with
  | Some a -> a
  | None ->
      let a =
        match t.tkind with
        | `Const l -> Array.of_list (List.map B.of_bit_string l)
        | `Var | `Param -> Array.make t.len (B.zero t.elt)
      in
      Hashtbl.replace e.tables t.tbl_id a;
      Hashtbl.replace e.table_names t.tbl_name t;
      a

(* An index as an element number, past the end (or too wide) as -1. *)
let slot (t : Ir.table) (i : B.t) = if B.width i > 30 then -1 else let k = B.to_int i in if k < t.len then k else -1

let fifo e (ch : Ir.channel) =
  match Hashtbl.find_opt e.fifos ch.chan_id with
  | Some f -> f
  | None ->
      let f = { ch; q = Queue.create (); taken = 0; ovf = false; unf = false; kept = 0; keep_now = false } in
      Hashtbl.replace e.fifos ch.chan_id f;
      Hashtbl.replace e.fifo_names ch.chan_name f;
      f

let to_int e_val = B.to_int e_val

let rec eval e (x : Ir.expr) : B.t =
  match x.e with
  | Reg (Shared, _, id) -> shared_get e id x.width
  | Reg (_, _, id) -> get_reg e id x.width
  | Const s -> B.of_bit_string s
  | Op ("&:", [ a; b ]) -> B.( &: ) (eval e a) (eval e b)
  | Op ("|:", [ a; b ]) -> B.( |: ) (eval e a) (eval e b)
  | Op ("^:", [ a; b ]) -> B.( ^: ) (eval e a) (eval e b)
  | Op ("~:", [ a ]) -> B.( ~: ) (eval e a)
  | Op ("+:", [ a; b ]) -> B.( +: ) (eval e a) (eval e b)
  | Op ("-:", [ a; b ]) -> B.( -: ) (eval e a) (eval e b)
  | Op ("==:", [ a; b ]) -> B.( ==: ) (eval e a) (eval e b)
  | Op ("<:", [ a; b ]) -> B.( <: ) (eval e a) (eval e b)
  | Op (op, _) -> unsupported "operator %s" op
  | Mux (s, l) ->
      let n = List.length l in
      let s = eval e s in
      let i = if B.width s > 30 then n - 1 else min (to_int s) (n - 1) in
      eval e (List.nth l i)
  | Select (a, hi, lo) -> B.select (eval e a) hi lo
  | Concat l -> B.concat_msb (List.map (eval e) l)
  | Shift (by, l) ->
      let k = eval e by in
      let k = if B.width k > 30 then max_int else to_int k in
      if k < List.length l then eval e (List.nth l k) else B.zero x.width
  | Is (p, lv) -> B.of_bool (seen e p = (lv = High))
  | Rises p -> B.of_bool (seen e p && not (seen_at e p (now e - 1)))
  | Falls p -> B.of_bool ((not (seen e p)) && seen_at e p (now e - 1))
  | Stable _ -> (
      match List.find_opt (fun s -> s.sx = x) e.stables with
      | Some s -> B.of_bool (s.cnt >= max s.sl 1)
      | None -> B.gnd)
  | Has_data (ch, w) ->
      let f = fifo e ch in
      B.of_bool (Queue.length f.q >= to_int (eval e w))
  | Has_room (ch, w) ->
      let f = fifo e ch in
      B.of_bool (f.ch.chan_depth - Queue.length f.q >= to_int (eval e w))
  | Index (t, i) -> ( match slot t (eval e i) with -1 -> B.zero t.elt | k -> (table e t).(k))

(* A 1-bit condition, without building Bits for the common cases (watched
   conditions are worked out every cycle); the same value as [eval]. *)
let rec cond e (c : Ir.expr) =
  match c.e with
  | Is (p, lv) -> seen e p = (lv = High)
  | Rises p -> seen e p && not (seen_at e p (now e - 1))
  | Falls p -> (not (seen e p)) && seen_at e p (now e - 1)
  | Op ("&:", [ a; b ]) when c.width = 1 -> cond e a && cond e b
  | Op ("|:", [ a; b ]) when c.width = 1 -> cond e a || cond e b
  | Op ("^:", [ a; b ]) when c.width = 1 -> cond e a <> cond e b
  | Op ("~:", [ a ]) when c.width = 1 -> not (cond e a)
  | Reg (Shared, _, id) -> bool_of (shared_get e id 1)
  | Reg (_, _, id) when c.width = 1 -> ( match Hashtbl.find_opt e.regs id with Some v -> bool_of v | None -> false)
  | Stable _ -> (
      match List.find_opt (fun s -> s.sx == c) e.stables with
      | Some s -> s.cnt >= max s.sl 1
      | None -> bool_of (eval e c))
  | Has_data (ch, { e = Const s; _ }) -> Queue.length (fifo e ch).q >= B.to_int (B.of_bit_string s)
  | _ -> bool_of (eval e c)

(* Store into a var, a result or a concatenation of them (MSB first). *)
let rec write_dst e (d : Ir.expr) v =
  match d.e with
  | Reg (Shared, _, id) -> shared_set e id v
  | Reg (_, _, id) -> set_reg e id v
  | Concat l ->
      ignore
        (List.fold_left
           (fun hi (x : Ir.expr) ->
             let lo = hi - x.width in
             write_dst e x (B.select v (hi - 1) lo);
             lo)
           d.width l)
  | _ -> invalid_arg "store: not a var"

let bools v = Array.init (B.width v) (fun i -> B.to_bool (B.bit v i))
let of_bools a lo hi = B.concat_msb (List.init (hi - lo + 1) (fun i -> B.of_bool a.(hi - i)))

(* A length in cycles: less than its [min], or than the length's own
   minimum [floor], counts as that. *)
let rec cycles e ?(floor = 0) (t : Ir.time) =
  match t with
  | Cycles k -> max floor k
  | Cycles_of (x, m) ->
      let v = eval e x in
      let v = if B.width v > 40 then max_int / 4 else to_int v in
      max (match m with Some m -> cycles e m | None -> 0) (max floor v)

(* ---------------- Outputs ---------------- *)

let issue e (p : Ir.pin) (l : Ir.level) =
  let l = if p.kind = Open_drain && l = High then Released else l in
  Hashtbl.replace e.out p.pin_id l

let out_level e (p : Ir.pin) = Option.value (Hashtbl.find_opt e.out p.pin_id) ~default:Released

(* A drive of a pin takes it from the bit unit. *)
let commit e =
  List.iter
    (fun ((p : Ir.pin), l) ->
      issue e p l;
      e.line_out <- List.filter (fun ((q : Ir.pin), _) -> q.pin_id <> p.pin_id) e.line_out)
    (List.rev e.pd);
  e.pd <- []

let release_now e =
  List.iter (fun (p, l) -> issue e p l) e.line_out;
  e.line_out <- [];
  e.release <- None;
  e.rel_s2 <- false

(* S2 reached: a clocked_by transfer's tx releases now, if not yet. *)
let s2_reached e = if e.release <> None && e.rel_s2 then release_now e

let take_line e (p : Ir.pin) idle =
  if not (List.exists (fun ((q : Ir.pin), _) -> q.pin_id = p.pin_id) e.line_out) then e.line_out <- (p, idle) :: e.line_out

let find_drivers t i =
  List.concat_map
    (fun e ->
      List.filter_map
        (fun ((p : Ir.pin), x) -> if index x = i && p.kind <> Input then Some (e, p) else None)
        e.inst.pins)
    (Array.to_list t.engines)

let drivers t i = t.drv.(i)

(* How the engines' drives of physical pin [i] combine (proto.mli: Sharing). *)
let engine_drive t i =
  match drivers t i with
  | [] -> None
  | ds ->
      let lv = List.map (fun (e, (p : Ir.pin)) -> (p.kind, out_level e p)) ds in
      if List.exists (fun (k, _) -> k = Ir.Open_drain) lv then
        Some
          (if List.exists (fun (_, l) -> l = Ir.Low) lv then { value = false; enable = true }
           else { value = false; enable = false })
      else (
        match List.filter (fun (_, l) -> l <> Ir.Released) lv with
        | [] -> Some { value = false; enable = false }
        | (_, l) :: rest ->
            if rest <> [] then t.conflicts.(i) <- true;
            Some { value = l = Ir.High; enable = true })

(* The outputs of cycle [t.now + 1], after the engines ran cycle [t.now]. *)
let compute_outputs t =
  Array.init pins (fun i ->
      let own = engine_drive t i in
      let o =
        match own with
        | Some o when o.enable -> o
        | _ -> (
            match List.find_opt (fun (c : Ir.copy) -> index c.pin = i) t.prog.copies with
            | None -> Option.value own ~default:{ value = false; enable = false }
            | Some c -> (
                let f = index c.from in
                match drivers t f with
                | _ :: _ -> (
                    match engine_drive t f with
                    | Some d when d.enable -> { value = d.value <> c.inverted; enable = true }
                    | _ -> { value = false; enable = false })
                | [] -> { value = wire t f (t.now + 1 - 3) <> c.inverted; enable = true }))
      in
      if i >= 8 && i < 16 then { o with enable = true } else o)

(* ---------------- Cycles ---------------- *)

let tick (_ : engine) = Effect.perform Tick

(* Where a cut may act: the host's stop, then the first pending ~on. *)
let cut_point e =
  if e.stop_req then raise (Cut Stop);
  match List.find_opt (fun a -> List.memq a e.pending) e.armed with
  | Some a -> raise (Cut (On (a.uid, a.target)))
  | None -> ()

(* A run step of [k] cycles, acting in its last; with jitter, a random
   0..extra cycles more. *)
let run e k f =
  let k = match e.chip.jitter with Some (st, x) when k > 0 && x > 0 -> k + Random.State.int st (x + 1) | _ -> k in
  if k <= 0 then f ()
  else (
    for _ = 2 to k do
      tick e
    done;
    f ();
    cut_point e;
    tick e)

let rewind e =
  List.iter (fun f -> f.taken <- 0; f.keep_now <- false) e.takes;
  e.takes <- []

(* After a cut in cycle t: t + 1, where tx and our clock are released, the
   run's drives land and the target starts. *)
let after_cut e =
  tick e;
  e.pending <- [];
  rewind e;
  e.sched <- [];
  e.until <- None;
  e.to_mark <- None;
  e.first_by <- None;
  release_now e;
  commit e;
  e.grid <- None

(* A timed step's start: S2 (the release of the transfer before), then S,
   where the run's drives commit. *)
let timed_begin e =
  cut_point e;
  s2_reached e;
  while e.release <> None do
    tick e;
    cut_point e
  done;
  commit e

let timed_end e =
  e.ec_base <- now e + 1;
  tick e

let rec stables_in (x : Ir.expr) =
  match x.e with
  | Stable (c, _) -> stables_in c @ [ x ]
  | Op (_, l) | Concat l -> List.concat_map stables_in l
  | Mux (s, l) | Shift (s, l) -> List.concat_map stables_in (s :: l)
  | Select (a, _, _) -> stables_in a
  | _ -> []

(* A run-time stable length that is a var (or its [~:]) is followed: its
   copy sees every write from the cycle after (proto.mli: stable; isa.ml 1:
   CP). *)
let followed (t : Ir.time) =
  match t with
  | Cycles_of ({ e = Reg _; _ }, _) | Cycles_of ({ e = Op ("~:", [ { e = Reg _; _ } ]); _ }, _) -> true
  | _ -> false

(* Any other run-time stable length (an expression) is worked out as the
   step that watches it starts. *)
let load_stables e c =
  List.iter
    (fun x -> List.iter (fun s -> if s.sx = x && not (followed s.len) then s.sl <- cycles e s.len) e.stables)
    (stables_in c)

(* ---------------- Watched conditions, per cycle ---------------- *)

let pre_cycle e =
  let n = now e in
  (* the other side's ~min_gap, on a pin this engine does not drive *)
  List.iter
    (fun (id, g, last) ->
      match List.find_opt (fun ((p : Ir.pin), _) -> p.pin_id = id) e.inst.pins with
      | Some (p, _) when out_level e p <> Low ->
          if seen e p <> seen_at e p (n - 1) then (
            if !last <> min_int && n - !last < g then violation "%s: edges %d cycles apart; its ~min_gap is %d" p.pin_name (n - !last) g;
            last := n)
      | _ -> ())
    e.gaps;
  List.iter
    (fun s ->
      if followed s.len then s.sl <- cycles e s.len;
      let v = cond e s.input in
      s.cnt <-
        (if not v then 0
         else if List.exists (fun id -> List.mem id e.written_prev) s.flags then 1
         else min (s.cnt + 1) (max_int / 2)))
    e.stables;
  if e.status = Busy then (
    List.iter
      (fun a ->
        let v = a.last in
        if v && not a.bf then e.pending <- a :: e.pending;
        a.bf <- v;
        a.last <- cond e a.cond)
      e.armed;
    let due, later = List.partition (fun (c, _, _) -> c <= n) e.sched in
    e.sched <- later;
    List.iter (fun (_, p, l) -> issue e p l) (List.rev due);
    match e.release with Some (f, _) when f n -> release_now e | _ -> ())

(* An entry armed in this cycle acts at once if its condition holds. *)
let arm e entries =
  List.iter
    (fun a ->
      let v = cond e a.cond in
      if v then e.pending <- a :: e.pending;
      a.bf <- v;
      a.last <- v)
    entries;
  e.armed <- e.armed @ entries

let disarm e entries =
  e.armed <- List.filter (fun a -> not (List.memq a entries)) e.armed;
  e.pending <- List.filter (fun a -> not (List.memq a entries)) e.pending

(* ---------------- FIFOs ---------------- *)

let push_word e ch v =
  let f = fifo e ch in
  if Queue.length f.q < ch.chan_depth then (Queue.push v f.q; true) else (f.ovf <- true; false)

(* A sender's take: the word at the cursor, removed only when the frame
   ends (a kept stream's: kept, until a commit). *)
let take ?(keep = false) e ch =
  let f = fifo e ch in
  if f.taken < Queue.length f.q then (
    let v = List.nth (List.of_seq (Queue.to_seq f.q)) f.taken in
    f.taken <- f.taken + 1;
    if keep then f.keep_now <- true;
    if not (List.memq f e.takes) then e.takes <- f :: e.takes;
    Some v)
  else None

let commit_takes e =
  List.iter
    (fun f ->
      if f.keep_now then f.kept <- max f.kept f.taken
      else (
        for _ = 1 to f.taken do
          ignore (Queue.pop f.q)
        done;
        f.kept <- max 0 (f.kept - f.taken));
      f.taken <- 0;
      f.keep_now <- false)
    e.takes;
  e.takes <- []

(* A removed head word (a pop): if it was kept, it is no longer. *)
let pop_head f =
  let v = Queue.pop f.q in
  f.kept <- max 0 (f.kept - 1);
  v

let nth_word f k = List.nth (List.of_seq (Queue.to_seq f.q)) k

(* ---------------- Transfers ---------------- *)

type crc_st = {
  cw : int;
  poly : int;
  mutable reg : int;
  init : int;
  xor_out : int;
  ok_dst : Ir.expr option;
  mutable fed : bool list; (* the bits fed, last first *)
  mutable nfed : int;
  mutable word_end : int; (* a stream ~count: bits fed at its last whole word *)
}
type stuff_st = { after : int; sval : bool option; mutable run_v : bool; mutable run_n : int; s_else : Ir.node list option }

type chars_st = {
  parity : [ `Even | `Odd ] option;
  stop : int;
  data : int;
  mutable count : int;
  mutable par : bool;
  mutable good : bool;
  c_ok : Ir.expr option;
  c_else : Ir.node list option;
}

(* A feed: the accumulator, and the word of a sum being taken. *)
type acc_st = { acc : Ir.acc; mutable word : int; mutable wbits : int }

type region =
  | R_crc of crc_st
  | R_stuff of stuff_st
  | R_chars of chars_st
  | R_mon of Ir.node list
  | R_arb
  | R_coded of Ir.node list
  | R_acc of acc_st

type env = { br : bool; (* inside by_receiver *) regions : region list (* innermost first *) }

type xf = {
  e : engine;
  line : Ir.line;
  is_send : bool; (* the step: send *)
  g : grid;
  mutable lost : bool;
  mutable nbits : int;
  mutable last_ours : bool;
  mutable gap : C.gap;
  mutable seen_bit : bool;
  won : Ir.expr option;
  p_bit : int; (* period: bit; clocked: first phase *)
  p_sample : int; (* period: sample; clocked: second phase *)
  k : int; (* lanes: wires a bit time *)
  mutable lane_pos : int; (* the next bit's place in its bit time *)
  mutable lane_got : bool list; (* the rest of a bit time read *)
  mutable lane_acc : bool list; (* the bits of a bit time to send, reversed *)
  mutable lane_send : bool list; (* a bit time's levels, first wire first *)
  mutable counted : bool; (* a stream ~count stored its count *)
  mutable viol : bool; (* the bit just read was a code violation *)
  mutable park : bool; (* the bit is a park bit: tx releases at its read *)
}

let same_line (a : Ir.line) (b : Ir.line) =
  let wires = Option.map (fun (p : Ir.pin) -> match p.kind with Lanes l -> l | _ -> [ p ]) in
  wires a.tx = wires b.tx && wires a.rx = wires b.rx && a.timing = b.timing && a.idle = b.idle && a.bit_order = b.bit_order
  && a.coding = b.coding && a.inverted = b.inverted

(* This side drives the current item. *)
let ours xf env = (xf.is_send && not xf.lost) <> env.br

let tick_t xf =
  let e = xf.e in
  tick e;
  cut_point e;
  (match e.first_by with
  | Some (d, el) when now e > d ->
      e.first_by <- None;
      raise (Event (el, 0))
  | _ -> ());
  match e.until with
  | Some (c, prev) ->
      let acts = !prev in
      prev := cond e c;
      if acts then raise Until_end
  | None -> ()

let wait_until xf c =
  while now xf.e < c do
    tick_t xf
  done

(* The level a bit puts on tx. *)
let level_of b = if b then Ir.High else Ir.Low

(* A logical level on the wire: ~inverted flips high and low. *)
let wire_level (l : Ir.line) (lv : Ir.level) =
  if not l.inverted then lv else match lv with High -> Low | Low -> High | Released -> Released

(* rx as this side sees it, logical. *)
let rx_at xf (p : Ir.pin) t = seen_at xf.e p t <> xf.line.inverted

(* A level to issue on tx at [t]. *)
let sched xf t tx l = xf.e.sched <- (t, tx, wire_level xf.line l) :: xf.e.sched

let wires (p : Ir.pin) = match p.kind with Lanes l -> l | _ -> [ p ]

(* On lanes, a bit time's levels are [lane_send], first wire first. *)
let set_tx xf (lv : Ir.level option) =
  match xf.line.tx with
  | None -> ()
  | Some tx ->
      List.iteri
        (fun i w ->
          let l =
            match lv with
            | Some _ when xf.k > 1 -> level_of (List.nth xf.lane_send i)
            | Some l -> l
            | None -> xf.line.idle
          in
          issue xf.e w (wire_level xf.line l);
          take_line xf.e w (wire_level xf.line xf.line.idle))
        (wires tx);
      (* the driver enable: high while this side drives, low in the other's bits
         (its own pin: ~inverted is the data line's polarity, not the enable's) *)
      Option.iter
        (fun d ->
          issue xf.e d (if lv = None then Low else High);
          take_line xf.e d Low)
        xf.line.de

let rx_pin xf = match xf.line.rx with Some p -> p | None -> invalid_arg "a read on a line without ~rx"

(* rx at the read point [t] (as seen); on lanes, the other wires' levels
   go to [lane_got]. *)
let read_rx_at xf t =
  match List.map (fun w -> rx_at xf w t) (wires (rx_pin xf)) with
  | v :: rest ->
      xf.lane_got <- rest;
      v
  | [] -> assert false

let seen_rx xf = read_rx_at xf (now xf.e)

(* A transfer's first bit changes at [t] (a sender: as issued; a reader:
   as seen): its ~mark, and the window's start is met. *)
let note_start xf t =
  let e = xf.e in
  if xf.nbits = 0 then (
    e.first_by <- None;
    match e.to_mark with
    | Some m ->
        Hashtbl.replace e.marks m.anc_id t;
        e.to_mark <- None
    | None -> ())

(* A park bit's release, at its read: tx (and the driver enable) let go. *)
let park_release xf =
  if xf.park then (
    Option.iter (fun tx -> List.iter (fun w -> issue xf.e w Released) (wires tx)) xf.line.tx;
    Option.iter (fun d -> issue xf.e d Low) xf.line.de;
    xf.g.tx_driven <- false)

let finish_bit xf ~drove =
  let e = xf.e in
  xf.nbits <- xf.nbits + 1;
  xf.last_ours <- drove;
  xf.g.fresh <- false;
  e.ec_base <- now e + 1

(* -- period -- *)

let resync_scan xf =
  let g = xf.g and e = xf.e in
  match xf.line.timing, xf.line.rx with
  | Period { resync = Some sjw; _ }, Some rx ->
      let sjw = cycles e sjw in
      for t = g.scan + 1 to now e do
        if (not (rx_at xf rx t)) && rx_at xf rx (t - 1) && (not g.resynced) && g.last_read && not g.dominant then
          if t > g.c_seen && t < g.r_seen then (
            let a = min (t - g.c_seen) sjw in
            g.r_seen <- g.r_seen + a;
            g.next <- g.next + a;
            g.resynced <- true)
          else if t >= g.r_seen && t < g.next then (
            let a = min (g.next - t) sjw in
            g.next <- g.next - a;
            g.resynced <- true)
      done;
      g.scan <- max g.scan (now e)
  | _ -> g.scan <- max g.scan (now xf.e)

(* Manchester, a reader (proto.mli: coding): the first transition from the
   receive's start, then each one at least 3/4 bit after the last taken, is
   a bit's middle; the bit is the level 1/4 bit after it. *)
let manchester_read xf =
  let g = xf.g and e = xf.e in
  let rx = List.hd (wires (rx_pin xf)) in
  let from = if g.fresh then g.scan + 1 else g.mid + xf.p_sample in
  let moved t = seen_at e rx t <> seen_at e rx (t - 1) in
  let rec past t = if t > now e then None else if moved t then Some t else past (t + 1) in
  let m =
    match past from with
    | Some t -> t
    | None ->
        let rec live () = if now e >= from && moved (now e) then now e else (tick_t xf; live ()) in
        live ()
  in
  g.mid <- m;
  note_start xf (m - (xf.p_bit / 2));
  g.c_seen <- m - (xf.p_bit / 2);
  g.next <- m + (xf.p_bit / 2);
  g.r_seen <- m + (xf.p_bit / 4);
  g.scan <- m;
  wait_until xf g.r_seen;
  let v = seen_rx xf in
  g.last_read <- v;
  finish_bit xf ~drove:false;
  v

let period_bit xf ~send ~read ~start =
  let g = xf.g and e = xf.e in
  let off = if xf.is_send then Chip.latency_in + Chip.latency_out else 0 in
  if xf.line.coding = Manchester && send = None && read then manchester_read xf else
  let reader_start = start && send = None in
  let edge_start = match g.on_edge with Some c when g.fresh && send = None -> g.on_edge <- None; Some c | _ -> None in
  (* a continuing grid's first bit: its run ended late (the checker's due
     rule holds at engine costs; under jitter it may not) *)
  if xf.nbits = 0 && (not g.fresh) && not start then (
    let due = if send <> None then g.next - off else g.next + xf.p_sample in
    if now e > due then violation "%s: a transfer continuing a bit grid starts %d cycles late (its run took too long)" (if xf.is_send then "send" else "receive") (now e - due));
  let c_seen =
    if edge_start <> None then (
      let c = Option.get edge_start in
      let rec live () = if cond e c then now e else (tick_t xf; live ()) in
      live ())
    else if reader_start then (
      (* the reader waits for the start bit's fall and resyncs to it *)
      let rx = rx_pin xf in
      let fell t = (not (rx_at xf rx t)) && rx_at xf rx (t - 1) in
      let rec past t = if t > now e then None else if fell t then Some t else past (t + 1) in
      match past (g.scan + 1) with
      | Some t -> t
      | None ->
          let rec live () = if fell (now e) then now e else (tick_t xf; live ()) in
          live ())
    else if g.fresh then now e + off
    else (
      let rec go () =
        resync_scan xf;
        if now e >= g.next - off then () else (tick_t xf; go ())
      in
      go ();
      (* a chars start bit we send changes at its place, or once ready if later *)
      if start && now e > g.next - off then now e + off else g.next)
  in
  wait_until xf (c_seen - off);
  note_start xf (c_seen - off);
  (match send, xf.line.tx with
  | Some b, Some tx when xf.line.coding = Manchester ->
      (* 1 = low then high, the middle half a bit on *)
      set_tx xf (Some (level_of (not b)));
      sched xf (c_seen - off + (xf.p_bit / 2)) tx (level_of b)
  | _ -> if send <> None || g.tx_driven then set_tx xf (Option.map level_of send));
  g.mid <- c_seen + (xf.p_bit / 2);
  g.tx_driven <- send <> None;
  g.c_seen <- c_seen;
  g.resynced <- false;
  g.dominant <- send = Some false;
  g.next <- c_seen + xf.p_bit;
  g.r_seen <- c_seen + xf.p_sample;
  let rec go () =
    resync_scan xf;
    let r = if read || off = 0 then g.r_seen else g.r_seen - off in
    if now e >= r then () else (tick_t xf; go ())
  in
  go ();
  if send <> None then park_release xf;
  let v = if read then seen_rx xf else Option.value send ~default:false in
  g.last_read <- v;
  finish_bit xf ~drove:(send <> None && not xf.park);
  v

(* -- clocked: we drive the clock -- *)

let clocked_bit xf ~send ~read =
  let g = xf.g and e = xf.e in
  match xf.line.timing with
  | Clocked { clock; sample = Both; t_hold; idle; t_low; t_high; read = rd } ->
      (* a bit a phase, from the edge that starts it *)
      let h = cycles e t_hold in
      take_line e clock idle;
      let f =
        if g.fresh then now e
        else
          let rec go () = if now e >= g.next then now e else (tick_t xf; go ()) in
          go ()
      in
      (* fresh, the first bit is the phase at ~idle, from at once *)
      let level = if g.fresh then idle <> Low else out_level e clock = Low in
      issue e clock (level_of level);
      note_start xf f;
      let len = cycles e ~floor:2 (if level then t_high else t_low) in
      g.next <- f + len;
      wait_until xf (f + h);
      if send <> None || g.tx_driven then set_tx xf (Option.map level_of send);
      g.tx_driven <- send <> None;
      let r = match rd with Some t -> cycles e t | None -> len / 2 in
      if send <> None && xf.park then (wait_until xf (f + r); park_release xf);
      let v =
        if read then (
          let rt = f + r + Chip.latency_out + Chip.latency_in in
          wait_until xf rt;
          read_rx_at xf rt)
        else Option.value send ~default:false
      in
      finish_bit xf ~drove:(not xf.park || send = None);
      v
  | Clocked { clock; sample; t_hold; idle; read = rd; _ } ->
      let od = clock.kind = Open_drain in
      let first, second = if sample = Rise then (Ir.Low, Ir.High) else (Ir.High, Ir.Low) in
      let h = cycles e t_hold in
      take_line e clock idle;
      (* someone else pulls the clock low in a high phase that started at g.hi *)
      let pulled () =
        od && List.exists (fun t -> not (seen_at e clock t)) (List.init (max 0 (now e - g.hi)) (fun i -> g.hi + 1 + i))
      in
      (* the bit before's second phase ends at g.next, or (open drain) once
         someone else pulls the clock low *)
      let f =
        if g.fresh then now e
        else
          let rec go () = if now e >= g.next || (second = High && pulled ()) then now e else (tick_t xf; go ()) in
          go ()
      in
      issue e clock first;
      (* an open-drain high first phase (sample on the fall) starts when the
         clock is seen high *)
      let f =
        if od && first = High then (
          while not (seen e clock) do
            tick_t xf
          done;
          g.hi <- now e;
          now e)
        else f
      in
      note_start xf f;
      wait_until xf (f + h);
      if send <> None || g.tx_driven then set_tx xf (Option.map level_of send);
      g.tx_driven <- send <> None;
      if od && first = High then (
        let rec go () = if now e >= f + xf.p_bit || pulled () then () else (tick_t xf; go ()) in
        go ())
      else wait_until xf (f + xf.p_bit);
      let f2 = now e and early = od && first = High && now e < f + xf.p_bit in
      issue e clock second;
      if send <> None then park_release xf;
      if od && second = High then (
        (* the high phase starts when the clock is seen high *)
        while not (seen e clock) do
          tick_t xf
        done;
        g.hi <- now e;
        g.next <- now e + xf.p_sample)
      else (
        (* our edge is read where the wire sees it; one someone else made
           early is seen already *)
        g.next <- f2 + xf.p_sample;
        if read && (not early) && rd = None then wait_until xf (f2 + Chip.latency_out + Chip.latency_in));
      let v =
        match rd with
        | Some t when read ->
            (* ~read: the wire t after the first edge reached the pin, seen 3 after its issue *)
            let rt = f + cycles e t + Chip.latency_out + Chip.latency_in in
            wait_until xf rt;
            read_rx_at xf rt
        | _ -> if read then seen_rx xf else Option.value send ~default:false
      in
      finish_bit xf ~drove:true;
      v
  | _ -> assert false

(* -- clocked_by: the other side's clock -- *)

let edge e (p : Ir.pin) ~rise t = seen_at e p t = rise && seen_at e p (t - 1) <> rise

let rec next_edge xf p ~rise ~from =
  let e = xf.e in
  let rec past t = if t > now e then None else if edge e p ~rise t then Some t else past (t + 1) in
  match past from with
  | Some t -> t
  | None ->
      tick_t xf;
      next_edge xf p ~rise ~from:(now e)

let clocked_by_bit xf ~send ~read =
  let g = xf.g and e = xf.e in
  match xf.line.timing with
  | Clocked_by { clock; sample = Both; t_hold; preload; _ } ->
      (* a bit per edge: each read edge is the next bit's change edge *)
      let h = cycles e t_hold in
      let any t = seen_at e clock t <> seen_at e clock (t - 1) in
      let rec next_any from =
        let rec past t = if t > now e then None else if any t then Some t else past (t + 1) in
        match past from with Some t -> t | None -> tick_t xf; next_any (now e)
      in
      if send <> None || g.tx_driven then (
        let c =
          if g.fresh && preload && send <> None then now e
          else if g.fresh then (
            let oldest = max 1 (now e - ring + 2) in
            let rec last t = if t < oldest then None else if any t then Some t else last (t - 1) in
            match last (now e) with None -> now e | Some t -> max (now e) (t + h))
          else max (now e) (g.scan + h)
        in
        wait_until xf c;
        note_start xf c;
        set_tx xf (Option.map level_of send));
      g.tx_driven <- send <> None;
      let r = next_any (g.scan + 1) in
      note_start xf r;
      wait_until xf r;
      g.scan <- r;
      if send <> None then park_release xf;
      let v = if read then read_rx_at xf r else Option.value send ~default:false in
      finish_bit xf ~drove:(send <> None && not xf.park);
      v
  | Clocked_by { clock; sample; preload = true; _ } when g.fresh && send <> None ->
      (* preloaded: driven at once, until the first change edge (no sample
         edge reads it: PS/2's start bit, a request to send); the next bit
         changes at that edge *)
      note_start xf (now e);
      set_tx xf (Option.map level_of send);
      g.tx_driven <- true;
      let f = next_edge xf clock ~rise:(sample <> Rise) ~from:(now e) in
      wait_until xf f;
      g.scan <- f - 1;
      let v = if read then read_rx_at xf f else Option.value send ~default:false in
      finish_bit xf ~drove:true;
      v
  | Clocked_by { clock; sample; t_hold; _ } ->
      let h = cycles e t_hold in
      let sample_rise = sample = Rise in
      if send <> None || g.tx_driven then (
        let c =
          if g.fresh then
            (* t_hold after the last change edge if the clock still has the
               level it left (at once if that has passed, or none), else
               after the next *)
            let oldest = max 1 (now e - ring + 2) in
            let rec last t = if t < oldest then None else if edge e clock ~rise:(not sample_rise) t then Some t else last (t - 1) in
            match last (now e) with
            | None -> now e
            | Some t ->
                if seen e clock = not sample_rise then max (now e) (t + h)
                else next_edge xf clock ~rise:(not sample_rise) ~from:(now e + 1) + h
          else next_edge xf clock ~rise:(not sample_rise) ~from:(g.scan + 1) + h
        in
        wait_until xf c;
        note_start xf c;
        set_tx xf (Option.map level_of send));
      g.tx_driven <- send <> None;
      let r = next_edge xf clock ~rise:sample_rise ~from:(g.scan + 1) in
      note_start xf r;
      wait_until xf r;
      g.scan <- r;
      if send <> None then park_release xf;
      let v = if read then read_rx_at xf r else Option.value send ~default:false in
      finish_bit xf ~drove:(send <> None && not xf.park);
      v
  | _ -> assert false

(* -- pulses -- *)

let symbol_len e sym = List.fold_left (fun k (_, t) -> k + cycles e ~floor:1 t) 0 sym

let level_at e sym r =
  let rec go t = function
    | [] -> None
    | (l, d) :: rest ->
        let n = cycles e ~floor:1 d in
        if r < t + n then Some l else go (t + n) rest
  in
  go 0 sym

(* A symbol's levels from [c] (as issued). *)
let schedule xf c sym =
  let e = xf.e in
  ignore
    (List.fold_left
       (fun t (l, d) ->
         (if t = c then set_tx xf (Some l) else match xf.line.tx with Some tx -> sched xf t tx l | None -> ());
         t + cycles e ~floor:1 d)
       c sym)

(* Where a reader samples: [read], else where the symbols first differ. *)
let read_point e ~zero ~one (rd : Ir.time option) =
  match rd with
  | Some t -> cycles e t
  | None ->
      let n = min (symbol_len e zero) (symbol_len e one) in
      let rec go r = if r >= n then n - 1 else if level_at e zero r <> level_at e one r then r else go (r + 1) in
      go 0

let pulses_bit xf ~zero ~one ~rd ~send ~read =
  let g = xf.g and e = xf.e in
  let rd = read_point e ~zero ~one rd in
  let first = fst (List.hd zero) in
  let symbol b = if b then one else zero in
  if xf.is_send then (
    if xf.nbits = 0 && (not g.fresh) && now e > g.next then
      violation "send: a transfer continuing a pulses grid starts %d cycles late (its run took too long)" (now e - g.next);
    let c = if g.fresh then now e else max g.next (now e) in
    wait_until xf c;
    note_start xf c;
    (match send with
    | Some b -> schedule xf c (symbol b)
    | None -> (
        (* the other side answers: we send a 1's first level *)
        match one with
        | (l, d) :: _ ->
            schedule xf c [ (l, d) ];
            Option.iter (fun tx -> sched xf (c + cycles e ~floor:1 d) tx xf.line.idle) xf.line.tx
        | [] -> ()));
    let r = if read then c + rd + Chip.latency_in + Chip.latency_out else c + rd in
    wait_until xf r;
    let v = if read then seen_rx xf else Option.value send ~default:false in
    g.next <- c + symbol_len e (symbol v);
    (* an answered bit is ours too: we drive its first level (Lines: a
       bit is ours if this side drives tx in it), so it releases at the
       next symbol's start *)
    finish_bit xf ~drove:(send <> None || (read && (not xf.lost) && one <> [] && xf.line.tx <> None));
    v)
  else (
    (* a reader: the next change to the first level, at least the shorter
       symbol on; a released level reads high *)
    let rx = rx_pin xf in
    let is_first t = rx_at xf rx t = (first <> Low) in
    let start t = is_first t && not (is_first (t - 1)) in
    let from = if g.fresh then now e else max (g.scan + 1) g.next in
    let rec past t = if t > now e then None else if start t then Some t else past (t + 1) in
    let c =
      match past from with
      | Some t -> t
      | None ->
          let rec live () = if start (now e) then now e else (tick_t xf; live ()) in
          live ()
    in
    note_start xf c;
    (match send with Some b -> schedule xf (max c (now e)) (symbol b) | None -> ());
    wait_until xf (c + rd);
    let v = seen_rx xf in
    g.next <- c + min (symbol_len e zero) (symbol_len e one);
    g.scan <- now e;
    finish_bit xf ~drove:(send <> None);
    v)

(* A symbol this side sends on its own (an alphabet's): from the end of
   the one before; the step ends as its last segment starts. *)
let symbol_send xf sym =
  let g = xf.g and e = xf.e in
  let c = if g.fresh then now e else max g.next (now e) in
  wait_until xf c;
  note_start xf c;
  schedule xf c sym;
  let len = symbol_len e sym in
  g.next <- c + len;
  wait_until xf (c + len - cycles e ~floor:1 (snd (List.nth sym (List.length sym - 1))));
  finish_bit xf ~drove:true

(* A ~tol reader (proto.mli: Timing.pulses): from the symbol's start (the
   end of the one before; fresh, the first change of rx), once every one
   of [cands] matches or not: the first that matches ending at a change,
   else the first that matches. *)
let symbol_match xf ~tol cands =
  let g = xf.g and e = xf.e in
  let rx = rx_pin xf in
  let at t = rx_at xf rx t in
  let rec first_change t = if t > now e then (tick_t xf; first_change t) else if at t <> at (t - 1) then t else first_change (t + 1) in
  let s = if g.fresh then first_change (max (now e) (g.scan + 1)) else g.next in
  note_start xf s;
  (* `Match (end, at a change), `Fail, or `More (history short). [resume]:
     where a segment's scan (from pos, n long) stopped for want of history,
     so each tick scans only the new cycle (else a symbol of L cycles
     costs L^2/2). *)
  let resume = Hashtbl.create 8 in
  let status sym =
    let rec seg pos = function
      | [] -> `Match (pos, true)
      | (l, d) :: rest -> (
          let n = cycles e ~floor:1 d and lv = l <> Ir.Low in
          if pos > now e then `More
          else if at pos <> lv then `Fail
          else
            let rec scan x =
              if x > now e then (Hashtbl.replace resume (pos, n) x; `More)
              else if at x <> at (x - 1) then if x < pos + n - tol then `Fail else `Change x
              else if x >= pos + n + tol then `Held
              else scan (x + 1)
            in
            match scan (Option.value (Hashtbl.find_opt resume (pos, n)) ~default:(pos + 1)), rest with
            | `More, _ -> `More
            | `Fail, _ -> `Fail
            | `Change x, _ -> seg x rest
            | `Held, [] -> `Match (pos + n, false)
            | `Held, _ -> `Fail)
    in
    seg s sym
  in
  let rec decide () =
    let st = List.mapi (fun i c -> (i, status c)) cands in
    if List.exists (fun (_, x) -> x = `More) st then (
      tick_t xf;
      decide ())
    else
      let pick ch = List.find_map (function i, `Match (t, c) when c = ch -> Some (i, t) | _ -> None) st in
      match pick true with Some r -> Some r | None -> pick false
  in
  let r = decide () in
  g.next <- (match r with Some (_, t) -> t | None -> now e);
  g.scan <- now e;
  finish_bit xf ~drove:false;
  Option.map fst r

(* A data bit on an alphabet line. *)
let symbols_bit xf ~send ~read =
  match xf.line.timing with
  | Symbols { zero; one; tol = None; read = rd; _ } -> pulses_bit xf ~zero ~one ~rd ~send ~read
  | Symbols { zero; one; tol = Some tol; _ } -> (
      match send with
      | Some b ->
          if read then unsupported "a read back on a ~tol line";
          symbol_send xf (if b then one else zero);
          b
      | None -> (
          if xf.is_send then unsupported "a ~tol line read by a send";
          match symbol_match xf ~tol [ zero; one ] with
          | Some i -> i = 1
          | None ->
              xf.viol <- true;
              false))
  | _ -> assert false

(* Coding.cells: [nc] cells from the grid's next change (each a bit time
   / n; a reader reads each at its middle); gives the cells read (else
   those sent). *)
let cells_run xf (cs : Ir.cells) ~send ~read ~nc =
  let g = xf.g and e = xf.e in
  let pc = xf.p_bit / cs.n in
  let off = if xf.is_send then Chip.latency_in + Chip.latency_out else 0 in
  let c_seen =
    if g.fresh then now e + off
    else (
      wait_until xf (g.next - off);
      g.next)
  in
  wait_until xf (c_seen - off);
  note_start xf (c_seen - off);
  (match send, xf.line.tx with
  | Some l, Some tx ->
      List.iteri (fun i c -> if i = 0 then set_tx xf (Some (level_of c)) else sched xf (c_seen - off + (i * pc)) tx (level_of c)) l
  | _ -> if g.tx_driven then set_tx xf None);
  g.tx_driven <- send <> None;
  g.c_seen <- c_seen;
  g.next <- c_seen + (nc * pc);
  let got =
    List.init nc (fun i ->
        let m = c_seen + (i * pc) + (pc / 2) in
        if read then (
          wait_until xf m;
          seen_rx xf)
        else (
          wait_until xf (m - off);
          match send with Some l -> List.nth l i | None -> false))
  in
  finish_bit xf ~drove:(send <> None);
  got

let cells_bit xf (cs : Ir.cells) ~send ~read =
  let g = xf.g in
  let st = g.cst in
  let enc b = cs.enc.((2 * st) + Bool.to_int b) in
  let got = cells_run xf cs ~send:(Option.map (fun b -> fst (enc b)) send) ~read ~nc:cs.n in
  let v =
    if not read then Option.value send ~default:false
    else if got = fst (enc false) then false
    else if got = fst (enc true) then true
    else (
      xf.viol <- true;
      false)
  in
  (match send with
  | Some b -> g.cst <- snd (enc b)
  | None -> if not xf.viol then g.cst <- snd (enc v));
  v

(* One bit on the wire: [send] the bit this side drives (None: tx idle),
   [read] whether it takes rx; gives what it read (else what it sent). *)
let phys1 xf ~send ~read ~start =
  let g = xf.g in
  xf.viol <- false;
  let nrzi = xf.line.coding = Nrzi in
  let send_l = match send with Some b when nrzi -> Some (if b then g.nrzi else not g.nrzi) | s -> s in
  let prev = g.nrzi in
  let v =
    match xf.line.timing with
    | Period _ -> (
        match xf.line.coding with Cells cs -> cells_bit xf cs ~send:send_l ~read | _ -> period_bit xf ~send:send_l ~read ~start)
    | Clocked _ -> clocked_bit xf ~send:send_l ~read
    | Clocked_by _ -> clocked_by_bit xf ~send:send_l ~read
    | Pulses { zero; one; read = rd } -> pulses_bit xf ~zero ~one ~rd ~send:send_l ~read
    | Symbols _ -> symbols_bit xf ~send:send_l ~read
  in
  if nrzi then (
    g.nrzi <- v;
    if read then v = prev else Option.value send ~default:false)
  else v

(* On lanes a bit time moves [k] bits, first wire first: a read takes them
   all at the first; a send issues them with the last (no time passes
   between the bits of one bit time). *)
let phys xf ~send ~read ~start =
  if xf.k = 1 then phys1 xf ~send ~read ~start
  else
    let pos = xf.lane_pos in
    xf.lane_pos <- (pos + 1) mod xf.k;
    match send with
    | None ->
        if pos = 0 then phys1 xf ~send:None ~read ~start
        else (
          match xf.lane_got with
          | v :: rest ->
              xf.lane_got <- rest;
              v
          | [] -> false)
    | Some b ->
        if read then unsupported "a read back on lanes";
        xf.lane_acc <- b :: xf.lane_acc;
        if pos = xf.k - 1 then (
          xf.lane_send <- List.rev xf.lane_acc;
          xf.lane_acc <- [];
          ignore (phys1 xf ~send:(Some (List.hd xf.lane_send)) ~read:false ~start));
        b

let find_chars env = List.find_map (function R_chars c -> Some c | _ -> None) env.regions
let find_stuff env = List.find_map (function R_stuff s -> Some s | _ -> None) env.regions
let find_mon env = List.find_map (function R_mon l -> Some l | _ -> None) env.regions
let in_arb env = List.exists (function R_arb -> true | _ -> false) env.regions
let find_coded env = List.find_map (function R_coded l -> Some l | _ -> None) env.regions

(* A code violation in the bit just read: the innermost coded's ~else_. *)
let code_violation xf env =
  if xf.viol then (
    xf.viol <- false;
    match find_coded env with Some el when el <> [] -> raise (Event (el, 0)) | _ -> ())

let lose xf =
  xf.lost <- true;
  Option.iter (fun w -> write_dst xf.e w B.gnd) xf.won;
  rewind xf.e

(* A bit with its read-back (monitored, arbitration): what the regions
   take, and rx. *)
let checked xf env ~send ~read ~start =
  let mon = find_mon env and arb = in_arb env in
  let back = send <> None && (mon <> None || arb) in
  let r = phys xf ~send ~read:(read || back) ~start in
  code_violation xf env;
  match send with
  | Some v when back ->
      if arb && v && not r then (lose xf; (r, r))
      else if r <> v then (match mon with Some el -> raise (Event (el, 0)) | None -> (r, r))
      else (r, r)
  | Some v -> (v, r)
  | None -> (r, r)

let crc_step cw poly reg b =
  let f = b <> ((reg lsr (cw - 1)) land 1 = 1) in
  ((reg lsl 1) lxor if f then poly else 0) land ((1 lsl cw) - 1)

let feed st b =
  st.reg <- crc_step st.cw st.poly st.reg b;
  st.fed <- b :: st.fed;
  st.nfed <- st.nfed + 1

(* A crc whose items end in a stream ~count: its CRC is the last [cw]
   bits of the whole words read ([word_end] bits fed, [from] where the
   stream began); fewer do not match. *)
let count_crc_ok st ~from =
  let n = st.word_end in
  if n - from < st.cw then false
  else
    let bits = List.rev st.fed in
    let reg = ref st.init and last = ref 0 in
    List.iteri
      (fun i b -> if i < n - st.cw then reg := crc_step st.cw st.poly !reg b else if i < n then last := (!last lsl 1) lor if b then 1 else 0)
      bits;
    !reg lxor st.xor_out = !last

let acc_width (a : Ir.acc) = match a.akind with Crc_acc { width; _ } | Sum_acc { width; _ } -> width

(* An accumulator's value (a CRC's with xor_out). *)
let acc_value e (a : Ir.acc) =
  let w = acc_width a in
  let r = B.to_int (get_reg e (match a.reg.e with Reg (_, _, id) -> id | _ -> assert false) w) in
  match a.akind with Crc_acc { xor_out; _ } -> r lxor xor_out | Sum_acc _ -> r

(* A data bit into a feed: a CRC steps; a sum takes the word's bits in
   the line's order and adds the word as its last comes. *)
let acc_bit xf st b =
  let e = xf.e in
  let a = st.acc in
  let w = acc_width a in
  let id = match a.reg.e with Reg (_, _, id) -> id | _ -> assert false in
  let reg = B.to_int (get_reg e id w) in
  let put v = set_reg e id (B.of_int ~width:w v) in
  match a.akind with
  | Crc_acc { poly; _ } -> put (crc_step w poly reg b)
  | Sum_acc { unit; op; _ } ->
      let bit = if b then 1 else 0 in
      st.word <- (if xf.line.bit_order = Msb_first then (st.word lsl 1) lor bit else st.word lor (bit lsl st.wbits));
      st.wbits <- st.wbits + 1;
      if st.wbits = unit then (
        let top = 1 lsl w in
        let v =
          match op with
          | `Add -> (reg + st.word) land (top - 1)
          | `Add_carry -> let s = reg + st.word in if s >= top then s - top + 1 else s
          | `Xor -> reg lxor st.word
        in
        put v;
        st.word <- 0;
        st.wbits <- 0)

let rec data_bit xf env ~v ~rx_too =
  let o = ours xf env in
  let ch = find_chars env in
  (match ch with Some c when c.count mod c.data = 0 -> char_start xf env | _ -> ());
  let taken, rx = checked xf env ~send:(if o then Some v else None) ~read:((not o) || rx_too) ~start:false in
  List.iter (function R_crc st -> feed st taken | R_acc st -> acc_bit xf st taken | _ -> ()) env.regions;
  (match ch with
  | Some c ->
      c.count <- c.count + 1;
      c.par <- c.par <> taken;
      if c.count mod c.data = 0 then char_end xf env c
  | None -> ());
  (match find_stuff env with Some st -> stuff_after xf env st taken | None -> ());
  (taken, rx)

and char_start xf env =
  let o = ours xf env in
  ignore (checked xf env ~send:(if o then Some false else None) ~read:(not o) ~start:true)

and char_end xf env c =
  let o = ours xf env in
  let bit b =
    let taken, _ = checked xf env ~send:(if o then Some b else None) ~read:(not o) ~start:false in
    taken
  in
  (match c.parity with
  | Some p ->
      let want = if p = `Even then c.par else not c.par in
      if bit want <> want && not o then (
        c.good <- false;
        match c.c_ok, c.c_else with None, Some el -> raise (Event (el, 0)) | _ -> ())
  | None -> ());
  for _ = 1 to c.stop do
    if (not (bit true)) && not o then (
      c.good <- false;
      match c.c_else with Some el -> raise (Event (el, 0)) | None -> ())
  done;
  if not o then
    Option.iter (fun ok -> write_dst xf.e ok (B.of_bool (bool_of (eval xf.e ok) && c.good))) c.c_ok;
  c.par <- false;
  c.good <- true

and stuff_after xf env st b =
  let counts b = match st.sval with None -> true | Some v -> v = b in
  if counts b then
    if st.run_n > 0 && st.run_v = b then st.run_n <- st.run_n + 1
    else (
      st.run_v <- b;
      st.run_n <- 1)
  else st.run_n <- 0;
  if st.run_n >= st.after then (
    let o = ours xf env in
    let taken, _ = checked xf env ~send:(if o then Some (not b) else None) ~read:(not o) ~start:false in
    if (not o) && taken = b then (match st.s_else with Some el -> raise (Event (el, 0)) | None -> ());
    if counts taken then (
      st.run_v <- taken;
      st.run_n <- 1)
    else st.run_n <- 0)

(* Bits into a destination's 16-bit register words, each written as its
   last bit is read; [finish] zeroes and writes the rest. *)
let word_writer e (dst : Ir.expr) =
  let w = dst.width in
  let got = Array.make w false and value = Array.make w false in
  let rec words lo (x : Ir.expr) =
    match x.e with
    | Concat l ->
        fst (List.fold_left (fun (acc, lo) (p : Ir.expr) -> (acc @ words lo p, lo + p.width)) ([], lo) (List.rev l))
    | Reg _ -> List.init (chunks x.width) (fun k -> (x, k, lo + (16 * k), lo + min x.width (16 * (k + 1)) - 1, ref false))
    | _ -> invalid_arg "read into: not a var"
  in
  let ws = words 0 dst in
  let store ((x : Ir.expr), k, lo, hi, written) =
    written := true;
    match x.e with
    | Reg (_, _, id) ->
        let cur = bools (get_reg e id x.width) in
        for i = lo to hi do
          cur.((16 * k) + i - lo) <- value.(i)
        done;
        set_reg e id (of_bools cur 0 (x.width - 1))
    | _ -> ()
  in
  let set pos b =
    got.(pos) <- true;
    value.(pos) <- b;
    List.iter
      (fun ((_, _, lo, hi, written) as word) ->
        if (not !written) && pos >= lo && pos <= hi then (
          let all = ref true in
          for i = lo to hi do
            if not got.(i) then all := false
          done;
          if !all then store word))
      ws
  in
  let finish () = List.iter (fun ((_, _, _, _, written) as word) -> if not !written then store word) ws in
  (set, finish)

let bit_pos (l : Ir.line) w k = if l.bit_order = Msb_first then w - 1 - k else k

let rec walk xf env items = List.iter (item xf env) items

and leaf xf env n f =
  let o = ours xf env in
  let own = C.own_work ~sending:o n in
  let before = xf.nbits in
  f (C.gap_cost xf.gap own);
  if xf.nbits > before then (
    xf.gap <- C.after_bit;
    xf.seen_bit <- true)
  else xf.gap <- C.after_item xf.gap n own

and item xf env (n : Ir.node) =
  let e = xf.e in
  match n with
  | Field { x; bits; into; order } ->
      leaf xf env n (fun _ ->
          let w = x.width in
          let count = match bits with None -> w | Some b -> min w (to_int (eval e b)) in
          let sender = ours xf env in
          let v = if sender then bools (eval e x) else Array.make w false in
          let set, finish = if sender then (fun _ _ -> ()), ignore else word_writer e x in
          let set_into, finish_into =
            match into with Some y when sender -> word_writer e y | _ -> ((fun _ _ -> ()), ignore)
          in
          let taken = Array.make w false in
          for k = 0 to count - 1 do
            let pos = bit_pos { xf.line with bit_order = Option.value order ~default:xf.line.bit_order } w k in
            let tk, rx = data_bit xf env ~v:v.(pos) ~rx_too:(into <> None && ours xf env) in
            taken.(pos) <- tk;
            set pos tk;
            set_into pos rx
          done;
          finish ();
          finish_into ();
          (* a sender that lost arbitration in it reads it as a receiver *)
          if sender && xf.lost then write_dst e x (of_bools taken 0 (w - 1)))
  | Expect (c, el) ->
      leaf xf env n (fun _ ->
          let v = bools (eval e c) and w = c.width in
          for k = 0 to w - 1 do
            let pos = bit_pos xf.line w k in
            let reading = not (ours xf env) in
            let tk, _ = data_bit xf env ~v:v.(pos) ~rx_too:false in
            if reading && tk <> v.(pos) && el <> [] then raise (Event (el, 0))
          done)
  | Reserved c ->
      leaf xf env n (fun _ ->
          let v = bools (eval e c) and w = c.width in
          for k = 0 to w - 1 do
            ignore (data_bit xf env ~v:v.(bit_pos xf.line w k) ~rx_too:false)
          done)
  | Park c ->
      (* each bit driven until its read; the reader ignores them *)
      leaf xf env n (fun _ ->
          let v = bools (eval e c) and w = c.width in
          for k = 0 to w - 1 do
            xf.park <- ours xf env;
            Fun.protect ~finally:(fun () -> xf.park <- false) (fun () -> ignore (data_bit xf env ~v:v.(bit_pos xf.line w k) ~rx_too:false))
          done)
  | Skip k ->
      leaf xf env n (fun _ ->
          for _ = 1 to to_int (eval e k) do
            ignore (phys xf ~send:None ~read:false ~start:false)
          done)
  | Stream _ -> leaf xf env n (fun work -> stream xf env n work)
  | Crc { width; poly; init; xor_out; ok; over } ->
      let st = { cw = width; poly; reg = init; init; xor_out; ok_dst = ok; fed = []; nfed = 0; word_end = 0 } in
      walk xf { env with regions = R_crc st :: env.regions } over;
      let value = st.reg lxor xor_out in
      let matched = ref true in
      for k = width - 1 downto 0 do
        let b = (value lsr k) land 1 = 1 in
        let reading = not (ours xf env) in
        let tk, _ = data_bit xf env ~v:b ~rx_too:false in
        if reading && tk <> b then matched := false
      done;
      xf.gap <- C.after_bit;
      xf.seen_bit <- true;
      if not (ours xf env) then Option.iter (fun ok -> write_dst e ok (B.of_bool !matched)) ok
  | Stuffed { after; value; over; else_ } ->
      let value = Option.map (fun v -> bool_of (eval e v)) value in
      walk xf { env with regions = R_stuff { after; sval = value; run_v = false; run_n = 0; s_else = else_ } :: env.regions } over
  | Chars { parity; stop; ok; over; else_; data } ->
      if not (ours xf env) then Option.iter (fun ok -> write_dst e ok B.vdd) ok;
      walk xf
        { env with regions = R_chars { parity; stop; data; count = 0; par = false; good = true; c_ok = ok; c_else = else_ } :: env.regions }
        over
  | By_receiver l ->
      walk xf { br = not env.br; regions = List.filter (function R_mon _ | R_arb -> false | _ -> true) env.regions } l
  | Monitored { over; else_ } -> walk xf { env with regions = R_mon else_ :: env.regions } over
  | Arbitration { over; _ } -> walk xf { env with regions = R_arb :: env.regions } over
  | Feed { acc; over } -> walk xf { env with regions = R_acc { acc; word = 0; wbits = 0 } :: env.regions } over
  | Acc_check { acc; ok; else_ } ->
      leaf xf env n (fun _ ->
          let w = acc_width acc in
          let value = acc_value e acc in
          let reading = not (ours xf env) in
          let matched = ref true in
          for k = 0 to w - 1 do
            (* a CRC's x^(w-1) first; a sum as a field, in the line's order *)
            let pos = match acc.akind with Crc_acc _ -> w - 1 - k | Sum_acc _ -> bit_pos xf.line w k in
            let b = (value lsr pos) land 1 = 1 in
            let tk, _ = data_bit xf env ~v:b ~rx_too:false in
            if reading && tk <> b then matched := false
          done;
          if reading then (
            Option.iter (fun ok -> write_dst e ok (B.of_bool !matched)) ok;
            match else_ with Some el when not !matched -> raise (Event (el, 0)) | _ -> ()))
  | Branch (c, a, b) ->
      xf.gap <- C.after_test xf.gap c;
      walk xf env (if cond e c then a else b)
  | Raw { cells; else_ } ->
      leaf xf env n (fun _ ->
          let o = ours xf env in
          let got =
            match xf.line.coding with
            | Cells cs -> cells_run xf cs ~send:(if o then Some cells else None) ~read:(not o) ~nc:(List.length cells)
            | _ -> List.map (fun c -> phys xf ~send:(if o then Some c else None) ~read:(not o) ~start:false) cells
          in
          if (not o) && got <> cells then Option.iter (fun el -> raise (Event (el, 0))) else_)
  | Sym { syms; into; else_ } ->
      leaf xf env n (fun _ ->
          if ours xf env then
            let i = match into with Some x -> min (to_int (eval e x)) (List.length syms - 1) | None -> 0 in
            symbol_send xf (List.nth syms i)
          else
            let r =
              match xf.line.timing with
              | Pulses { zero; one; read = rd } | Symbols { zero; one; tol = None; read = rd; _ } ->
                  let s = if pulses_bit xf ~zero ~one ~rd ~send:None ~read:true then one else zero in
                  List.find_index (fun x -> x = s) syms
              | Symbols { tol = Some tol; _ } -> symbol_match xf ~tol syms
              | _ -> invalid_arg "sym: not an alphabet line"
            in
            match r, else_ with
            | Some i, _ -> Option.iter (fun (x : Ir.expr) -> write_dst e x (B.of_int ~width:x.width i)) into
            | None, Some el -> raise (Event (el, 0))
            | None, None -> Option.iter (fun (x : Ir.expr) -> write_dst e x (B.zero x.width)) into)
  | Coded { over; else_ } -> walk xf { env with regions = R_coded else_ :: env.regions } over
  | _ -> invalid_arg "not a frame item"

and stream xf env (s : Ir.node) work =
  let e = xf.e in
  match s with
  | Stream { ch; words; until = _; count; into; else_; keep } -> (
      let w = ch.chan_width in
      let word_bits ~send_v =
        let taken = Array.make w false in
        for k = 0 to w - 1 do
          let pos = bit_pos xf.line w k in
          let tk, _ = data_bit xf env ~v:(match send_v with Some v -> v.(pos) | None -> false) ~rx_too:false in
          taken.(pos) <- tk
        done;
        of_bools taken 0 (w - 1)
      in
      let read_word () =
        let v = word_bits ~send_v:None in
        let f = fifo e ch in
        if Queue.length f.q < ch.chan_depth then Queue.push v f.q
        else match else_ with Some el -> raise (Event (el, 0)) | None -> f.ovf <- true
      in
      match count with
      | Some cnt ->
          (* a reader: words until ~until acts (or an ~else_ ends it) *)
          let n = ref 0 and top = (1 lsl cnt.width) - 1 in
          let crcs = List.filter_map (function R_crc st -> Some (st, st.nfed) | _ -> None) env.regions in
          List.iter (fun (st, from) -> st.word_end <- from) crcs;
          let store () =
            xf.counted <- true;
            write_dst e cnt (B.of_int ~width:cnt.width (min !n top));
            List.iter (fun (st, from) -> Option.iter (fun ok -> write_dst e ok (B.of_bool (count_crc_ok st ~from))) st.ok_dst) crcs
          in
          (try
             while true do
               (* words beyond what [count] can count are read, not pushed *)
               if !n < top then read_word () else ignore (word_bits ~send_v:None);
               List.iter (fun (st, _) -> st.word_end <- st.nfed) crcs;
               incr n
             done
           with ex ->
             store ();
             raise ex)
      | None ->
          let nw = match words with Some x -> to_int (eval e x) | None -> 1 in
          for i = 0 to nw - 1 do
            if ours xf env then (
              let lost_before = xf.lost in
              let v =
                match take ~keep e ch with
                | Some v -> bools v
                | None -> (
                    match else_ with
                    | Some el -> raise (Event (el, if i = 0 then work else 0))
                    | None ->
                        (fifo e ch).unf <- true;
                        Array.make w false)
              in
              let got = word_bits ~send_v:(Some v) in
              if xf.lost && not lost_before then Option.iter (fun d -> ignore (push_word e d got)) into)
            else if xf.lost && xf.is_send then (
              let got = word_bits ~send_v:None in
              Option.iter (fun d -> ignore (push_word e d got)) into)
            else read_word ()
          done)
  | _ -> assert false

let line_lengths e (l : Ir.line) =
  match l.timing with
  | Period { bit; sample; _ } ->
      let p = cycles e ~floor:4 bit in
      let s =
        match sample with
        | Some s -> cycles e s
        | None -> if l.coding = Manchester then p * 3 / 4 else p / 2
      in
      (p, s)
  | Clocked { sample; t_low; t_high; _ } ->
      let lo = cycles e ~floor:2 t_low and hi = cycles e ~floor:2 t_high in
      if sample = Rise then (lo, hi) else (hi, lo)
  | Clocked_by _ | Pulses _ | Symbols _ -> (0, 0)

let sub_items (n : Ir.node) =
  match n with
  | By_receiver l | Crc { over = l; _ } | Chars { over = l; _ } | Stuffed { over = l; _ } | Monitored { over = l; _ }
  | Arbitration { over = l; _ } | Coded { over = l; _ } | Feed { over = l; _ } ->
      l
  | Branch (_, a, b) -> a @ b
  | _ -> []

let rec won_of l =
  List.find_map (fun n -> match n with Ir.Arbitration { won; _ } -> Some won | n -> won_of (sub_items n)) l

let rec untils l =
  List.concat_map (fun n -> match n with Ir.Stream { until = Some c; _ } -> [ c ] | n -> untils (sub_items n)) l

let rec counts l =
  List.concat_map (fun n -> match n with Ir.Stream { count = Some c; _ } -> [ c ] | n -> counts (sub_items n)) l

type flow = Next | Jump of int

(* A transfer's anchoring (proto.mli Anchors): the anchor's cycle, its
   ~mark, ~at (cycles from the anchor), ~on_edge, and the window's ~else_. *)
type anch = { base : int; a_mark : Ir.anchor option; a_at : (int * int) option; a_edge : Ir.expr option; a_else : Ir.node list }

(* A receive whose first bit the other side starts (it waits for it). *)
let rec starts_chars = function
  | [] -> false
  | Ir.Chars _ :: _ -> true
  | (Ir.Crc { over; _ } | Monitored { over; _ } | Arbitration { over; _ }) :: rest -> starts_chars (over @ rest)
  | Branch (_, a, b) :: rest -> starts_chars (a @ rest) || starts_chars (b @ rest)
  | _ -> false

let theirs_start (l : Ir.line) frame ~on_edge =
  match l.timing with
  | Period _ -> on_edge || starts_chars frame || l.coding = Manchester
  | Pulses _ | Symbols _ | Clocked_by _ -> true
  | Clocked _ -> false

(* ---------------- Steps ---------------- *)

let rec exec_list e = function
  | [] -> Next
  | n :: rest -> ( match exec e n with Next -> exec_list e rest | j -> j)

and exec e (n : Ir.node) : flow =
  match n with
  | Assign (d, x) ->
      run e (C.stores d + C.assign_ops d x) (fun () -> write_dst e d (eval e x));
      Next
  | Push (ch, x) ->
      run e (chunks x.width + C.ops x) (fun () -> ignore (push_word e ch (eval e x)));
      Next
  | Drive (p, l) ->
      run e 1 (fun () -> e.pd <- (p, l) :: List.filter (fun ((q : Ir.pin), _) -> q.pin_id <> p.pin_id) e.pd);
      Next
  | Goto s ->
      run e 1 ignore;
      Jump s
  | Fail k -> raise (Fail_ k)
  | Branch (c, a, b) ->
      let v = ref false in
      run e (1 + C.ops c) (fun () -> v := cond e c);
      exec_list e (if !v then a else b)
  | Pop (ch, d) ->
      let f = fifo e ch in
      let pop () = write_dst e d (pop_head f) in
      if Queue.length f.q > 0 then run e (C.stores d) pop
      else (
        (* a timed step: until a word is there, then the pop, in the run after *)
        timed_begin e;
        e.grid <- None;
        let s = now e in
        let rec go prev =
          let v = Queue.length f.q > 0 in
          if (now e = s && v) || (now e > s && prev) then ()
          else (
            tick e;
            cut_point e;
            go v)
        in
        go false;
        timed_end e;
        run e (C.stores d) pop);
      Next
  | Hold t -> exec_hold e n t None None
  | Wait (c, timeout, elapsed, el) -> exec_wait e n c timeout elapsed el None None
  | Timed { step; mark; from; at; on_edge; else_ } -> (
      (* proto.mli Anchors: [base], the anchor's cycle *)
      let base =
        match from with
        | None | Some { anc_id = 0; _ } -> e.ec_base
        | Some m -> (
            match Hashtbl.find_opt e.marks m.anc_id with
            | Some t -> t
            | None -> violation "~from:%s: not marked in this transaction" m.anc_name)
      in
      let from = Option.map (fun _ -> base) from in
      match step with
      | Hold t -> exec_hold e step t mark from
      | Wait (c, timeout, elapsed, el) -> exec_wait e step c timeout elapsed el mark from
      | Send (l, f) ->
          transfer e ~send:true l None f step ~anch:{ base; a_mark = mark; a_at = Option.map (fun (lo, hi) -> (cycles e lo, cycles e hi)) at; a_edge = on_edge; a_else = else_ }
      | Receive (l, h, f) ->
          transfer e ~send:false l h f step ~anch:{ base; a_mark = mark; a_at = Option.map (fun (lo, hi) -> (cycles e lo, cycles e hi)) at; a_edge = on_edge; a_else = else_ }
      | _ -> invalid_arg "anchoring: not a timed step")
  | Peek (ch, d, i) ->
      let f = fifo e ch in
      let k = to_int (eval e i) in
      let cost = C.stores d + C.ops i in
      let peek () = write_dst e d (nth_word f k) in
      if Queue.length f.q > k then run e cost peek
      else (
        (* as a pop: until the word is there, then the read, in the run after *)
        timed_begin e;
        e.grid <- None;
        let s = now e in
        let rec go prev =
          let v = Queue.length f.q > k in
          if (now e = s && v) || (now e > s && prev) then ()
          else (
            tick e;
            cut_point e;
            go v)
        in
        go false;
        timed_end e;
        run e cost peek);
      Next
  | Commit ch ->
      let f = fifo e ch in
      run e 1 (fun () ->
          for _ = 1 to min f.kept (Queue.length f.q) do
            ignore (Queue.pop f.q)
          done;
          f.kept <- 0);
      Next
  | Store (t, i, v) ->
      run e (C.store_cost t i v) (fun () -> match slot t (eval e i) with -1 -> () | k -> (table e t).(k) <- eval e v);
      Next
  | Repeat { count; index; body } ->
      let n = ref 0 in
      run e (1 + C.ops count) (fun () -> n := to_int (eval e count));
      for k = 0 to !n - 1 do
        run e (C.repeat_pass index) (fun () ->
            Option.iter (fun (d : Ir.expr) -> write_dst e d (B.of_int ~width:d.width k)) index);
        match exec_list e body with Next -> () | Jump _ -> invalid_arg "loop: a goto out of it"
      done;
      Next
  | Machine _ -> exec_machine e n
  | Send (l, f) -> transfer e ~send:true l None f n
  | Receive (l, h, f) -> transfer e ~send:false l h f n
  | _ -> invalid_arg "not a step"

(* [mark]: name the step's start; [from]: the anchor's cycle, its end is
   [t] after it (proto.mli Anchors). *)
and exec_hold e n t mark from =
  run e (C.setup n) ignore;
  timed_begin e;
  e.grid <- None;
  let s = now e in
  Option.iter (fun (m : Ir.anchor) -> Hashtbl.replace e.marks m.anc_id s) mark;
  let len = cycles e ~floor:1 t in
  let last = match from with Some b -> b + len - 1 | None -> s + len - 1 in
  if last < s then violation "hold ~from: starts %d cycles after its end (the run before took too long)" (s - last);
  while now e < last do
    tick e;
    cut_point e
  done;
  timed_end e;
  Next

and exec_wait e n c timeout elapsed el mark from =
      run e (C.setup n) ignore;
      timed_begin e;
      e.grid <- None;
      load_stables e c;
      let s = now e in
      Option.iter (fun (m : Ir.anchor) -> Hashtbl.replace e.marks m.anc_id s) mark;
      let tmo = Option.map (cycles e ~floor:1) timeout in
      let tmo_end = Option.map (fun k -> match from with Some b -> b + k - 1 | None -> s + k - 1) tmo in
      (match tmo_end with
      | Some l when l < s -> violation "wait ~from: its timeout was %d cycles before it starts (the run before took too long)" (s - l)
      | _ -> ());
      let rec go prev =
        let v = cond e c in
        if (now e = s && v) || (now e > s && prev) then `Cond
        else
          match tmo_end with
          | Some l when now e >= l -> `Timeout
          | _ ->
              tick e;
              cut_point e;
              go v
      in
      let r = go false in
      Option.iter
        (fun (d : Ir.expr) ->
          let ec = now e - e.ec_base + 1 in
          let top = if d.width >= 62 then max_int else (1 lsl d.width) - 1 in
          write_dst e d (B.of_int ~width:d.width (min ec top)))
        elapsed;
      timed_end e;
      if r = `Timeout then exec_list e el else Next

and exec_machine e n =
  match n with
  | Machine { start; states; on } ->
      run e (List.fold_left (fun k (c, _) -> k + C.timer_ops c) 0 on) (fun () -> List.iter (fun (c, _) -> load_stables e c) on);
      let uid = Oo.id (object end) in
      let entries = List.map (fun (c, s) -> { cond = c; target = s; uid; bf = false; last = false }) on in
      arm e entries;
      let rec go s = match exec_list e (List.assoc s states) with Jump s' -> go s' | Next -> () in
      let rec guarded s =
        match go s with
        | () -> ()
        | exception Cut (On (u, s')) when u = uid ->
            after_cut e;
            guarded s'
      in
      Fun.protect ~finally:(fun () -> disarm e entries) (fun () -> guarded start);
      Next
  | _ -> assert false

and transfer ?anch e ~send (l : Ir.line) hunt frame n =
  run e (C.setup n) ignore;
  e.to_mark <- Option.bind anch (fun a -> a.a_mark);
  let cont = match e.grid with Some g -> same_line g.gline l | None -> false in
  let g =
    match e.grid with
    | Some g when cont ->
        cut_point e;
        commit e;
        e.release <- None;
        e.rel_s2 <- false;
        (* the other side's clock ran on meanwhile: the first bit is at its
           next change edge from S, not at edges already past (they were
           never on the wire) *)
        (match l.timing with Clocked_by _ -> g.scan <- max g.scan (now e - 1) | _ -> ());
        g
    | _ ->
        timed_begin e;
        (match anch with
        | Some { base; a_at = Some (lo, hi); a_else; a_edge; _ } ->
            let theirs = (not send) && theirs_start l frame ~on_edge:(a_edge <> None) in
            if (not theirs) && now e > base + hi then
              violation "%s ~at: starts %d cycles after its window's end (the run before took too long)" (if send then "send" else "receive") (now e - base - hi);
            while now e < base + lo do
              tick e;
              cut_point e
            done;
            if theirs then e.first_by <- Some (base + hi, a_else)
        | _ -> ());
        let level =
          match l.tx, l.rx with
          | Some tx, _ when send -> (
              let tx = List.hd (wires tx) in
              match out_level e tx with High -> true | Low -> false | Released -> seen e tx)
          | _, Some rx -> seen e (List.hd (wires rx))
          | Some tx, None -> seen e (List.hd (wires tx))
          | None, None -> true
        in
        let level = level <> l.inverted in
        {
          gline = l;
          fresh = true;
          next = now e;
          scan = now e - 1;
          nrzi = level;
          last_read = true;
          c_seen = now e;
          r_seen = now e;
          resynced = false;
          dominant = false;
          hi = now e;
          tx_driven = false;
          mid = now e;
          on_edge = Option.bind anch (fun a -> a.a_edge);
          cst = 0;
        }
  in
  let s_start = now e in
  e.grid <- None;
  let p_bit, p_sample = line_lengths e l in
  let xf =
    {
      e;
      line = l;
      is_send = send;
      g;
      lost = false;
      nbits = 0;
      last_ours = false;
      gap = C.frame_start;
      seen_bit = false;
      won = won_of frame;
      p_bit;
      p_sample;
      k = List.fold_left (fun k p -> max k (List.length (wires p))) 1 (Option.to_list l.tx @ Option.to_list l.rx);
      lane_pos = 0;
      lane_got = [];
      lane_acc = [];
      lane_send = [];
      counted = false;
      viol = false;
      park = false;
    }
  in
  Option.iter (fun w -> write_dst e w (B.of_bool send)) xf.won;
  (match untils frame with
  | c :: _ ->
      load_stables e c;
      e.until <- Some (c, ref (cond e c))
  | [] -> ());
  let env = { br = false; regions = [] } in
  let outcome =
    try
      (match e.until with Some (_, prev) when !prev -> raise Until_end | _ -> ());
      (match hunt with
      | None -> ()
      | Some { pattern; within; else_ } ->
          let len = pattern.width in
          let pat = to_int (eval e pattern) in
          let mask = (1 lsl len) - 1 in
          let bound = Option.map (fun w -> to_int (eval e w)) within in
          if bound = Some 0 then raise (Event (else_, 0));
          let window = ref 0 and k = ref 0 and found = ref false in
          while not !found do
            let b = phys xf ~send:None ~read:true ~start:false in
            incr k;
            let b = if b then 1 else 0 in
            window :=
              if l.bit_order = Msb_first then ((!window lsl 1) lor b) land mask else (!window lsr 1) lor (b lsl (len - 1));
            if !k >= len && !window = pat then found := true
            else if Some !k = bound then raise (Event (else_, 0))
          done;
          xf.gap <- C.after_bit;
          xf.seen_bit <- true);
      walk xf env frame;
      `Normal
    with
    | Event (el, extra) -> `Event (el, extra)
    | Until_end -> `Until
  in
  e.first_by <- None;
  Option.iter (fun (m : Ir.anchor) -> Hashtbl.replace e.marks m.anc_id s_start; e.to_mark <- None) e.to_mark;
  (* a receive that ends before its stream ~count (~until during the
     ~hunt, an ~else_ before it) read no words: its count is 0 *)
  if (not send) && not xf.counted then
    List.iter (fun (c : Ir.expr) -> write_dst e c (B.zero c.width)) (counts frame);
  e.until <- None;
  (match outcome with `Normal | `Until -> if xf.lost then rewind e else commit_takes e | `Event _ -> rewind e);
  (* E: the last bit's read (none: S; ~until: the cycle it acts) *)
  if xf.nbits > 0 then (
    e.grid <- Some g;
    (* release tx and our clock at the change of the bit that would follow *)
    let our_clock = match l.timing with Clocked { clock; _ } -> Some clock | _ -> None in
    let pins = e.line_out in
    if pins <> [] then
      if xf.last_ours || our_clock <> None then (
        let due =
          match l.timing with
          | Period _ ->
              let off = if send then Chip.latency_in + Chip.latency_out else 0 in
              let c = g.next - off in
              fun t -> t >= c
          | Pulses _ | Symbols _ ->
              let c = g.next in
              fun t -> t >= c
          | Clocked { clock; sample; t_hold; idle; _ } ->
              (* our clock at the next bit's first edge (open drain: or
                 when someone else pulls it low first), tx at that bit's
                 change, t_hold later (isa.ml 5: Release); the end is the
                 later *)
              let c = g.next and hi = g.hi and h = cycles e t_hold in
              let od = clock.kind = Open_drain && sample = Rise in
              let first = ref None in
              fun t ->
                (match !first with
                | None when t >= c || (od && t > hi && not (seen_at e clock t)) ->
                    first := Some t;
                    if List.exists (fun ((p : Ir.pin), _) -> p.pin_id = clock.pin_id) e.line_out then issue e clock idle
                | _ -> ());
                (match !first with Some f -> t >= f + h | None -> false)
          | Clocked_by { clock; sample; t_hold; _ } ->
              let h = cycles e t_hold and from = g.scan in
              let change t =
                if sample = Both then seen_at e clock t <> seen_at e clock (t - 1) else edge e clock ~rise:(sample <> Rise) t
              in
              fun t -> t - h > from && change (t - h)
        in
        e.release <- Some (due, pins);
        e.rel_s2 <- (match l.timing with Clocked_by { release_at_edge; _ } -> not release_at_edge | _ -> false))
      else release_now e)
  else release_now e;
  if outcome = `Until then e.ec_base <- now e + 1;
  if xf.nbits = 0 then e.ec_base <- now e + 1;
  tick e;
  match outcome with
  | `Event (el, extra) ->
      run e extra ignore;
      exec_list e el
  | `Normal | `Until ->
      run e (if xf.seen_bit then xf.gap.work + xf.gap.words else 0) ignore;
      Next

(* ---------------- Transactions ---------------- *)

let rest_all e =
  List.iter (fun (p : Ir.pin) -> issue e p (Option.value (Hashtbl.find_opt e.rest p.pin_id) ~default:Released)) e.local

let run_transaction e (tr : Ir.transaction) () =
  e.ec_base <- now e;
  Hashtbl.reset e.marks;
  e.to_mark <- None;
  e.first_by <- None;
  e.stop_req <- false;
  let st =
    match exec_list e tr.body with
    | _ -> `Done
    | exception Fail_ k -> `Failed k
    | exception Cut Stop ->
        tick e;
        `Stopped
  in
  (* the end: once the transfer before releases *)
  let st = ref st in
  if !st <> `Stopped then s2_reached e;
  while e.release <> None && !st <> `Stopped do
    tick e;
    if e.stop_req then st := `Stopped
  done;
  e.pd <- [];
  e.line_out <- [];
  e.release <- None;
  e.sched <- [];
  e.grid <- None;
  e.until <- None;
  e.armed <- [];
  e.pending <- [];
  rewind e;
  rest_all e;
  e.status <- (match !st with `Done -> Done | `Failed k -> Failed k | `Stopped -> Stopped)

let resume e =
  match e.start_req, e.k with
  | Some tr, _ ->
      e.start_req <- None;
      Effect.Deep.match_with (run_transaction e tr) ()
        {
          retc = (fun () -> e.k <- None);
          exnc = (fun ex -> e.k <- None; raise ex);
          effc =
            (fun (type a) (eff : a Effect.t) ->
              match eff with
              | Tick -> Some (fun (k : (a, unit) Effect.Deep.continuation) -> e.k <- Some k)
              | _ -> None);
        }
  | None, Some k ->
      e.k <- None;
      Effect.Deep.continue k ()
  | None, None -> ()

let step t (levels : bool array) =
  if Array.length levels <> pins then invalid_arg "step: 24 pin levels";
  record t levels;
  Array.iter
    (fun e ->
      pre_cycle e;
      resume e;
      e.written_prev <- e.written_now;
      e.written_now <- [])
    t.engines;
  List.iter (fun (id, v) -> Hashtbl.replace t.shared id v) (List.rev t.shared_next);
  t.shared_next <- [];
  let o = compute_outputs t in
  t.now <- t.now + 1;
  t.cur <- o;
  Array.copy o

(* ---------------- Building ---------------- *)

(* Every expression, line and FIFO a process mentions. *)
let rec node_exprs (n : Ir.node) : Ir.expr list =
  let l = List.concat_map node_exprs in
  let time = function Ir.Cycles _ -> [] | Cycles_of (x, _) -> [ x ] in
  let line (ln : Ir.line) =
    match ln.timing with
    | Period { bit; _ } -> time bit
    | Clocked { t_low; t_high; _ } -> time t_low @ time t_high
    | _ -> []
  in
  match n with
  | Field { x; bits; into; _ } -> (x :: Option.to_list bits) @ Option.to_list into
  | Expect (c, el) -> c :: l el
  | Reserved c | Skip c -> [ c ]
  | Stream { words; until; count; else_; _ } ->
      Option.to_list words @ Option.to_list until @ Option.to_list count @ l (Option.value else_ ~default:[])
  | Crc { ok; over; _ } -> Option.to_list ok @ l over
  | Stuffed { over; else_; value; _ } -> Option.to_list value @ l over @ l (Option.value else_ ~default:[])
  | Chars { ok; over; else_; _ } -> Option.to_list ok @ l over @ l (Option.value else_ ~default:[])
  | By_receiver o -> l o
  | Monitored { over; else_ } -> l over @ l else_
  | Arbitration { won; over } -> won :: l over
  | Branch (c, a, b) -> (c :: l a) @ l b
  | Send (ln, f) -> line ln @ l f
  | Receive (ln, h, f) ->
      line ln @ l f
      @ (match h with Some { pattern; within; else_ } -> (pattern :: Option.to_list within) @ l else_ | None -> [])
  | Drive _ | Fail _ | Goto _ -> []
  | Assign (d, x) -> [ d; x ]
  | Hold t -> time t
  | Wait (c, t, el, e) -> (c :: Option.fold ~none:[] ~some:time t) @ Option.to_list el @ l e
  | Machine { states; on; _ } -> List.map fst on @ List.concat_map (fun (_, b) -> l b) states
  | Pop (_, d) -> [ d ]
  | Push (_, x) -> [ x ]
  | Raw { else_; _ } -> l (Option.value else_ ~default:[])
  | Sym { into; else_; _ } -> Option.to_list into @ l (Option.value else_ ~default:[])
  | Coded { over; else_ } -> l over @ l else_
  | Feed { acc; over } -> acc.reg :: l over
  | Acc_check { acc; ok; else_ } -> (acc.reg :: Option.to_list ok) @ l (Option.value else_ ~default:[])
  | Park c -> [ c ]
  | Timed { step; on_edge; at; else_; _ } -> Option.to_list on_edge @ (match at with Some (a, b) -> time a @ time b | None -> []) @ node_exprs step @ l else_
  | Peek (_, d, i) -> [ d; i ]
  | Commit _ -> []
  | Repeat { count; index; body } -> (count :: Option.to_list index) @ l body
  | Store (_, i, v) -> [ i; v ]

let rec sub_exprs (x : Ir.expr) =
  x
  ::
  (match x.e with
  | Op (_, l) | Concat l -> List.concat_map sub_exprs l
  | Mux (s, l) | Shift (s, l) -> List.concat_map sub_exprs (s :: l)
  | Select (a, _, _) -> sub_exprs a
  | Stable (c, t) -> sub_exprs c @ (match t with Cycles_of (y, _) -> sub_exprs y | Cycles _ -> [])
  | Has_data (_, w) | Has_room (_, w) -> sub_exprs w
  | Index (_, i) -> sub_exprs i
  | _ -> [])

(* What [l] finds in a node's parts: its ~else_ steps and its items both
   (a stream or a stuffed's ~else_ inside a monitored, ...). *)
let node_subs l (n : Ir.node) =
  (match n with
  | Expect (_, el) | Monitored { else_ = el; _ } -> l el
  | Stream { else_ = Some el; _ } | Stuffed { else_ = Some el; _ } | Chars { else_ = Some el; _ } -> l el
  | Raw { else_ = Some el; _ } | Sym { else_ = Some el; _ } | Coded { else_ = el; _ } -> l el
  | Send (_, f) -> l f
  | Receive (_, h, f) -> l f @ (match h with Some { else_; _ } -> l else_ | None -> [])
  | Wait (_, _, _, el) -> l el
  | Machine { states; _ } -> List.concat_map (fun (_, b) -> l b) states
  | Timed { step; else_; _ } -> l [ step ] @ l else_
  | Acc_check { else_ = Some el; _ } -> l el
  | Repeat { body; _ } -> l body
  | _ -> [])
  @ l (sub_items n)

let rec node_lines (n : Ir.node) =
  let l = List.concat_map node_lines in
  (match n with Send (ln, _) | Receive (ln, _, _) -> [ ln ] | _ -> [])
  @ node_subs l n

let rec node_chans (n : Ir.node) =
  let l = List.concat_map node_chans in
  (match n with
  | Pop (ch, _) | Push (ch, _) | Peek (ch, _, _) | Commit ch -> [ ch ]
  | Stream { ch; into; _ } -> ch :: Option.to_list into
  | _ -> [])
  @ node_subs l n

let make_engine chip (inst : Ir.instance) =
  let body = List.concat_map (fun (tr : Ir.transaction) -> tr.body) inst.process.transactions in
  let exprs = List.concat_map sub_exprs (List.concat_map node_exprs body) in
  let names = Hashtbl.create 16 in
  List.iter (fun (x : Ir.expr) -> match x.e with Reg (_, n, _) -> Hashtbl.replace names n x | _ -> ()) exprs;
  let stables =
    List.fold_left
      (fun acc (x : Ir.expr) ->
        match x.e with
        | Stable (c, len) when not (List.exists (fun s -> s.sx = x) acc) ->
            let flags =
              List.filter_map
                (fun (y : Ir.expr) -> match y.e with Reg (_, _, id) when y.width = 1 -> Some id | _ -> None)
                (sub_exprs c)
            in
            acc @ [ { sx = x; input = c; len; sl = (match len with Cycles k -> k | _ -> 0); cnt = 0; flags } ]
        | _ -> acc)
      []
      (List.concat_map (fun x -> List.rev (stables_in x)) exprs)
  in
  (* inner first: a stable's input may watch another *)
  let stables = List.stable_sort (fun a b -> compare (List.length (stables_in a.input)) (List.length (stables_in b.input))) stables in
  let lines = List.concat_map node_lines body in
  let phys = Hashtbl.create 8 in
  List.iter (fun ((p : Ir.pin), x) -> Hashtbl.replace phys p.pin_id (index x)) inst.pins;
  let local = List.map fst inst.pins in
  let rest = Hashtbl.create 8 in
  List.iter
    (fun (p : Ir.pin) ->
      let as_tx =
        List.find_map
          (fun (l : Ir.line) ->
            match l.tx with
            | Some q when List.exists (fun (w : Ir.pin) -> w.pin_id = p.pin_id) (wires q) -> Some (wire_level l l.idle)
            | _ -> None)
          lines
      in
      let as_clock =
        List.find_map
          (fun (l : Ir.line) ->
            match l.timing with Clocked { clock; idle; _ } when clock.pin_id = p.pin_id -> Some idle | _ -> None)
          lines
      in
      let as_de = List.exists (fun (l : Ir.line) -> match l.de with Some d -> d.pin_id = p.pin_id | None -> false) lines in
      let lv =
        match as_tx, as_clock with
        | _ when as_de -> Ir.Low
        | Some l, _ -> l
        | None, Some l -> if p.kind = Open_drain then Ir.Released else l
        | None, None -> if p.kind = Output then Ir.Low else Ir.Released
      in
      Hashtbl.replace rest p.pin_id lv)
    local;
  let e =
    {
      chip;
      inst;
      regs = Hashtbl.create 16;
      names;
      fifos = Hashtbl.create 4;
      fifo_names = Hashtbl.create 4;
      tables = Hashtbl.create 4;
      table_names = Hashtbl.create 4;
      phys;
      local;
      out = Hashtbl.create 8;
      rest;
      stables;
      status = Idle;
      start_req = None;
      stop_req = false;
      k = None;
      pd = [];
      armed = [];
      pending = [];
      ec_base = 0;
      written_now = [];
      written_prev = [];
      line_out = [];
      release = None;
      rel_s2 = false;
      sched = [];
      grid = None;
      takes = [];
      until = None;
      marks = Hashtbl.create 4;
      to_mark = None;
      first_by = None;
      gaps =
        List.filter_map
          (fun ((p : Ir.pin), _) -> match (p.min_gap, p.kind) with Some g, (Input | Open_drain | Inout) -> Some (p.pin_id, g, ref min_int) | _ -> None)
          inst.pins;
    }
  in
  List.iter (fun ch -> ignore (fifo e ch)) (List.concat_map node_chans body);
  (* tables and arrays: read in expressions, stored by steps *)
  let rec node_tables (n : Ir.node) =
    (match n with Store (t, _, _) -> [ t ] | _ -> [])
    @ List.concat_map (fun n -> node_tables n) (match n with
      | Repeat { body; _ } -> body
      | Branch (_, a, b) -> a @ b
      | Machine { states; _ } -> List.concat_map snd states
      | Wait (_, _, _, el) | Expect (_, el) -> el
      | _ -> [])
  in
  List.iter (fun t -> ignore (table e t)) (List.concat_map node_tables body);
  List.iter (fun (x : Ir.expr) -> match x.e with Index (t, _) -> ignore (table e t) | _ -> ()) exprs;
  rest_all e;
  e

(* JS_ASIC_JITTER=seed:extra, when [create] has no ~jitter *)
let env_jitter () =
  match Sys.getenv_opt "JS_ASIC_JITTER" with
  | None | Some "" -> None
  | Some v -> (
      match String.split_on_char ':' v with
      | [ a; b ] -> (try Some (int_of_string a, int_of_string b) with _ -> invalid_arg ("JS_ASIC_JITTER=" ^ v ^ ": seed:extra"))
      | _ -> invalid_arg ("JS_ASIC_JITTER=" ^ v ^ ": seed:extra"))

let create ?jitter (prog : Ir.program) =
  let jitter = match jitter with Some j -> Some j | None -> env_jitter () in
  let jitter = Option.map (fun (seed, x) -> (Random.State.make [| seed |], x)) jitter in
  let t = { prog; engines = [||]; now = 0; hist = Bytes.make (3 * ring) '\000'; hist_len = 0; cur = [||]; conflicts = Array.make pins false; drv = Array.make pins []; jitter;
            shared = Hashtbl.create 4; shared_next = [] } in
  t.engines <- Array.of_list (List.map (make_engine t) prog.instances);
  t.drv <- Array.init pins (find_drivers t);
  t.cur <- compute_outputs t;
  t

(* ---------------- Host ---------------- *)

(* Proto names a process placed twice name#1, name#2 in the IR. *)
let engine t name =
  match List.find_opt (fun e -> e.inst.i_name = name) (Array.to_list t.engines) with
  | Some e -> e
  | None -> invalid_arg ("no instance " ^ name)

let start t inst name =
  let e = engine t inst in
  if e.status = Busy then invalid_arg (inst ^ ": busy");
  match List.find_opt (fun (tr : Ir.transaction) -> tr.t_name = name) e.inst.process.transactions with
  | Some tr ->
      e.start_req <- Some tr;
      e.status <- Busy
  | None -> invalid_arg ("no transaction " ^ name)

let stop t inst = let e = engine t inst in if e.status = Busy then e.stop_req <- true
let status t inst = (engine t inst).status

let reg t inst name =
  let e = engine t inst in
  match Hashtbl.find_opt e.names name with Some x -> (e, x) | None -> invalid_arg ("no register " ^ name)

let write t inst name v =
  let e, x = reg t inst name in
  (match x.e with Reg (Param, _, _) -> () | _ -> invalid_arg (name ^ ": not a param"));
  if e.status = Busy then invalid_arg (inst ^ ": params are written while idle");
  if B.width v <> x.width then invalid_arg (Printf.sprintf "%s: %d bits, not %d" name (B.width v) x.width);
  match x.e with Reg (_, _, id) -> Hashtbl.replace e.regs id v | _ -> ()

let read t inst name =
  let e, x = reg t inst name in
  match x.e with Reg (Shared, _, id) -> shared_get e id x.width | Reg (_, _, id) -> get_reg e id x.width | _ -> assert false

let elt_table t inst name =
  let e = engine t inst in
  match Hashtbl.find_opt e.table_names name with Some tb -> (e, tb) | None -> invalid_arg ("no table or array " ^ name)

let write_elt t inst name i v =
  let e, tb = elt_table t inst name in
  if tb.tkind <> `Param then invalid_arg (name ^ ": not a host array (array ~host:true)");
  if e.status = Busy then invalid_arg (inst ^ ": host arrays are written while idle");
  if B.width v <> tb.elt then invalid_arg (Printf.sprintf "%s: %d bits, not %d" name (B.width v) tb.elt);
  if i < 0 || i >= tb.len then invalid_arg (Printf.sprintf "%s: element %d of %d" name i tb.len);
  (table e tb).(i) <- v

let read_elt t inst name i =
  let e, tb = elt_table t inst name in
  if i < 0 || i >= tb.len then invalid_arg (Printf.sprintf "%s: element %d of %d" name i tb.len);
  (table e tb).(i)

let chan t inst name =
  let e = engine t inst in
  match Hashtbl.find_opt e.fifo_names name with Some f -> f | None -> invalid_arg ("no FIFO " ^ name)

let push t inst name v =
  let f = chan t inst name in
  if f.ch.to_host then invalid_arg (name ^ ": a to_host FIFO");
  if B.width v <> f.ch.chan_width then invalid_arg (name ^ ": width");
  if Queue.length f.q < f.ch.chan_depth then (Queue.push v f.q; true) else false

let pop t inst name =
  let f = chan t inst name in
  if not f.ch.to_host then invalid_arg (name ^ ": a from_host FIFO");
  Queue.take_opt f.q

let level t inst name = Queue.length (chan t inst name).q
let fifo_flags t inst name = let f = chan t inst name in (f.ovf, f.unf)
let clear_fifo_flags t inst name = let f = chan t inst name in f.ovf <- false; f.unf <- false
let conflict t x = t.conflicts.(index x)
let clear_conflict t x = t.conflicts.(index x) <- false
