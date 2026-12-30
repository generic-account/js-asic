(* The schedule check of lowered core code (from the study's
   docs/studies/dsl-core-src/ctime.ml): the fewest slots at which the
   real machine meets every slack the core's zero-time semantics leaves
   (core.ml, Window). It explores the program's paths (both ways at every
   branch and two-source WAIT), op by op with the issue rule
   (hw/pkg/issue_rule.ml: [separation] and the thread's slots, [Track];
   each op's facts Bisa.issue_facts: the one issue model) against each
   port's timeline (the tport contract: pipe 4, an item accepted 2 cycles
   before its start, a result readable [sync] after its last read; the
   figures of hw/pkg/pkg.ml), keeping two clocks:
   - [lnow], the logical time: the cycle the last blocking op's event
     happened (the semantics' now);
   - [t], the cycle the thread issues its newest op.
   Obligations, each from the semantics:
   - a Put whose predecessor has not ended at lnow continues its grid:
     it must be accepted 2 cycles before that end (else a miss; on a
     clock we drive with [pause], a pause);
   - a Get takes the result deposited at or after lnow: it must issue
     before the next deposit (overrun);
   - an Abort drops a read's untaken result: it must act before the
     deposit that would overrun it (the reference aborts at lnow, in zero
     time; a repeating read deposits on its grid until the Abort lands);
   - an external event (a pin, a cond entry, a channel) is taken to
     come at lnow: the worst case for an item's lateness, NOT for an
     Abort or Get of a repeating read still running (a later event
     leaves less time before its next deposit): a program that ends such
     a read on an external event races it (W7d, usb_ls); stop the read
     at a port-timed point, or end it by [until].
   States are memoised at every pc, times relative to t (capped), so
   loops end when they repeat. A shared subroutine (CALL / RET, one
   level: the LR) is followed inline, its return pc in the state. *)
module B = Js_asic.Bisa
module Tr = Chip_pkg.Issue_rule.Track
module L = Core_lower

let pipe = Chip_pkg.Pkg.port_pipe
let accept = Chip_pkg.Pkg.port_accept
let sync = Chip_pkg.Pkg.port_sync
let inf = max_int / 4

type it = { start : int; fin : int; n : int; read : bool; rep : bool; last : bool; mutable dep : int (* next deposit; inf: none *) }
type port = { ti : L.pinfo option; items : it list }

type st = {
  pc : int;
  t : int;
  iss : Tr.t;
  lr : int option; (* inside a subroutine: the pc RET goes to *)
  lnow : int;
  ports : (int * port) list;
  tT : int option;
  at : (int * int option) list; (* port -> the T its next item starts at *)
  trail : int list; (* the last jump targets, for reports *)
  kv : (int * int) list; (* registers of known value (loop counters: [counted]) *)
  tv : (int * (int * int)) list; (* registers (r) and page words (1000 + off) holding a cycle (TIME, then +- constants): an At's T; with the constants added since the TIME *)
}

let copy_iss = Tr.copy
let facts = B.issue_facts

exception Miss of string

(* the stamps' reach (tv_step): the most constants a path adds to a TIME *)
let tv_reach = ref 0 and tv_seen = ref 0

let get_port s p = match List.assoc_opt p s.ports with Some x -> x | None -> { ti = None; items = [] }
let set_port s p x = { s with ports = (p, x) :: List.remove_assoc p s.ports }
let pt (x : port) = match x.ti with Some ti -> ti | None -> { L.p = 0; p_top = 40; sample = 20; ours_clock = false; pause = false; free = false }

let cap v = if v >= inf then inf else max (-100000) (min 100000 v)

let key s =
  let rel v = if v >= inf then inf else cap (v - s.t) in
  let ports =
    List.sort compare
      (List.map
         (fun (p, x) ->
           (p, (match x.ti with Some ti -> ti.p_top | None -> 0),
            List.map (fun i -> ((if i.rep then rel i.start else max (-1) (rel i.start)), rel i.fin, i.n, i.read, i.rep, i.last, rel i.dep)) x.items))
         s.ports)
  in
  (s.pc, rel s.lnow, ports, Option.map (fun v -> max (-1) (rel v)) s.tT, List.sort compare (List.map (fun (p, v) -> (p, Option.map rel v)) s.at),
   (s.iss.base - s.t) mod (max 1 s.iss.g), List.map (fun (u, f) -> (u - s.t, f)) s.iss.last, s.lr, s.kv, List.map (fun (l, (v, _)) -> (l, rel v, 0)) s.tv)

(* drop items that ended and hold no result *)
let prune s =
  let lo = min s.lnow s.t in
  (* a repeating word's start matters only modulo its repetition: move it up to the present one *)
  let norm x i =
    let np = i.n * (pt x).p_top in
    let i = if i.rep && i.fin >= inf && np > 0 && i.start < lo - np then { i with start = i.start + ((lo - i.start) / np - 1) * np } else i in
    (* a repeating read's result deposited before lnow and not taken: the
       reference's Get takes it at lnow too (an overrun both have), and the
       deposit the target must not miss is the grid's first after lnow: the
       same with the old deposit moved up the grid to just below lnow *)
    if i.rep && i.read && i.fin >= inf && np > 0 && i.dep < inf && i.dep < s.lnow then { i with dep = i.dep + ((s.lnow - i.dep) / np * np) } else i
  in
  (* an item that ended before the thread's present cycle t holds nothing
     for later Puts when it is [last] (a Put after it starts afresh) or an
     item follows it: drop it too, else a loop whose only waits are
     external (lnow stays put) keeps every item it ever put *)
  let keep l =
    let n = List.length l in
    List.filteri
      (fun k i -> (i.read && i.dep < inf) || (i.fin > lo && not (i.fin <= s.t && (i.last || k < n - 1)))) l
  in
  (* an item that ended well before both clocks (kept for its result): its
     times are only compared with later ones, so they act as any time below
     [m] does *)
  let m = lo - pipe - 1 in
  let old i = if i.fin < m && i.start < m && (i.dep >= inf || i.dep < m) then { i with start = m; fin = m; dep = (if i.dep >= inf then inf else m) } else i in
  let s = { s with ports = List.map (fun (p, x) -> (p, { x with items = List.map (fun i -> old (norm x i)) (keep x.items) })) s.ports } in
  (* lnow is only compared with the items' times, the thread's t and T
     (each >= [floor]): below them every value of it acts the same, so it
     is raised to just below them (else a loop whose only waits are a full
     queue's moves t on and keeps an old lnow: its states never repeat) *)
  let floor =
    List.fold_left
      (fun m (_, x) -> List.fold_left (fun m i -> min m (min i.start (min i.fin i.dep))) m x.items)
      (match s.tT with Some v -> min s.t v | None -> s.t) s.ports
  in
  (* a stamp's time further in the past than any constant a path adds to
     one ([tv_reach], the run's fixpoint) acts as any older one: past
     for a deadline, too late for an At *)
  let s = { s with tv = List.map (fun (l, (v, a)) -> (l, (max v (s.t - !tv_reach - 8), a))) s.tv } in
  if s.lnow < floor - 1 then { s with lnow = floor - 1 } else s

(* the end of an item's present repetition after time v *)
let rep_end (x : port) i v = let np = i.n * (pt x).p_top in if v < i.start then i.start + np else i.start + ((v - i.start) / np + 1) * np

(* Loop counters: the registers an immediate branch or DBNZ tests (r2..r7)
   are followed while their values are known (LDI, then ALU ops with an
   immediate, 0..[kv_max]), so a counted loop's branches go the one way its
   count says (a byte's work after every 8th bit, not after any bit) *)
let kv_max = 64

let counted (pg : L.program) =
  Array.fold_left (fun a o -> match o with B.Bi { ra; _ } | B.Dbnz { ra; _ } when ra >= 2 && not (List.mem ra a) -> ra :: a | _ -> a) [] pg.ops

let kv_step cnt kv (op : B.op) =
  let get r = List.assoc_opt r kv in
  let v' = match op with
    | B.Ldi { imm; _ } -> Some imm
    | B.Alu { f; ra; b = I n; _ } -> (
        match (get ra, f) with
        | Some x, B.ADD -> Some ((x + n) land 0xFFFF) | Some x, SUB -> Some ((x - n) land 0xFFFF)
        | Some x, AND -> Some (x land n) | Some x, OR -> Some (x lor n) | Some x, XOR -> Some (x lxor n)
        | Some x, SHL -> Some ((x lsl n) land 0xFFFF) | Some x, SHR -> Some (x lsr n) | _ -> None)
    | B.Alu { f = MOV; ra; _ } -> get ra
    | B.Dbnz { ra; _ } -> Option.map (fun x -> (x - 1) land 0xFFFF) (get ra)
    | _ -> None
  in
  let w = (B.effects op).w in
  List.fold_left
    (fun kv w -> if not (List.mem w cnt) then kv else let kv = List.remove_assoc w kv in match v' with Some v when v <= kv_max -> (w, v) :: kv | _ -> kv)
    kv w
  |> List.sort compare

(* a branch's way when its register is known: Some true taken *)
let kv_branch kv (op : B.op) =
  match op with
  | B.Bi { kind; ra; imm; _ } -> Option.map (fun x -> match kind with Beq -> x = imm | Bne -> x <> imm | Bltu -> x < imm) (List.assoc_opt ra kv)
  | B.Dbnz { ra; _ } -> Option.map (fun x -> (x - 1) land 0xFFFF <> 0) (List.assoc_opt ra kv)
  | _ -> None

(* a handler's entry (its event at its cycle 0, the convention: an
   external event at lnow): the ports' items are gone (a handler aborts
   them) except a repeating read still running: it goes on depositing on
   its grid, the worst phase a deposit at the event, not taken (the
   preempted Get is cut off; its result stays) *)
let in_flight (x : port) i =
  if i.rep && i.read && i.fin >= inf then
    let ti = pt x in
    let start = -(((i.n - 1) * ti.p_top) + ti.sample) in
    Some { i with start; dep = 0 }
  else None

(* A Stamp (TIME) and the times computed from it (ADD / SUB of a
   constant, moves, spills to page words), so an [At] from a stamp is
   checked against its T (the window: 5 cycles ahead at least) and a
   deadline from one resumes at it. TIME reads the cycle it issues in (as
   ADDT now+ does here) *)
let tv_step s (op : B.op) =
  let get l = List.assoc_opt l s.tv in
  let add n = Option.map (fun (v, a) -> let a = min 4200 (a + abs n) in if a > !tv_seen then tv_seen := a; (v + n, a)) in
  let set l v tv = let tv = List.remove_assoc l tv in match v with Some v -> (l, v) :: tv | None -> tv in
  let v', dst =
    match op with
    | B.Time { rd } -> (Some (s.t, 0), Some rd)
    | B.Alu { f = ADD; rd; ra; b = I n; _ } -> (add n (get ra), Some rd)
    | B.Alu { f = SUB; rd; ra; b = I n; _ } -> (add (-n) (get ra), Some rd)
    | B.Alu { f = MOV; rd; ra; _ } -> (get ra, Some rd)
    | B.Ld { rd; off } -> (get (1000 + off), Some rd)
    | B.St { rd; off } -> (get rd, Some (1000 + off))
    | _ -> (None, None)
  in
  let tv = match dst with Some l -> set l v' s.tv | None -> s.tv in
  (* every other register this op writes loses its time *)
  List.fold_left (fun tv w -> if Some w = dst then tv else List.remove_assoc w tv) tv (B.effects op).w |> List.sort compare

type result = { ok : bool; why : string; pauses : int; states : int }

let run1 (pg : L.program) k ~roots =
  let cnt = counted pg in
  let trace = Sys.getenv_opt "CT_TRACE" = Some (string_of_int k) in
  let seen = Hashtbl.create 4096 in
  let pauses = ref 0 and states = ref 0 and handlers = ref [] and armed = Hashtbl.create 16 in
  let n = Array.length pg.ops in
  let rec go s =
    if s.pc < 0 || s.pc >= n then ()
    else
      let s = prune s in
      let kk = key s in
      if Hashtbl.mem seen kk then ()
      else (
        Hashtbl.add seen kk ();
        incr states;
        if !states > (match Sys.getenv_opt "CT_BUDGET" with Some v -> int_of_string v | None -> 50_000) then (
          if Sys.getenv_opt "CT_DEBUG" <> None then (
            let h = Hashtbl.create 64 in
            Hashtbl.iter (fun (pc, _, _, _, _, _, _, _, _, _) () -> Hashtbl.replace h pc (1 + try Hashtbl.find h pc with Not_found -> 0)) seen;
            let l = List.sort (fun (_, a) (_, b) -> compare b a) (Hashtbl.fold (fun k v a -> (k, v) :: a) h []) in
            List.iteri (fun i (pc, n) -> if i < 8 then Printf.eprintf "pc %d: %d states\n" pc n) l;
            let pcs = List.filter (fun (k, _) -> k = fst (List.hd l)) [] in ignore pcs;
            let shown = ref 0 in
            Hashtbl.iter (fun ((pc, ln, ports, tt, at, ib, il, lr, kvv, tvv) as _k) () -> if pc = fst (List.hd l) && !shown < 12 then (incr shown; Printf.eprintf "  kv %s tv %s\n" (String.concat "," (List.map (fun (a, b) -> Printf.sprintf "%d=%d" a b) kvv)) (String.concat "," (List.map (fun (a, b, c) -> Printf.sprintf "%d=%d+%d" a b c) tvv)); Printf.eprintf "  lnow %d T %s at %d iss %d/%s lr %s items %s\n" ln (match tt with Some v -> string_of_int v | None -> "-") (List.length at) ib (String.concat "," (List.map (fun (u, _) -> string_of_int u) il)) (match lr with Some r -> string_of_int r | None -> "-") (String.concat ";" (List.map (fun (p, _, its) -> Printf.sprintf "p%d:%s" p (String.concat "," (List.map (fun (a, b, _, _, _, _, d) -> Printf.sprintf "(%d,%d,%d)" a b d) its))) ports)))) seen);
          raise (Miss "state budget"));
        try step s with Miss m when not (String.contains m '<') -> raise (Miss (m ^ " via <" ^ String.concat " " (List.map string_of_int s.trail))))
  and issue s op =
    let iss = copy_iss s.iss in
    let t = Tr.issue iss (facts op) in
    { s with t; iss }
  and wait_until s v = if v > s.t then (let iss = copy_iss s.iss in Tr.wait iss v; { s with t = v; iss }) else s
  and next s = go { s with pc = s.pc + 1 }
  and at_pc s pc = go { s with pc; trail = (if List.length s.trail > 12 then List.filteri (fun i _ -> i < 12) (pc :: s.trail) else pc :: s.trail) }
  and step s0 =
    let op = pg.ops.(s0.pc) and m = pg.meta.(s0.pc) in
    let s = issue s0 op in
    let way = kv_branch s.kv op in
    let tv0 = s.tv in
    let s = { s with kv = kv_step cnt s.kv op; tv = tv_step s op } in
    if trace then Printf.eprintf "  pc %d t %d lnow %d %s\n" s.pc s.t s.lnow (B.show op);
    match op with
    | B.Out { p; _ } -> next (put s p m)
    | B.Drv { p; _ } -> next (put s p m)
    | B.At { p } -> next { s with at = (p, s.tT) :: List.remove_assoc p s.at }
    | B.In { p; _ } -> next (get s p)
    | B.Pabort { p } when p < 24 -> abort_ok s p; next (set_port s p { (get_port s p) with items = [] })
    | B.Pcfg { p; _ } when p < 24 -> (
        let x = get_port s p in
        let fin = List.fold_left (fun a i -> max a i.fin) min_int x.items in
        if fin >= inf then raise (Miss (Printf.sprintf "pc %d: a Config while port %d repeats" s.pc p));
        let s = if fin > min_int then wait_until { s with lnow = max s.lnow fin } (fin - pipe) else s in
        match m with L.Mcfg (_, ti) -> next (set_port s p { x with ti = Some ti }) | _ -> next s)
    (* T from a stamp (SETT): an At's time and a deadline's *)
    | B.Addt { b = I d; base = 1 } -> next { s with tT = Some (s.t + d) }
    | B.Addt { b = I d; base = 0 } -> next { s with tT = Option.map (fun v -> v + d) s.tT }
    | B.Sett { ra } -> next { s with tT = Option.map fst (List.assoc_opt ra tv0) }
    | B.Addt _ -> next { s with tT = None }
    | B.Wait { src0; src1; target } ->
        let when_ src =
          match B.decode_src src with
          | S_never | S_free -> None
          | S_t -> Some (match s.tT with Some v -> v | None -> max s.lnow s.t + 100000)
          | S_txr p -> Some (match List.filter (fun i -> i.start > s.t) (get_port s p).items with i :: _ -> i.start | [] -> s.lnow)
          | S_rxv p -> Some (match List.filter (fun i -> i.read && i.dep < inf) (get_port s p).items with i :: _ -> max s.lnow i.dep | [] -> max s.lnow s.t + 100000)
          | _ -> Some s.lnow (* outside: at once, the worst case *)
        in
        (* T is used by this WAIT only (the lowering sets it again before
           each deadline, or moves it on with ADDT T+): forgotten after it,
           else a loop through a WAIT without a deadline keeps an old T and
           its states never repeat *)
        (* resumed by its other source at e, a result port this WAIT
           also waits on held no result then (an event wins in its
           cycle): its next deposit is after e *)
        let rxv src = match B.decode_src src with S_rxv p -> Some p | _ -> None in
        let none_by e other s =
          match rxv other with
          | Some p when other <> B.src_none ->
              let x = get_port s p in
              (* a repeating word's grid moves with it (start: dep less its reads, as put_t lays them) *)
              let ti = pt x in
              let mv i = if i.read && i.dep < inf && i.dep <= e then { i with dep = e + 1; start = (if i.rep then e + 1 - ((i.n - 1) * ti.p_top) - ti.sample else i.start) } else i in
              set_port s p { x with items = List.map mv x.items }
          | _ -> s
        in
        let resume ev other pc =
          match ev with None -> () | Some e -> let s = if rxv other <> None then none_by e other s else s in at_pc (wait_until { s with lnow = max s.lnow e; tT = None } (max e (s.t))) pc
        in
        resume (when_ src0) src1 (s.pc + 1);
        if src1 <> B.src_none then resume (when_ src1) src0 target
    (* a channel op may block: it ends no earlier than it issues *)
    | B.Pop _ | B.Push _ -> next { s with lnow = max s.lnow s.t }
    | B.Cin _ -> next s
    | B.B { cc = Always; target } | B.Jmp { target } -> at_pc s target
    | B.B { target; _ } | B.Bi { target; _ } | B.Dbnz { target; _ } -> (
        match way with Some true -> at_pc s target | Some false -> next s | None -> next s; at_pc s target)
    | B.On { target; _ } ->
        (* the handler runs from an arbitrary cycle with the ports as configured here, idle (handlers Abort first) *)
        (* one root per handler (its first arming's port timings) *)
        if not (Hashtbl.mem armed target) then (
          Hashtbl.replace armed target ();
          handlers := { s with pc = target; lr = None; kv = []; tv = []; ports = List.map (fun (p, x) -> (p, { x with items = List.filter_map (in_flight x) x.items })) s.ports; at = [] } :: !handlers);
        next s
    | B.Done | B.Fail _ -> ()
    | B.Call { target } ->
        if s.lr <> None then raise (Miss (Printf.sprintf "pc %d: a CALL inside a subroutine (one LR)" s.pc));
        at_pc { s with lr = Some (s.pc + 1) } target
    | B.Ret -> (match s.lr with Some r -> at_pc { s with lr = None } r | None -> raise (Miss (Printf.sprintf "pc %d: a RET outside a subroutine" s.pc)))
    | _ -> next s
  (* the oldest untaken result's overrun: the deposit after it (a
     repeating read's next on its grid, else the next read item's) *)
  and overrun_at (x : port) i rest = if i.rep && i.fin >= inf then i.dep + (i.n * (pt x).p_top) else match rest with j :: _ -> j.dep | [] -> inf
  and abort_ok s p =
    let x = get_port s p in
    if not (pt x).free then
      match List.filter (fun i -> i.read && i.dep < inf) x.items with
      | [] -> ()
      | i :: rest ->
          let d2 = overrun_at x i rest in
          (* d2 <= lnow: the reference has the overrun too *)
          if d2 < inf && d2 > s.lnow && s.t + pipe > d2 + 1 then
            raise (Miss (Printf.sprintf "pc %d: an Abort of port %d lands %d cycles after its read overruns" s.pc p (s.t + pipe - d2 - 1)))
  and put s p m = if (pt (get_port s p)).free then { s with at = List.remove_assoc p s.at } else put_t s p m
  and put_t s p m =
    let x = get_port s p in
    let ti = pt x in
    let w = s.t + pipe in
    (* the port holds one running and one queued item: wait for the queued one to start *)
    let s, w =
      match List.filter (fun i -> i.start > w && i.fin > w) x.items with
      | [] -> (s, w)
      | q ->
          let st = List.fold_left (fun a i -> max a i.start) 0 q in
          let s = wait_until { s with lnow = max s.lnow st } (st + 1 - pipe) in
          (s, s.t + pipe)
    in
    let dur, n, read, rep, last =
      match m with
      | L.Mword { n; read; rep; last } -> ((if rep then inf else n * ti.p_top), n, read, rep, last)
      | L.Mseg 0 -> (1, 0, false, false, true)
      | L.Mseg c -> (c, 0, false, false, false)
      | _ -> (ti.p_top, 1, false, false, false)
    in
    (* the semantics: the item before, if it has not ended at lnow, is continued *)
    let live = List.filter (fun i -> i.fin > s.lnow) x.items in
    let prev = match List.rev live with i :: _ -> Some i | [] -> None in
    let start =
      match prev with
      | Some i when not i.last || i.rep ->
          let e = if i.rep then rep_end x i (max s.lnow (w + accept)) else i.fin in
          if w > e - accept then (
            if ti.ours_clock && ti.pause then (incr pauses; w + accept)
            else raise (Miss (Printf.sprintf "pc %d: port %d's item is %d cycles late" s.pc p (w - (e - accept)))))
          else e
      | Some i -> max i.fin (w + accept)
      | None -> (
          match List.assoc_opt p s.at with
          | Some (Some tt) -> if tt - w < 5 then raise (Miss (Printf.sprintf "pc %d: AT on port %d %d cycles too late" s.pc p (5 - (tt - w)))) else tt
          | _ -> max (w + accept) (List.fold_left (fun a i -> max a i.fin) 0 x.items))
    in
    let items = List.map (fun i -> if i.rep && i.fin >= inf then { i with fin = start } else i) x.items in
    let dep = if read then start + ((n - 1) * ti.p_top) + ti.sample else inf in
    let it = { start; fin = (if dur >= inf then inf else start + dur); n; read; rep; last; dep } in
    let s = { s with at = List.remove_assoc p s.at } in
    set_port s p { x with items = items @ [ it ] }
  and get s p = if (pt (get_port s p)).free then { s with lnow = max s.lnow s.t } else get_t s p
  and get_t s p =
    let x = get_port s p in
    let ti = pt x in
    match List.filter (fun i -> i.read && i.dep < inf) x.items with
    | [] -> raise (Miss (Printf.sprintf "pc %d: a Get on port %d with no read item" s.pc p))
    | i :: rest ->
        let dep = i.dep in
        let s = wait_until { s with lnow = max s.lnow dep } (dep + sync) in
        let d2 = overrun_at x i rest in
        if d2 < inf && s.t + pipe > d2 + 1 then raise (Miss (Printf.sprintf "pc %d: port %d overruns by %d cycles" s.pc p (s.t + pipe - d2 - 1)));
        let items =
          List.map (fun j -> if j == i then { j with dep = (if j.rep && j.fin >= inf then dep + (j.n * ti.p_top) else inf) } else j) x.items
        in
        set_port s p { x with items }
  in
  try
    List.iter
      (fun pc -> go { pc; t = 0; iss = Tr.start k; lr = None; kv = []; lnow = 0; ports = []; tT = None; at = []; trail = []; tv = [] })
      roots;
    while !handlers <> [] do
      let h = !handlers in
      handlers := [];
      List.iter (fun s -> go { s with t = 0; lnow = 0; iss = Tr.start k; tT = None }) h
    done;
    { ok = true; why = ""; pauses = !pauses; states = !states }
  with Miss why -> { ok = false; why; pauses = !pauses; states = !states }

(* to the fixpoint of [tv_reach]: the most a path adds to a stamp *)
let run pg k ~roots =
  tv_reach := 0;
  let rec go () =
    tv_seen := 0;
    let r = run1 pg k ~roots in
    if !tv_seen > !tv_reach && !tv_reach < 4200 then (tv_reach := min 4200 !tv_seen; go ()) else r
  in
  go ()

(* the ON handlers and the transactions' entries *)
let roots (pg : L.program) = List.sort_uniq compare (List.map snd pg.entries)

let slots pg =
  let rs = roots pg in
  let rec first k =
    if k > 8 then (None, run pg 8 ~roots:rs)
    else
      let r = run pg k ~roots:rs in
      if Sys.getenv_opt "CT_WHY" <> None then Printf.eprintf "  k=%d: %s\n" k (if r.ok then "ok" else r.why);
      if r.ok then (Some k, r) else first (k + 1)
  in
  first (match Sys.getenv_opt "CT_K" with Some v -> int_of_string v | None -> 1)
