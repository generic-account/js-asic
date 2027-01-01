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
     before the next deposit (overrun), and its IN take within
     Core.Window.take (Pkg.take_lag) of the reference's, a deposit before
     lnow at any phase;
   - an Abort drops a read's untaken result: where an ON is armed on the
     port's flag event, it must act before the deposit that would overrun
     it (the reference aborts at lnow, in zero time; a repeating read
     deposits on its grid until the Abort lands); else the overrun is
     unseen (dropped with the result, its flag cleared by the PSTAT);
   - an Abort cutting an item that drives the pin lands in
     Core.Window.abort of lnow: the longest such lag is the image's
     (result [abort]), at most Pkg.take_lag;
   - an At's T (from a Stamp and constants, followed through registers
     and page words: [tv_step]) is in Core.Window.at (Pkg.at_min ..
     at_max) of the AT's write, and the item after it is queued by T;
   - a run-time length (a Seg's, a Word's n) is its range (Core_lower.range:
     its registers' widths, its constants; a Seg's 1..4095, the port's
     count): the item's end is open by the range ([sp]); the next item
     is held to the earliest end, and a wait on an open time is tried at
     each point that matters ([settle]);
   - an external event (a pin, a cond entry, a channel) is taken to
     come at lnow. This is NOT the worst case for an Abort or Get of a
     repeating read still running (a later event leaves less time before
     its next deposit): a program that ends such a read on an external
     event races it (W7d, usb_ls); stop the read at a port-timed point,
     or end it by [until]. Nor, likewise, for an item another port must
     continue whose end comes after lnow: an event just before it leaves
     the reference in time and the chip, its lag behind, late. Both are
     the semantics' zero-time response to an event the program cannot
     bound; the check does not refuse them (it would refuse every stream
     kept across an external wait).
   Paths (the rule, and why it is sound): every branch is followed both
   ways, except one on a register whose value the check knows (loop
   counters: LDI, then ALU ops with an immediate: [kv]), which goes the
   one way that value takes; a two-source WAIT both ways. So the paths
   explored are a superset of the program's (a value-dependent path that
   cannot happen is checked too, and may cost slots or a refusal: W7e's
   fb boards are written so no such path exists), and an obligation met
   on every explored path is met on every real one. States are memoised
   at every pc, times relative to t (capped), so loops end when they
   repeat; two states merge only when equal (the key holds every time an
   obligation reads), so the memo loses no path. A shared subroutine
   (CALL / RET, one level: the LR) is followed inline, its return pc in
   the state. An ON handler is entered once per handler, from its first
   arming's port timings, its ports idle but for a running repeating
   read (handlers Abort what they reuse: an assumption, not checked). *)
module B = Js_asic.Bisa
module Tr = Chip_pkg.Issue_rule.Track
module L = Core_lower

let pipe = Chip_pkg.Pkg.port_pipe
let accept = Chip_pkg.Pkg.port_accept
let sync = Js_asic.Port_spec.readable (* an IN issued this long after a deposit sees it *)
let inf = max_int / 4

(* [sps] / [sp]: a run-time length (a Seg's, a Word's n) leaves the item's
   start / its end and deposit up to that much later than [start] / [fin],
   [dep] (the range's low end: the shortest, the worst for the item after
   it); [settle] fixes them when the thread waits on one *)
type it = { start : int; fin : int; n : int; read : bool; rep : bool; last : bool; arb : bool; drv : bool (* it drives the pin (OUT tx, DRV): an Abort cutting it is held to Window.abort *); alt : bool (* a Word at the second pair *); ip : int; is : int (* its bit time and sample (the port's, or its second pair's: L.pinfo.p2) *); mutable dep : int (* next deposit; inf: none *); sps : int; sp : int }
type port = { ti : L.pinfo option; items : it list }

type st = {
  pc : int;
  t : int;
  iss : Tr.t;
  lr : int option; (* inside a subroutine: the pc RET goes to *)
  lnow : int;
  ports : (int * port) list;
  tT : (int * int) option; (* T, open by up to the second (a stamp plus a bounded register: [bd]) *)
  tx : bool; (* T is exact (SETT from a stamp): a deadline there must not be met late *)
  at : (int * (int * int) option) list; (* port -> the T its next item starts at (open by up to the second) *)
  trail : int list; (* the last jump targets, for reports *)
  kv : (int * int) list; (* registers of known value (loop counters: [counted]) *)
  tv : (int * (int * int * int)) list; (* registers (r) and page words (1000 + off) holding a cycle (TIME, then +- constants, + a bounded register: [bd]): an At's T; with the constants added since the TIME, and how much later it may be (the register's span) *)
  bd : (int * (int * int)) list; (* registers and page words (1000 + off) of known bounds (lo, hi) on this path: from the branches that tested them (CMP / BLTUI / BEQI, [refine]), moved with LD / ST / MOV *)
  al : (int * int) list; (* register -> the page word (1000 + off) it holds (LD, ST): a bound learnt on one is the other's *)
  cmpf : (int * int * bool) option; (* the op before was CMP ra, #imm (r, n, false: C is r < n), or a CMP of a register with one of known value n (r, n, true when C is n < r): the flags a branch reads *)
  tg : (int * int) list; (* tv's open times: location -> the unknown's tag (one per ADD of a bounded register executed: [tv_step]) *)
  ttag : int option; (* T's unknown's tag (SETT): a WAIT ended by T at v + d fixes it, so T and every time sharing it are exact from there *)
  fcl : (int * int) list; (* condition entries cleared on this path (PCFG ca_clr): entry -> the cycle the clear lands (its write) *)
  ev : (int * int) option; (* resumed by a cleared entry's rise: (the lnow it set, the clear's landing): the reference's now for Window.abort is at least the landing while lnow stays *)
  clr : int list; (* start-edge entries ([es_ents]) cleared since their port's last take, before its next word can start: a WAIT on one ended otherwise saw no start edge ([quiet]) *)
}

(* a witness step: the op at [w_pc] issued at cycle [w_t] (at the run's
   slot count), the logical time [w_lnow] before it (a WAIT's or a Get's
   event is the next step's lnow). A witness: the steps from a root to the
   op that misses, the root's state (a transaction's entry, or a handler's
   from its arming), the slot count, the stamps' reach ([tv_reach]) and
   the miss. [replay] follows it alone. *)
type wstep = { w_pc : int; w_t : int; w_lnow : int }
type witness = { steps : wstep list; root : st; wk : int; reach : int; miss : string; bounds : (int * (int * int)) list (* the path's bounds at the miss ([bd]: registers, page words 1000 + off): the host values it took *) }

let copy_iss = Tr.copy
let facts = B.issue_facts

(* Two kinds of "no" (the owner's rule, 2026-12-31: a refusal only for a
   real reason):
   - [Miss]: an obligation the explored path breaks, with its numbers: a
     refusal, and the path to it is its witness ([wstep], [result.witness]);
   - [Gap]: a form or a value the check cannot follow (its class and why):
     a tool gap, not a finding against the program. The path it is met on
     is not followed further (what lies past it is unchecked at any slot
     count); the other paths are, and their misses still refuse.
   The state budget is a gap of the whole run. *)
exception Miss of string
exception Gap of string * string
exception Budget

let gap cls m = raise (Gap (cls, m))


(* the stamps' reach (tv_step): the most constants a path adds to a TIME *)
let tv_reach = ref 0 and tv_seen = ref 0

let settle_max = 24

let get_port s p = match List.assoc_opt p s.ports with Some x -> x | None -> { ti = None; items = [] }
let set_port s p x = { s with ports = (p, x) :: List.remove_assoc p s.ports }
let pt (x : port) = match x.ti with Some ti -> ti | None -> { L.p = 0; p_top = 40; sample = 20; ours_clock = false; pause = false; stretch = None; free = false; rt = (None, None); cpb = 1; es = 0; ut = false; rsy = false; p2 = None }

let cap v = if v >= inf then inf else max (-100000) (min 100000 v)

(* tags renamed in order of appearance (T's first, then by location), so equal states have equal keys *)
let tag_key s =
  let order = Option.to_list s.ttag @ List.map snd (List.sort compare s.tg) in
  let rank = ref [] in
  List.iter (fun g -> if not (List.mem_assoc g !rank) then rank := (g, List.length !rank) :: !rank) order;
  (Option.map (fun g -> List.assoc g !rank) s.ttag, List.map (fun (l, g) -> (l, List.assoc g !rank)) (List.sort compare s.tg))

let key s =
  let rel v = if v >= inf then inf else cap (v - s.t) in
  let ports =
    List.sort compare
      (List.map
         (fun (p, x) ->
           (p, (match x.ti with Some ti -> ti.p_top | None -> 0),
            List.map (fun i -> ((if i.rep then rel i.start else max (-1) (rel i.start)), rel i.fin, i.n, i.read, i.drv, i.rep, i.last, i.arb, rel i.dep, (i.sps, i.sp, i.alt, i.ip, i.is))) x.items))
         s.ports)
  in
  (s.pc, rel s.lnow, ports, (Option.map (fun (v, sp) -> (max (-1) (rel v), sp)) s.tT, s.tx), List.sort compare (List.map (fun (p, v) -> (p, Option.map (fun (v, sp) -> (rel v, sp)) v)) s.at),
   (s.iss.base - s.t) mod (max 1 s.iss.g), (* an op 3 or more cycles before t holds nothing (separation <= 3) *) List.map (fun (u, f) -> (max (-3) (u - s.t), f)) s.iss.last, s.lr, s.kv, List.map (fun (l, (v, _, sp)) -> (l, rel v, sp)) s.tv, (s.bd, s.al, s.cmpf, tag_key s, s.clr, List.map (fun (j, c) -> (j, rel c)) s.fcl, Option.map (fun (l, c) -> (l = s.lnow, rel c)) s.ev))

(* the registers live at each pc (read before written on some path
   from it: Bisa.effects; a RET goes to every CALL's next op): what a
   dead register held (a time, a bound, a known value) is never read,
   so [prune] forgets it, and states that differ only there are one
   (lin: the T of a chunk a wait ended early, left in r2 a loop turn,
   kept every turn's state apart) *)
module IS = Set.Make (Int)

let live_regs (pg : L.program) =
  let n = Array.length pg.ops in
  (* registers 0..7 as bits 0..7; a page word [off] (LD / ST: the homes;
     an indexed op reads or writes a table, never a home) as bit 8 + its
     index among the offsets the code uses *)
  let offs = Array.fold_left (fun a o -> match o with B.Ld { off; _ } | B.St { off; _ } -> IS.add off a | _ -> a) IS.empty pg.ops |> IS.elements in
  let oix = Hashtbl.create 64 in
  List.iteri (fun i o -> Hashtbl.replace oix o (8 + i)) offs;
  let wide = 8 + List.length offs > 62 in
  let bits l = List.fold_left (fun a r -> if r >= 0 && r < 62 then a lor (1 lsl r) else a) 0 l in
  let pbit off = if wide then 0 else 1 lsl Hashtbl.find oix off in
  let rets = Array.to_list pg.ops |> List.mapi (fun i o -> match o with B.Call _ -> Some (i + 1) | _ -> None) |> List.filter_map Fun.id in
  let succ i =
    match pg.ops.(i) with
    | B.Jmp { target } | B.B { cc = Always; target } | B.Call { target } -> [ target ]
    | B.B { target; _ } | B.Bi { target; _ } | B.Dbnz { target; _ } | B.Wait { target; _ } | B.On { target; _ } -> [ i + 1; target ]
    | B.Ret -> rets
    | B.Done | B.Fail _ -> []
    | _ -> [ i + 1 ]
  in
  let use = Array.map (fun o -> bits (B.effects o).r lor (match o with B.Ld { off; _ } -> pbit off | _ -> 0)) pg.ops
  and def = Array.map (fun o -> bits (B.effects o).w lor (match o with B.St { off; _ } -> pbit off | _ -> 0)) pg.ops in
  let live = Array.make n 0 in
  let changed = ref true in
  while !changed do
    changed := false;
    for i = n - 1 downto 0 do
      let out = List.fold_left (fun a j -> if j >= 0 && j < n then a lor live.(j) else a) 0 (succ i) in
      let v = use.(i) lor (out land lnot def.(i)) in
      if v <> live.(i) then (live.(i) <- v; changed := true)
    done
  done;
  (* past 54 page words: every page word live (their facts kept) *)
  (live, fun off -> if wide then None else Hashtbl.find_opt oix off)

let live = ref ([||], fun (_ : int) -> (None : int option))

(* Start edges. A port that starts its RX words at an edge (start_on:
   tport es) starts each repeat at an edge after the word's last read;
   a plain condition entry on its pin that fires on every such edge
   (its LUT over a, a': a rise bit 1, a fall bit 2; no counter) has its
   sticky Fired bit set by that edge. So when the entry was cleared
   after the port's last take and before its next word could start
   (the next deposit's start edge, on the check's grid), a WAIT on the
   entry that ends by its other source at e saw no start edge since:
   the port's next deposit is at least the word's read time (n - 1 bits
   and the sample) after e (less [es_lat]: the two paths' latencies from
   the pad). A wait for 3.5 silent characters on the start bit's fall
   with the reply's repeating read running (modbus) then holds no
   deposit. [es_ents]: entry -> (its pin's port, the edges it fires on) *)
let es_lat = 16

let es_ents (pg : L.program) =
  List.concat
    (List.mapi
       (fun j (c : Jscompile.Barrel_layout.cond) ->
         match (c.a, c.b) with
         | Jscompile.Barrel_layout.Cpin q, Czero when (not c.held) && not c.count_to ->
             let ed = (if c.lut land 2 <> 0 then 1 else 0) lor if c.lut land 4 <> 0 then 2 else 0 in
             if ed = 0 then [] else [ (j, (q, ed)) ]
         | _ -> [])
       pg.result.layout.conds)

let es_map = ref []

(* drop items that ended and hold no result *)
let prune s =
  (* a dead register's facts (page words, 1000 + off, kept; and [al]: a
     branch after a CMP on a dead temp bounds the page word it holds) *)
  let s =
    let la, ix = !live in
    if s.pc < 0 || s.pc >= Array.length la then s
    else
      let lv = la.(s.pc) in
      let dead l = (l >= 0 && l < 8 && lv land (1 lsl l) = 0) || (l >= 1000 && match ix (l - 1000) with Some b -> lv land (1 lsl b) = 0 | None -> false) in
      let dead_bd l = dead l || (l < 0 && dead (-1 - l)) in
      { s with tv = List.filter (fun (l, _) -> not (dead l)) s.tv; tg = List.filter (fun (l, _) -> not (dead l)) s.tg;
        kv = List.filter (fun (r, _) -> not (dead r)) s.kv; bd = List.filter (fun (l, _) -> not (dead_bd l)) s.bd;
        (* a page-word pair (W5g) with a dead side bounds nothing read *)
        al = List.filter (fun (l, o) -> l < 1000 || not (dead l || dead o)) s.al }
  in
  let lo = min s.lnow s.t in
  (* a repeating word's start matters only modulo its repetition: move it up to the present one *)
  let norm x i =
    let np = ignore x; i.n * i.ip in
    (* one representative: (lo - 2 np, lo - np] (was: only a start below
       lo - np moved, so two starts a repetition apart stayed two states) *)
    let i = if i.rep && i.sps = 0 && i.fin >= inf && np > 0 && i.start <= lo then { i with start = i.start + ((lo - i.start) / np - 1) * np } else i in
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
      (fun k i -> (i.read && i.dep < inf) || (i.fin + i.sp > lo && not (i.fin + i.sp <= s.t && (i.last || k < n - 1)))) l
  in
  (* an item that ended well before both clocks (kept for its result): its
     times are only compared with later ones, so they act as any time below
     [m] does *)
  let m = lo - pipe - 1 in
  let old i = if i.fin + i.sp < m && i.start + i.sps < m && (i.dep >= inf || i.dep + i.sp < m) then { i with start = m; fin = m; dep = (if i.dep >= inf then inf else m); sps = 0; sp = 0 } else i in
  (* the port holds one result: past an untaken one, a later deposit is
     dropped (an overrun the reference has too): once both are in the past
     the later read holds nothing (else a read port whose results the
     program leaves, a JTAG TMS read back, keeps every word it put) *)
  let dropped l =
    let rec go held = function
      | [] -> []
      | i :: r when i.read && (not i.rep) && i.dep < inf && i.dep + i.sp < m -> if held then { i with dep = inf } :: go true r else i :: go true r
      | i :: r -> i :: go held r
    in
    go false l
  in
  let s = { s with ports = List.map (fun (p, x) -> (p, { x with items = List.map (fun i -> old (norm x i)) (keep (dropped x.items)) })) s.ports } in
  (* lnow is only compared with the items' times, the thread's t, T and
     the stamps' times (each >= [floor]; T less Window.at_t's span): below them every value of it acts the same, so it
     is raised to just below them (else a loop whose only waits are a full
     queue's moves t on and keeps an old lnow: its states never repeat) *)
  let floor =
    List.fold_left
      (fun m (_, x) -> List.fold_left (fun m i -> min m (min i.start (min i.fin i.dep))) m x.items)
      (match s.tT with Some (v, sp) -> min s.t (min v (v + sp - Jscore.Core.Window.at_t_span + 1)) | None -> s.t) s.ports
  in
  (* a stamp's time further in the past than any constant a path adds to
     one ([tv_reach], the run's fixpoint) acts as any older one: past
     for a deadline, too late for an At *)
  let s = { s with tv = List.map (fun (l, (v, a, sp)) -> (l, (max v (s.t - !tv_reach - 8), a, sp))) s.tv } in
  (* and a stamp's time: Window.at_t counts a T from the reference's now
     (lnow), which a Stamp's cycle can be later than *)
  let floor = List.fold_left (fun m (_, (v, _, sp)) -> min m (v + sp - Jscore.Core.Window.at_t_span + 1)) floor s.tv in
  (* a clear landed by lnow bounds nothing *)
  let s = { s with fcl = List.filter (fun (_, c) -> c > s.lnow) s.fcl; ev = (match s.ev with Some (l, c) when l = s.lnow && c > s.lnow -> s.ev | _ -> None) } in
  if s.lnow < floor - 1 then { s with lnow = floor - 1; ev = None } else s

(* the end of an item's present repetition after time v *)
let rep_end (_ : port) i v = let np = i.n * i.ip in if v < i.start then i.start + np else i.start + ((v - i.start) / np + 1) * np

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
    let start = ignore x; -(((i.n - 1) * i.ip) + i.is) in
    Some { i with start; dep = 0 }
  else None

(* A Stamp (TIME) and the times computed from it (ADD / SUB of a
   constant, moves, spills to page words), so an [At] from a stamp is
   checked against its T (Core.Window.at from the AT's write: Pkg.at_min
   .. at_max) and a deadline from one resumes at it. Times are in the
   issue frame: TIME's and ADDT now+'s X reads are Pkg.x_stage after the
   issue, and a WAIT's X sees T reached at the issue T - x_stage *)
let tag_seq = ref 0

let tv_step s (op : B.op) =
  let get l = List.assoc_opt l s.tv in
  let gtag l = List.assoc_opt l s.tg in
  let add n = Option.map (fun (v, a, sp) -> let a = min 4200 (a + abs n) in if a > !tv_seen then tv_seen := a; (v + n, a, sp)) in
  (* a stamp plus a register of known bounds: open by its span *)
  let addr x y = match (get x, List.assoc_opt y s.bd) with Some (v, a, sp), Some (lo, hi) -> let a = min 4200 (a + lo) in if a > !tv_seen then tv_seen := a; Some (v + lo, a, min 65535 (sp + hi - lo)) | _ -> None in
  let set l v tv = let tv = List.remove_assoc l tv in match v with Some v -> (l, v) :: tv | None -> tv in
  let v', dst =
    match op with
    | B.Time { rd } -> (Some (s.t, 0, 0), Some rd)
    | B.Alu { f = ADD; rd; ra; b = I n; _ } -> (add n (get ra), Some rd)
    | B.Alu { f = SUB; rd; ra; b = I n; _ } -> (add (-n) (get ra), Some rd)
    | B.Alu { f = ADD; rd; ra; b = R rb; _ } -> ((match addr ra rb with Some x -> Some x | None -> addr rb ra), Some rd)
    | B.Alu { f = MOV; rd; ra; _ } -> (get ra, Some rd)
    | B.Ld { rd; off } -> (get (1000 + off), Some rd)
    | B.St { rd; off } -> (get rd, Some (1000 + off))
    | _ -> (None, None)
  in
  let tv = match dst with Some l -> set l v' s.tv | None -> s.tv in
  (* the open part's tag: a new unknown at an ADD of a bounded register, else the source's *)
  let tag =
    match (op, v') with
    | _, None -> None
    | B.Alu { f = ADD; ra; b = R rb; _ }, Some (_, _, sp) ->
        let src = match get ra with Some (_, _, sp0) when sp0 = sp -> gtag ra | _ -> (match get rb with Some (_, _, sp0) when sp0 = sp -> gtag rb | _ -> None) in
        if sp = 0 then None else (match src with Some g -> Some g | None -> incr tag_seq; Some !tag_seq)
    | (B.Alu { ra; _ }), _ -> gtag ra
    | B.Ld { off; _ }, _ -> gtag (1000 + off)
    | B.St { rd; _ }, _ -> gtag rd
    | _ -> None
  in
  let tg = match dst with Some l -> (let tg = List.remove_assoc l s.tg in match tag with Some g -> (l, g) :: tg | None -> tg) | None -> s.tg in
  let drop l = List.fold_left (fun l w -> if Some w = dst then l else List.remove_assoc w l) l (B.effects op).w |> List.sort compare in
  (* every other register this op writes loses its time *)
  (drop tv, drop tg)

(* Bounds (a path's knowledge, [bd]): a branch on a register against an
   immediate bounds it on each way (CMP ra, #n then BC / BNC: ra < n or
   >= n; BLTUI; BEQI / BNEI: = n on the equal way), and the page word it
   was loaded from ([al]); LD / ST / MOV move a bound, any other write
   drops it. What it is for: a deadline or an At at a stamp plus such a
   register is open by the bound's span, not untracked (lib_async's
   wait_until: the clock's stamp plus the time left, below a chunk). *)
let bd_step s (op : B.op) =
  let w = (B.effects op).w in
  let get l = List.assoc_opt l s.bd in
  (* [walk r]: r's bound came from a constant added in place (a temp's
     x + #n: core_lower's r0 / r1); kept for the op that reads it (a
     stamp plus it), never moved on to a home (ST, MOV): there a loop's
     counter would walk its bound a step a turn, and its states never
     repeat. Marked in bd under the key -1 - r *)
  let walk r = List.mem_assoc (-1 - r) s.bd in
  (* [al] also holds "r is page word o shifted right by n" (W5g): the code
     -(32 o + n), so x - (x >> n) (a bit time's second phase from the
     first: iolink's rate (b >> 1, b - (b >> 1))) is bounded by x's
     bounds, not by interval arithmetic's (lo - hi >> n, below 0) *)
  let shr_code o n = -((32 * o) + n) in
  let shr_of c = if c < 0 then Some ((-c) / 32, (-c) mod 32) else None in
  let set l v bd = let bd = List.remove_assoc l (List.remove_assoc (-1 - l) bd) in match v with Some v -> (l, v) :: bd | None -> bd in
  let bd, al =
    match op with
    | B.Ld { rd; off } -> (set rd (get (1000 + off)) s.bd, (rd, 1000 + off) :: List.remove_assoc rd s.al)
    | B.St { rd; off } ->
        (* the page word's other copies are stale, and its shifts *)
        let al = List.filter (fun (r, o) -> (o <> 1000 + off || r = rd) && r <> 1000 + off && match shr_of o with Some (o', _) -> o' <> 1000 + off | None -> true) s.al in
        (* a page word stored from a copy of another (ST of a register
           loaded from o'): the two are equal until either is stored, so a
           branch bounding o' bounds it too (W5g: sd's half = clk_half,
           then If clk_half < 8 half = 8: half's bound on both ways). Keyed
           by 1000 + off in [al] (never a register's write) *)
        let peq = match List.assoc_opt rd s.al with Some o' when o' >= 1000 && o' <> 1000 + off -> [ (1000 + off, o') ] | _ -> [] in
        (set (1000 + off) (if walk rd then None else get rd) s.bd, peq @ ((rd, 1000 + off) :: List.remove_assoc rd al))
    | B.Alu { f = MOV; rd; ra; _ } when rd <> ra -> (set rd (if walk ra then None else get ra) s.bd, match List.assoc_opt ra s.al with Some o -> (rd, o) :: List.remove_assoc rd s.al | None -> List.remove_assoc rd s.al)
    | B.Alu { f = MOV; _ } -> (s.bd, s.al)
    (* the bounds an ALU op's result has from its operands' (interval
       arithmetic, none where it can wrap): LDI #n is n; ADD / SUB of a
       constant or a bounded register (a constant in place only in a
       temp, r0 / r1, marked [walk]); SHR / SHL / AND of a constant (in
       place too: these settle in a few turns) *)
    | B.Ldi { rd; imm } -> (set rd (Some (imm, imm)) s.bd, List.remove_assoc rd s.al)
    | B.Alu { f = (ADD | SUB | SHR | SHL | AND) as f; rd; ra; b; _ } when rd <> ra || rd <= 1 || (match (f, b) with B.ADD, B.I _ -> false | _ -> true) ->
        let rb = match b with B.I n -> Some (n, n) | B.R r -> get r in
        let v =
          match (f, get ra, rb) with
          | B.ADD, Some (la, ha), Some (lb, hb) -> if ha + hb <= 0xFFFF then Some (la + lb, ha + hb) else None
          | B.SUB, Some (la, ha), Some (lb, hb) when la - hb >= 0 -> Some (la - hb, ha - lb)
          | B.SUB, _, _ -> (
              (* x - (x >> n), both from page word o: monotone in x *)
              match (b, List.assoc_opt ra s.al) with
              | B.R rb, Some o when o >= 1000 -> (
                  (* ra holds o's value: its bound is o's (kept while o is dead) *)
                  match (Option.bind (List.assoc_opt rb s.al) shr_of, match get ra with Some x -> Some x | None -> get o) with
                  | Some (o', n), Some (lo, hi) when o' = o -> Some (lo - (lo lsr n), hi - (hi lsr n))
                  | _ -> None)
              | _ -> None)
          | B.SHR, Some (la, ha), Some (n, n') when n = n' && n < 16 -> Some (la lsr n, ha lsr n)
          | B.SHL, Some (la, ha), Some (n, n') when n = n' && n < 16 -> if ha lsl n <= 0xFFFF then Some (la lsl n, ha lsl n) else None
          | B.AND, _, Some (n, n') when n = n' -> Some (0, (match get ra with Some (_, ha) -> min ha n | None -> n))
          | _ -> None
        in
        (* a count down (SUB of a constant, in place) to a small bound
           (at most [kv_max]) walks home: its loop's zero test bounds it
           from below (refine: not 0 is at least 1), so the loop ends
           within hi turns (lib_async's [times]: a count of 1..9) *)
        let down = match (f, b, v) with B.SUB, B.I _, Some (_, hi) -> hi <= kv_max && not (walk ra) | _ -> false in
        (* any other constant in place in a home: no bound (it would walk) *)
        let v = if rd = ra && rd > 1 && (not down) && (match (f, b) with B.SUB, B.I _ -> true | _ -> false) then None else v in
        let walks = v <> None && (walk ra || (rd = ra && (not down) && match (f, b) with (B.ADD | SUB), B.I _ -> true | _ -> false) || (match b with B.R r -> walk r | _ -> false)) in
        let bd = set rd v (List.fold_left (fun bd r -> if r = rd then bd else List.remove_assoc (-1 - r) (List.remove_assoc r bd)) s.bd w) in
        let al = List.filter (fun (r, _) -> not (List.mem r w)) s.al in
        let al = match (f, b, List.assoc_opt ra s.al) with B.SHR, B.I n, Some o when o >= 1000 && n < 32 -> (rd, shr_code o n) :: al | _ -> al in
        ((if walks then (-1 - rd, (0, 0)) :: bd else bd), al)
    | _ -> (List.fold_left (fun bd r -> List.remove_assoc (-1 - r) (List.remove_assoc r bd)) s.bd w, List.filter (fun (r, _) -> not (List.mem r w)) s.al)
  in
  (* an indexed store (STX) writes a table's word, never a register's home
     (Store's index is within its table: core.ml; the lowering places the
     tables after the homes): it moves no bound *)
  let point r = match get r with Some (a, b) when a = b -> Some a | _ -> None in
  let cmpf =
    match op with
    | B.Alu { f = CMP; ra; b = I n; _ } -> Some (ra, n, false)
    (* a constant the lowering put in a temp (Ltu (K 8, R left): LDI r0, #8; CMP r0, r1) *)
    | B.Alu { f = CMP; ra; b = R rb; _ } -> (match (point ra, point rb) with Some n, None -> Some (rb, n, true) | None, Some n -> Some (ra, n, false) | _ -> None)
    | _ -> None
  in
  { s with bd = List.sort compare bd; al = List.sort compare al; cmpf }

(* the bound a branch's way gives (Some (ra, lo, hi)); [cmpf] the CMP before it *)
let rec refine s cmpf (op : B.op) taken = bounded s (way_bound cmpf op taken)
and way_bound cmpf (op : B.op) taken =
  let lt r n = if taken then Some (r, 0, n - 1) else Some (r, n, 0xFFFF) in
  match op with
  (* C: r < n, or n < r reversed; NC the other way *)
  | B.B { cc = (C | NC) as cc; _ } ->
      Option.bind cmpf (fun (r, n, rev) ->
          let c = if cc = C then taken else not taken in
          match (rev, c) with false, true -> Some (r, 0, n - 1) | false, false -> Some (r, n, 0xFFFF) | true, true -> Some (r, n + 1, 0xFFFF) | true, false -> Some (r, 0, n))
  | B.Bi { kind = Bltu; ra; imm; _ } -> lt ra imm
  | B.Bi { kind = Beq; ra; imm; _ } when taken -> Some (ra, imm, imm)
  | B.Bi { kind = Bne; ra; imm; _ } when not taken -> Some (ra, imm, imm)
  (* not 0: at least 1 (a flag tested twice: the second test goes its
     one way, e.g. lin's publish, tested in c:brk and again in f:go) *)
  | B.Bi { kind = Beq; ra; imm = 0; _ } -> Some (ra, 1, 0xFFFF)
  | B.Bi { kind = Bne; ra; imm = 0; _ } -> Some (ra, 1, 0xFFFF)
  | _ -> None
and bounded s = function
  | None -> `Same
  | Some (r, lo, hi) ->
      let meet l = let a, b = Option.value ~default:(0, 0xFFFF) (List.assoc_opt l s.bd) in (l, (max a lo, min b hi)) in
         let ls = r :: List.filter (fun o -> o >= 1000) (Option.to_list (List.assoc_opt r s.al)) in
         let ls = ls @ List.filter_map (fun (q, o) -> if List.mem o ls && q <> r then Some q else None) s.al in
         let nb = List.map meet ls in
         if List.exists (fun (_, (a, b)) -> a > b) nb then `Dead else `Bd (List.sort compare (nb @ List.filter (fun (l, _) -> not (List.mem_assoc l nb)) s.bd))

(* take: the longest lag of an IN behind the reference's take on any
   path (0: no IN), the image's Core.Window.take ~lag *)
(* abort: likewise, the longest an Abort cutting a driving item lands
   behind the reference's (0: none), the image's Core.Window.abort ~lag *)
(* gaps: the tool gaps met (class, the first reason of the class);
   witness: a refusal's path, from its root to the op that misses; fb:
   the slot count a gap's process runs at (set by [slots]: the fewest
   whose run found no miss, only gaps) *)
type result = { ok : bool; why : string; pauses : int; states : int; take : int; abort : int; gaps : (string * string) list; witness : witness option; fb : int option }

let run1 ?follow (pg : L.program) k ~roots =
  let cnt = counted pg in
  live := live_regs pg;
  es_map := es_ents pg;
  let trace = Sys.getenv_opt "CT_TRACE" = Some (string_of_int k) in
  let seen = Hashtbl.create 4096 in
  (* Subsumption (W5g): a state whose stamps' open spans ([tv]) and
     bounds ([bd], and the aliases that carry them, [al]) lie inside an explored state's, all else equal, is
     not explored again. Sound: from the wider state every way a branch
     can go on the narrower one is followed (a bound only kills ways:
     [refine]), a run-time length or phase is taken at its range's worst
     (the low end) or tried across it ([settle], [t_points]: the ends and
     the points before each obligation; between two such points lateness
     grows with the open time, so the wider span's points cover the
     narrower's), a deadline's Window.at_t check reads the span's top (the
     wider's is higher). So every obligation the narrower meets is met,
     or missed, on the wider's paths. CT_SUBSUME=0: off *)
  let subsume = Sys.getenv_opt "CT_SUBSUME" <> Some "0" in
  let cover = Hashtbl.create 4096 in
  let split (pc, ln, ports, tt, at, ib, il, lr, kvv, tvv, (bd, al, cmpf, tgk, clr, fcl, ev)) =
    ( (pc, ln, ports, tt, at, ib, il, lr, kvv, List.map (fun (l, v, _) -> (l, v)) tvv, (List.filter (fun (l, _) -> l < 0) bd, cmpf, tgk, clr, fcl, ev)),
      (List.map (fun (_, _, sp) -> sp) tvv, List.filter (fun (l, _) -> l >= 0) bd, al) )
  in
  (* the aliases ([al]) only carry bounds: fewer of them is wider too *)
  let covers (sa, ba, aa) (sb, bb, ab) =
    List.for_all (fun x -> List.mem x ab) aa
    && List.for_all2 (fun a b -> b <= a) sa sb
    && List.for_all (fun (l, (lo, hi)) -> match List.assoc_opt l bb with Some (lo', hi') -> lo <= lo' && hi' <= hi | None -> false) ba
  in
  let covered kk =
    subsume
    &&
    let c, sub = split kk in
    let l = Option.value ~default:[] (Hashtbl.find_opt cover c) in
    if List.exists (fun x -> covers x sub) l then true
    else (Hashtbl.replace cover c (sub :: List.filter (fun x -> not (covers sub x)) l); false)
  in
  let pauses = ref 0 and states = ref 0 and handlers = ref [] and armed = Hashtbl.create 16 and take = ref 0 and abort = ref 0 in
  let gaps = ref [] and path = ref [] and witness = ref None and depth = ref 0 in
  (* [follow]: a witness's steps: only the states on it are explored *)
  let on_path s = match follow with None -> true | Some ((w : wstep array), _) -> !depth < Array.length w && (let x = w.(!depth) in x.w_pc = s.pc && x.w_t = s.t && x.w_lnow = s.lnow) in
  let budget = match Sys.getenv_opt "CT_BUDGET" with Some v -> int_of_string v | None -> 100_000 in
  let n = Array.length pg.ops in
  let flag_on p = Array.exists (function B.On { src; _ } -> src = B.src_port p 2 | _ -> false) pg.ops in
  let rec go s =
    if s.pc < 0 || s.pc >= n then ()
    else
      let s = prune s in
      let kk = key s in
      if Hashtbl.mem seen kk || (not (on_path s)) || covered kk then ()
      else (
        Hashtbl.add seen kk ();
        incr states;
        if !states > budget then (
          if Sys.getenv_opt "CT_DEBUG" <> None then (
            (* how many states remain when keys forget: (a) open spans and
               bounds, (b) also the items' times, (c) also lnow *)
            let ka = Hashtbl.create 4096 and kb = Hashtbl.create 4096 and kc = Hashtbl.create 4096 in
            Hashtbl.iter
              (fun (pc, ln, ports, tt, at, ib, il, lr, kvv, tvv, (_, al, cmpf, tgk, clr, fcl, ev)) () ->
                let tvv' = List.map (fun (l, v, _) -> (l, v)) tvv in
                let pshape = List.map (fun (p, top, its) -> (p, top, List.map (fun (_, _, n, rd, drv, rep, last, arb, dep, (_, _, alt, ip, is)) -> (n, rd, drv, rep, last, arb, dep >= inf, alt, ip, is)) its)) ports in
                Hashtbl.replace ka (pc, ln, ports, tt, at, ib, il, lr, kvv, tvv', (al, cmpf, tgk, clr, fcl, ev)) ();
                Hashtbl.replace kb (pc, ln, pshape, tt, at, ib, il, lr, kvv, tvv', (al, cmpf, tgk, clr, fcl, ev)) ();
                Hashtbl.replace kc (pc, pshape, tt, at, ib, il, lr, kvv, tvv', (al, cmpf, tgk, clr, fcl, ev)) ())
              seen;
            Printf.eprintf "states %d; forgetting spans and bounds %d; and item times %d; and lnow %d\n" (Hashtbl.length seen) (Hashtbl.length ka) (Hashtbl.length kb) (Hashtbl.length kc);
            (* at the pc with the most states: how many values each part of the key takes *)
            let byp = Hashtbl.create 64 in
            Hashtbl.iter (fun ((pc, _, _, _, _, _, _, _, _, _, _) as k) () -> Hashtbl.replace byp pc (k :: Option.value ~default:[] (Hashtbl.find_opt byp pc))) seen;
            let pc0, ks = Hashtbl.fold (fun pc l (bp, bl) -> if List.length l > List.length bl then (pc, l) else (bp, bl)) byp (-1, []) in
            let nd f = List.length (List.sort_uniq compare (List.map f ks)) in
            Printf.eprintf "pc %d (%d states): lnow %d ports %d T %d at %d iss %d/%d lr %d kv %d tv %d bd %d al %d cmpf %d tags %d clr %d fcl %d ev %d\n" pc0 (List.length ks)
              (nd (fun (_, a, _, _, _, _, _, _, _, _, _) -> Hashtbl.hash a)) (nd (fun (_, _, a, _, _, _, _, _, _, _, _) -> Hashtbl.hash a)) (nd (fun (_, _, _, a, _, _, _, _, _, _, _) -> Hashtbl.hash a))
              (nd (fun (_, _, _, _, a, _, _, _, _, _, _) -> Hashtbl.hash a)) (nd (fun (_, _, _, _, _, a, _, _, _, _, _) -> Hashtbl.hash a)) (nd (fun (_, _, _, _, _, _, a, _, _, _, _) -> Hashtbl.hash a))
              (nd (fun (_, _, _, _, _, _, _, a, _, _, _) -> Hashtbl.hash a)) (nd (fun (_, _, _, _, _, _, _, _, a, _, _) -> Hashtbl.hash a)) (nd (fun (_, _, _, _, _, _, _, _, _, a, _) -> Hashtbl.hash a))
              (nd (fun (_, _, _, _, _, _, _, _, _, _, (a, _, _, _, _, _, _)) -> Hashtbl.hash a)) (nd (fun (_, _, _, _, _, _, _, _, _, _, (_, a, _, _, _, _, _)) -> Hashtbl.hash a))
              (nd (fun (_, _, _, _, _, _, _, _, _, _, (_, _, a, _, _, _, _)) -> Hashtbl.hash a)) (nd (fun (_, _, _, _, _, _, _, _, _, _, (_, _, _, a, _, _, _)) -> Hashtbl.hash a))
              (nd (fun (_, _, _, _, _, _, _, _, _, _, (_, _, _, _, a, _, _)) -> Hashtbl.hash a)) (nd (fun (_, _, _, _, _, _, _, _, _, _, (_, _, _, _, _, a, _)) -> Hashtbl.hash a))
              (nd (fun (_, _, _, _, _, _, _, _, _, _, (_, _, _, _, _, _, a)) -> Hashtbl.hash a));
            let h = Hashtbl.create 64 in
            Hashtbl.iter (fun (pc, _, _, _, _, _, _, _, _, _, _) () -> Hashtbl.replace h pc (1 + try Hashtbl.find h pc with Not_found -> 0)) seen;
            let l = List.sort (fun (_, a) (_, b) -> compare b a) (Hashtbl.fold (fun k v a -> (k, v) :: a) h []) in
            List.iteri (fun i (pc, n) -> if i < 8 then Printf.eprintf "pc %d: %d states\n" pc n) l;
            let pcs = List.filter (fun (k, _) -> k = fst (List.hd l)) [] in ignore pcs;
            let shown = ref 0 in
            Hashtbl.iter (fun ((pc, ln, ports, tt, at, ib, il, lr, kvv, tvv, _) as _k) () -> if pc = fst (List.hd l) && !shown < 12 then (incr shown; Printf.eprintf "  kv %s tv %s\n" (String.concat "," (List.map (fun (a, b) -> Printf.sprintf "%d=%d" a b) kvv)) (String.concat "," (List.map (fun (a, b, c) -> Printf.sprintf "%d=%d+%d" a b c) tvv)); Printf.eprintf "  lnow %d T %s at %d iss %d/%s lr %s items %s\n" ln (match fst tt with Some (v, _) -> string_of_int v | None -> "-") (List.length at) ib (String.concat "," (List.map (fun (u, _) -> string_of_int u) il)) (match lr with Some r -> string_of_int r | None -> "-") (String.concat ";" (List.map (fun (p, _, its) -> Printf.sprintf "p%d:%s" p (String.concat "," (List.map (fun (a, b, _, _, _, _, _, _, d, _) -> Printf.sprintf "(%d,%d,%d)" a b d) its))) ports)))) seen);
          raise Budget);
        path := (s, { w_pc = s.pc; w_t = s.t; w_lnow = s.lnow }) :: !path;
        incr depth;
        (try step s with
        | Miss m when not (String.contains m '<') ->
            let l = List.rev !path in
            witness := Some { steps = List.map snd l; root = fst (List.hd l); wk = k; reach = !tv_reach; miss = m; bounds = s.bd };
            raise (Miss (m ^ " via <" ^ String.concat " " (List.map string_of_int s.trail)))
        | Gap (c, m) -> if not (List.mem_assoc c !gaps) then gaps := !gaps @ [ (c, m) ]);
        decr depth;
        path := List.tl !path)
  and issue s op =
    let iss = copy_iss s.iss in
    let t = Tr.issue iss (facts op) in
    { s with t; iss }
  (* the thread blocks until v: it goes at its first slot at or after v (Issue_rule.go) *)
  and wait_until s v = if v > s.t then (let iss = copy_iss s.iss in let t = Tr.wait iss v in { s with t; iss }) else s
  and next s = go { s with pc = s.pc + 1 }
  and at_pc s pc = go { s with pc; trail = (if List.length s.trail > 12 then List.filteri (fun i _ -> i < 12) (pc :: s.trail) else pc :: s.trail) }
  and step s0 =
    let op = pg.ops.(s0.pc) and m = pg.meta.(s0.pc) in
    let s = issue s0 op in
    let way = kv_branch s.kv op in
    let tv0 = s.tv and cmpf0 = s.cmpf in
    let tg0 = s.tg in
    let s = let tv, tg = tv_step s op in bd_step { s with kv = kv_step cnt s.kv op; tv; tg } op in
    (* a branch's way, with what it says of the register it tests (a contradiction: the way cannot happen) *)
    let way_to taken f = match refine s cmpf0 op taken with `Dead -> () | `Same -> f s | `Bd bd -> f { s with bd } in
    if trace then Printf.eprintf "  pc %d t %d lnow %d %s\n" s.pc s.t s.lnow (B.show op);
    (* an op on a port ends its start-edge entries' quiet ([clr]): a take, a new item, a Config, an Abort *)
    let s = match op with
      | B.Out { p; _ } | B.Drv { p; _ } | B.In { p; _ } | B.Pabort { p } | B.Pcfg { p; _ } when p < 24 && s.clr <> [] ->
          { s with clr = List.filter (fun j -> match List.assoc_opt j !es_map with Some (q, _) -> q <> p | None -> false) s.clr }
      | _ -> s
    in
    match op with
    | B.Pcfg { p; reg; sub = 0; b = I m } when p = B.cond_port 0 && reg = B.ca_clr ->
        (* a clear of start-edge entries: quiet from here when their
           port's next word cannot have started (its next deposit's start
           edge after the clear takes effect, a pipe on) *)
        let ok j =
          match List.assoc_opt j !es_map with
          | Some (q, ed) ->
              let x = get_port s q in
              let ti = pt x in
              ti.es <> 0 && ti.es land lnot ed = 0
              && List.exists (fun i -> i.read && i.rep && i.fin >= inf && i.sps = 0 && i.sp = 0) x.items
              && List.for_all (fun i -> (not i.read) || i.dep >= inf || i.dep - (((i.n - 1) * i.ip) + i.is) > s.t + pipe) x.items
          | None -> false
        in
        let js = List.filter (fun j -> m land (1 lsl j) <> 0) (List.map fst !es_map) in
        let cl = List.filter (fun j -> m land (1 lsl j) <> 0) (List.init 30 Fun.id) in
        let s = { s with fcl = List.sort compare (List.map (fun j -> (j, s.t + Chip_pkg.Pkg.w_stage)) cl @ List.filter (fun (j, _) -> not (List.mem j cl)) s.fcl) } in
        next { s with clr = List.sort_uniq compare (List.filter ok js @ List.filter (fun j -> not (List.mem j js)) s.clr) }
    | B.Out { p; f; r; _ } ->
        (* a run-time length's range: the lowering's (its register's
           width) met with the path's bound on r (a Lib.require on it) *)
        let m = match (m, List.assoc_opt r s.bd) with L.Msegr (lo, hi), Some (a, b) when max lo a <= min hi b -> L.Msegr (max lo a, min hi b) | _ -> m in
        List.iter next (put ~arb:f.arb ~drv:f.tx s p m)
    | B.Drv { p; _ } -> List.iter next (put ~drv:true s p m)
    | B.At { p } ->
        (* the port's AT window (Pkg.at_min..at_max, Core.Window.at) from
           the AT's write (W) to T; T in this check's frame is the issue at
           which a WAIT's X sees it (TIME and ADDT read the time in X), the
           real T x_stage later *)
        (match s.tT with
        | Some (tt, sp) when not (pt (get_port s p)).free ->
            (* T open by sp (a stamp plus a bounded register): every T in it *)
            let d = tt + Chip_pkg.Pkg.x_stage - (s.t + Chip_pkg.Pkg.w_stage) in
            if d < Chip_pkg.Pkg.at_min then raise (Miss (Printf.sprintf "pc %d: AT on port %d %d cycles too late (T %d ahead of its write, the port needs %d: Window.at)" s.pc p (Chip_pkg.Pkg.at_min - d) d Chip_pkg.Pkg.at_min));
            if d + sp > Chip_pkg.Pkg.at_max then raise (Miss (Printf.sprintf "pc %d: AT on port %d %d cycles ahead (past Window.at's %d)" s.pc p (d + sp) Chip_pkg.Pkg.at_max))
        | None when not (pt (get_port s p)).free ->
            (* T not from a stamp and constants (an edge's time, a sum of
               registers): its margin cannot be bounded, so it is not taken *)
            (gap "value not followed" (Printf.sprintf "pc %d: AT on port %d at a T the check cannot follow (a Stamp plus constants and a bounded register)" s.pc p))
        | _ -> ());
        next { s with at = (p, s.tT) :: List.remove_assoc p s.at }
    | B.In { p; _ } -> List.iter next (get s p)
    | B.Pabort { p } when p < 24 -> abort_ok s p; abort_cut s p; next (set_port s p { (get_port s p) with items = [] })
    | B.Pcfg { p; _ } when p < 24 -> (
        let fin_of s = List.fold_left (fun a i -> max a i.fin) min_int (get_port s p).items in
        let fin = fin_of s in
        if fin >= inf then (gap "form not followed" (Printf.sprintf "pc %d: a Config while port %d repeats" s.pc p));
        let sp = List.fold_left (fun a i -> max a i.sp) 0 (get_port s p).items in
        List.iter
          (fun s ->
            let fin = fin_of s in
            let x = get_port s p in
            let s = if fin > min_int then wait_until { s with lnow = max s.lnow fin } (fin - pipe) else s in
            match (m, op) with
            | L.Mcfg (_, ti), _ -> next (set_port s p { x with ti = Some ti })
            | _, B.Pcfg { reg = (1 | 2) as reg; sub = 0; b = R r; _ } when (match x.ti with Some { rt = (a, b); _ } -> (if reg = 1 then a else b) <> None | None -> false) ->
                (* a run-time phase: its low bound on this path (the
                   shortest bit: the thread's least time), from the
                   branches that tested its register (the program
                   requires its range, Lib.require); none: refused *)
                let ti = Option.get x.ti in
                let adj = Option.get (if reg = 1 then fst ti.rt else snd ti.rt) in
                let lo = match List.assoc_opt r s.bd with Some (lo, _) -> lo - adj | None -> (gap "value not followed" (Printf.sprintf "pc %d: port %d's run-time phase %s (r%d) has no bound (require its range: Lib.require)" s.pc p (if reg = 1 then "a" else "b") r)) in
                if lo < 1 then (gap "value not followed" (Printf.sprintf "pc %d: port %d's run-time phase %s can be %d (require at least 1: Lib.require)" s.pc p (if reg = 1 then "a" else "b") lo));
                let a = if reg = 1 then lo else ti.sample and b = if reg = 2 then lo else (ti.p_top / ti.cpb) - ti.sample in
                next (set_port s p { x with ti = Some { ti with sample = a; p_top = ti.cpb * (a + b) } })
            | _ -> next s)
          (if fin > min_int then List.map snd (settle s fin sp) else [ s ]))
    (* T from a stamp (SETT): an At's time and a deadline's *)
    | B.Addt { b = I d; base = 1 } -> next { s with tT = Some (s.t + d, 0); tx = false; ttag = None }
    | B.Addt { b = I d; base = 0 } -> next { s with tT = Option.map (fun (v, sp) -> (v + d, sp)) s.tT }
    | B.Sett { ra } -> next { s with tT = Option.map (fun (v, _, sp) -> (v, sp)) (List.assoc_opt ra tv0); tx = true; ttag = List.assoc_opt ra tg0 }
    | B.Addt _ -> next { s with tT = None; ttag = None }
    | B.Wait { src0; src1; target } ->
        (* an exact deadline (At_t, Window: the cycle r): the WAIT's X must
           see T no later than T itself, i.e. it issues by T in this frame;
           a later WAIT sees T reached at once and ends late (W7c) *)
        (match s.tT with
        | Some (v, _) when s.tx && (src0 = B.src_t || src1 = B.src_t) && s.t > v ->
            raise (Miss (Printf.sprintf "pc %d: an At_t deadline met %d cycles late" s.pc (s.t - v)))
        | Some (v, sp) when (src0 = B.src_t || src1 = B.src_t) && v + sp - min s.lnow s.t >= Jscore.Core.Window.at_t_span ->
            (* Window.at_t, from the reference's now (lnow: a Stamp's T can
               be later than it, the TIME issues after now): a T 2^15 or more
               ahead is reached at once *)
            raise (Miss (Printf.sprintf "pc %d: a deadline up to %d cycles ahead, past Window.at_t's %d" s.pc (v + sp - min s.lnow s.t) Jscore.Core.Window.at_t_span))
        | None when src0 = B.src_t || src1 = B.src_t ->
            (* was: taken 100000 cycles on, unchecked *)
            (gap "value not followed" (Printf.sprintf "pc %d: a deadline at a T the check cannot follow (a Stamp plus constants and a bounded register)" s.pc))
        | _ -> ());
        let when_ src =
          match B.decode_src src with
          | S_never | S_free -> None
          | S_t -> s.tT
          | S_txr p -> Some (match List.filter (fun i -> i.start > s.t) (get_port s p).items with i :: _ -> (i.start, i.sps) | [] -> (s.lnow, 0))
          | S_rxv p -> Some (match List.filter (fun i -> i.read && i.dep < inf) (get_port s p).items with i :: _ -> (max s.lnow i.dep, i.sp) | [] -> (max s.lnow s.t + 100000, 0))
          (* a port's flag is set by one of its items (an underrun at an
             end, a mismatch or a loss in a word): not before the first
             live one starts *)
          | S_event p when List.exists (fun i -> i.fin + i.sp > s.lnow) (get_port s p).items ->
              Some (max s.lnow (List.fold_left (fun a i -> if i.fin + i.sp > s.lnow then min a i.start else a) inf (get_port s p).items), 0)
          | _ -> Some (s.lnow, 0) (* outside: at once (see the header) *)
        in
        (* a port's flag while an arbitration word runs: lost (the word
           goes on as a read, the item queued behind it is dropped,
           core.ml); the other flags come with their item kept *)
        let lost src s =
          match B.decode_src src with
          | S_event p when List.mem_assoc p s.ports -> (
              let x = get_port s p in
              let rec cut = function [] -> [] | i :: _ when i.arb && i.fin > s.lnow -> [ i ] | i :: rest -> i :: cut rest in
              if List.exists (fun i -> i.arb && i.fin > s.lnow) x.items then set_port s p { x with items = cut x.items } else s)
          | _ -> s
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
              let mv i = if i.read && i.dep < inf && i.dep <= e then { i with dep = e + 1; start = (if i.rep then e + 1 - ((i.n - 1) * i.ip) - i.is else i.start) } else i in
              set_port s p { x with items = List.map mv x.items }
          | _ -> s
        in
        let fired src = match B.decode_src src with S_fired j -> Some j | _ -> None in
        (* resumed by [src] at e, the WAIT's start-edge entry [other] quiet:
           its port's next deposit is a word's read time after e *)
        let quiet e other s =
          match fired other with
          | Some j when other <> B.src_none && List.mem j s.clr -> (
              match List.assoc_opt j !es_map with
              | Some (q, _) ->
                  let x = get_port s q in
                  let mv i =
                    if i.read && i.rep && i.fin >= inf && i.sps = 0 && i.sp = 0 then
                      let off = ((i.n - 1) * i.ip) + i.is in
                      let d = e - es_lat + off in
                      if i.dep < inf && d > i.dep then { i with dep = d; start = d - off } else i
                    else i
                  in
                  set_port s q { x with items = List.map mv x.items }
              | None -> s)
          | _ -> s
        in
        let resume src other pc =
          let s = lost src s in
          match when_ src with
          | None -> ()
          | Some (e, sp) ->
              List.iter
                (fun (d, s) ->
                  let e = e + d in
                  let s = if rxv other <> None then none_by e other s else s in
                  let s = quiet e other s in
                  (* ended by a start-edge entry: an edge came, no quiet *)
                  let s = match fired src with Some j -> { s with clr = List.filter (( <> ) j) s.clr } | None -> s in
                  (* ended by an entry's rise after its clear (a rise before
                     the clear lands is lost on the target: the two differ
                     there whatever the timing): the reference's now is at
                     least the landing, for an Abort's Window.abort *)
                  let ev = match fired src with Some j -> (match List.assoc_opt j s.fcl with Some c when c > max s.lnow e -> Some (max s.lnow e, c) | _ -> None) | None -> None in
                  let s = { s with ev } in
                  (* ended by T, T stays (a chain's ADDT T+ moves it on); by an event, it is forgotten (a later use refused) *)
                  (* ended by T at v + d: T's unknown is fixed there, so T and the times sharing it ([ttag]) are exact *)
                  let s =
                    match (s.tT, s.ttag) with
                    | Some (v, sp), Some g when src = B.src_t && sp > 0 ->
                        let fix (l, (v', a, sp')) = if List.assoc_opt l s.tg = Some g && sp' = sp then (l, (v' + d, a, 0)) else (l, (v', a, sp')) in
                        { s with tT = Some (v + d, 0); ttag = None; tv = List.map fix s.tv; tg = List.filter (fun (l, g') -> not (g' = g && match List.assoc_opt l s.tv with Some (_, _, sp') -> sp' = sp | None -> false)) s.tg }
                    | _ -> s
                  in
                  at_pc (wait_until { s with lnow = max s.lnow e; tT = (if src = B.src_t then s.tT else None); ttag = (if src = B.src_t then s.ttag else None) } (max e s.t)) pc)
                (if src = B.src_t then t_points s e sp other else settle s e sp)
        in
        resume src0 src1 (s.pc + 1);
        if src1 <> B.src_none then resume src1 src0 target
    (* a channel op may block: it ends no earlier than it issues *)
    | B.Pop _ | B.Push _ -> next { s with lnow = max s.lnow s.t }
    | B.Cin _ -> next s
    | B.B { cc = Always; target } | B.Jmp { target } -> at_pc s target
    | B.B { target; _ } | B.Bi { target; _ } | B.Dbnz { target; _ } -> (
        match way with Some true -> way_to true (fun s -> at_pc s target) | Some false -> way_to false next | None -> way_to false next; way_to true (fun s -> at_pc s target))
    | B.On { target; _ } ->
        (* the handler runs from an arbitrary cycle with the ports as configured here, idle (handlers Abort first) *)
        (* one root per handler (its first arming's port timings) *)
        if not (Hashtbl.mem armed target) then (
          Hashtbl.replace armed target ();
          handlers := { s with pc = target; lr = None; kv = []; tv = []; tg = []; ttag = None; bd = []; al = []; cmpf = None; clr = []; fcl = []; ev = None; ports = List.map (fun (p, x) -> (p, { x with items = List.filter_map (in_flight x) x.items })) s.ports; at = [] } :: !handlers);
        next s
    | B.Done | B.Fail _ -> ()
    | B.Call { target } ->
        if s.lr <> None then (gap "form not followed" (Printf.sprintf "pc %d: a CALL inside a subroutine (one LR)" s.pc));
        at_pc { s with lr = Some (s.pc + 1) } target
    | B.Ret -> (match s.lr with Some r -> at_pc { s with lr = None } r | None -> (gap "form not followed" (Printf.sprintf "pc %d: a RET outside a subroutine" s.pc)))
    | _ -> next s
  (* the oldest untaken result's overrun: the deposit after it (a
     repeating read's next on its grid, else the next read item's) *)
  and overrun_at (_ : port) i rest = if i.rep && i.fin >= inf then i.dep + (i.n * i.ip) else match rest with j :: _ -> j.dep | [] -> inf
  (* An Abort of a read dropping its untaken result: a deposit before the
     target's STOP lands (an overrun the reference, aborting at now, does
     not have) is dropped by the STOP with the result, and its flag over
     cleared by the PSTAT the lowering puts after the PABORT where the
     flags are read (core_lower: [checked]; cc: flag_obs); nothing waits
     between (the code to the PABORT is the reference's zero time). Seen
     only by an ON armed on the port's flag event, which fires at the
     overrun before the PABORT: held then (W5f; sd's hunt, aborted 5-7
     cycles past its read's overrun, was refused by every program) *)
  and abort_ok s p =
    let x = get_port s p in
    if (not (pt x).free) && flag_on p then
      match List.filter (fun i -> i.read && i.dep < inf) x.items with
      | [] -> ()
      | i :: rest ->
          let d2 = overrun_at x i rest in
          (* d2 <= lnow: the reference has the overrun too *)
          if d2 < inf && d2 > s.lnow && s.t + pipe > d2 + 1 then
            raise (Miss (Printf.sprintf "pc %d: an Abort of port %d lands %d cycles after its read overruns" s.pc p (s.t + pipe - d2 - 1)))
  (* Window.abort: an Abort cutting an item that drives the pin (live at
     the reference's now, started on the target's pin before its PABORT
     reaches the port) lands at most abort_slack after now *)
  and abort_cut s p =
    let x = get_port s p in
    let cut = s.t + pipe in
    if (not (pt x).free) && List.exists (fun i -> i.drv && i.fin + i.sp > s.lnow && i.start < cut) x.items then
      let now = match s.ev with Some (l, c) when l = s.lnow -> max l c | _ -> s.lnow in
      let _, hi = Jscore.Core.Window.abort ~lag:Chip_pkg.Pkg.take_lag ~now () in
      abort := max !abort (cut - now);
      if cut > hi then raise (Miss (Printf.sprintf "pc %d: an Abort of port %d cuts its item %d cycles after the reference's (past Window.abort's %d)" s.pc p (cut - now) (hi - now)))
  (* The thread waits on an item's time v that a run-time length leaves
     open by up to sp (v + d, d in 0..sp; the reference waits as long):
     the d the check tries, the ends and, for each fixed obligation inside
     (an item another port continues, a deposit, T), the d just before it
     (where a lagging target is latest against it; between two such points
     the obligations stand as they are and lateness grows with d). A
     repeating word running elsewhere has an obligation every repetition:
     refused, as are more than [settle_max] points. *)
  and settle s v sp =
    if sp <= 0 then [ (0, s) ]
    else
      let fixed = List.concat_map (fun (_, x) -> List.filter (fun i -> i.sps = 0 && i.sp = 0) x.items) s.ports in
      if List.exists (fun i -> i.rep && i.fin >= inf) fixed then
        (gap "form not followed" (Printf.sprintf "pc %d: a wait of a run-time length (up to %d cycles open) while a repeating word runs" s.pc sp));
      let os = List.concat_map (fun i -> (if i.last then [] else [ i.fin ]) @ if i.dep < inf then [ i.dep ] else []) fixed @ Option.to_list (Option.map fst s.tT) in
      let ds = List.sort_uniq compare (0 :: sp :: List.filter_map (fun o -> if o > v && o <= v + sp then Some (o - 1 - v) else None) os) in
      if List.length ds > settle_max then (gap "form not followed" (Printf.sprintf "pc %d: a wait of a run-time length across %d obligations" s.pc (List.length ds)));
      let shift d =
        let mv i = if i.sps = 0 && i.sp = 0 then i else
          let a = min d i.sps and b = min d i.sp in
          { i with start = i.start + a; fin = (if i.fin >= inf then inf else i.fin + b); dep = (if i.dep >= inf then inf else i.dep + b); sps = 0; sp = 0 } in
        { s with ports = List.map (fun (p, x) -> (p, { x with items = List.map mv x.items })) s.ports }
      in
      List.map (fun d -> (d, shift d)) ds
  (* A deadline at a T open by sp (a stamp plus a bounded register): the
     WAIT ends by T at any v + d, d in 0..sp, unless its other source (a
     port's result) comes first (an event wins in its cycle): the span is
     cut there. The d tried: its ends, and just before each fixed
     obligation inside (as [settle]), a repeating word's every deposit
     inside included; past [settle_max] points: refused. *)
  and t_points s v sp other =
    if sp <= 0 then [ (0, s) ]
    else
      let sp =
        match B.decode_src other with
        | S_rxv p when other <> B.src_none -> (
            match List.filter (fun i -> i.read && i.dep < inf) (get_port s p).items with i :: _ -> min sp (max s.lnow i.dep + i.sp - v) | [] -> sp)
        | _ -> sp
      in
      if sp < 0 then [] else
      let x_of i = List.find_map (fun (_, x) -> if List.memq i x.items then Some x else None) s.ports in
      let fixed = List.concat_map (fun (_, x) -> List.filter (fun i -> i.sps = 0 && i.sp = 0) x.items) s.ports in
      let reps =
        List.concat_map
          (fun i ->
            if i.rep && i.fin >= inf && i.dep < inf then
              let np = match x_of i with Some _ -> i.n * i.ip | None -> 1 in
              if np <= 0 then [] else
              let rec go o acc = if o > v + sp then acc else if List.length acc > settle_max then (gap "form not followed" (Printf.sprintf "pc %d: a deadline open by %d cycles across a repeating word's deposits" s.pc sp)) else go (o + np) (o :: acc) in
              go i.dep []
            else [])
          fixed
      in
      let os = List.concat_map (fun i -> (if i.last || i.rep then [] else [ i.fin ]) @ if i.dep < inf && not i.rep then [ i.dep ] else []) fixed @ reps in
      let ds = List.sort_uniq compare (0 :: sp :: List.filter_map (fun o -> if o > v && o <= v + sp then Some (o - 1 - v) else None) os) in
      if List.length ds > settle_max then (gap "form not followed" (Printf.sprintf "pc %d: a deadline open by %d cycles across %d obligations" s.pc sp (List.length ds)));
      List.map (fun d -> (d, s)) ds
  (* open times on a port other than p: two unknowns the check does not relate *)
  and spread_of s p = List.exists (fun (q, x) -> q <> p && List.exists (fun i -> i.sps > 0 || i.sp > 0) x.items) s.ports
  and put ?(arb = false) ?(drv = false) s p m = if (pt (get_port s p)).free then [ { s with at = List.remove_assoc p s.at } ] else put_t ~arb ~drv s p m
  and put_t ~arb ~drv s0 p m =
    let w0 = s0.t + pipe in
    (* the port holds one running and one queued item: wait for the queued one to start *)
    let queued s = List.filter (fun i -> i.start > w0 && i.fin > w0) (get_port s p).items in
    let ss =
      match queued s0 with
      | [] -> [ s0 ]
      | q ->
          let i = List.fold_left (fun a i -> if i.start >= a.start then i else a) (List.hd q) q in
          List.map
            (fun s ->
              let st = List.fold_left (fun a i -> max a i.start) 0 (queued s) in
              wait_until { s with lnow = max s.lnow st } (st + 1 - pipe))
            (List.map snd (settle s0 i.start i.sps))
    in
    List.map (fun s -> put1 ~arb ~drv s p m (s.t + pipe)) ss
  and put1 ~arb ~drv s p m w =
    let x = get_port s p in
    let ti = pt x in
    (* an alt Word's bit time (L.pinfo.p2) *)
    let alt_of = function L.Mword { alt = true; _ } -> ti.p2 | _ -> None in
    let ip, is = match alt_of m with Some (p2, s2, _) -> (p2, s2) | None -> (ti.p_top, ti.sample) in
    (* a resync read (rsy): each cell read as soon as a + 1 after the one
       before (the world's edge right after it re-times the next), a after
       the start: the word's shortest (W11's cc: faster than the grid, so
       the grid's deposits bound neither the take nor an overrun) *)
    let ip, is =
      match m with
      | L.Mword { read = true; _ } when ti.rsy -> let a = is in (ti.cpb * (a + 1), (ti.cpb * (a + 1)) - 1)
      | _ -> (ip, is)
    in
    let dur, n, read, rep, last, dsp, alt =
      match m with
      | L.Mword { n; nhi; read; rep; last; alt } ->
          if rep && nhi > n then (gap "form not followed" (Printf.sprintf "pc %d: a repeating word of a run-time length on port %d" s.pc p));
          ((if rep then inf else n * ip), n, read, rep, last, (nhi - n) * ip, alt)
      | L.Mseg 0 -> (1, 0, false, false, true, 0, false)
      | L.Mseg c -> (c, 0, false, false, false, 0, false)
      | L.Msegr (lo, hi) -> (lo, 0, false, false, false, hi - lo, false)
      | _ -> (ti.p_top, 1, false, false, false, 0, false)
    in
    if dsp > 0 && spread_of s p then (gap "form not followed" (Printf.sprintf "pc %d: a run-time length on port %d while another port's is open" s.pc p));
    (* the semantics: the item before, if it has not ended at lnow, is
       continued (an open end: taken as live, at its earliest end) *)
    let live = List.filter (fun i -> i.fin + i.sp > s.lnow) x.items in
    let prev = match List.rev live with i :: _ -> Some i | [] -> None in
    (* the second rate pair (core.ml, Port_spec.pair): a Word whose pair
       may differ from the live Word before it switches at that word's
       last read, which loads the new pair's b: it must be queued by then
       (accepted [accept] + 1 before the read), and that word ends the
       least b after it (L.pinfo.p2's: the lower bound) *)
    let prev, x =
      match (prev, ti.p2) with
      | Some i, Some (_, _, bmin) when i.n > 0 && i.alt <> alt && (not i.rep) && i.fin < inf ->
          let rd = i.start + ((i.n - 1) * i.ip) + i.is in
          if w + accept + 1 > rd then
            raise (Miss (Printf.sprintf "pc %d: port %d's item of the other rate pair is %d cycles late for the last read before it (the switch)" s.pc p (w + accept + 1 - rd)));
          let i' = { i with fin = min i.fin (rd + bmin) } in
          (Some i', { x with items = List.map (fun j -> if j == i then i' else j) x.items })
      | _ -> (prev, x)
    in
    let start, sps =
      match prev with
      | Some i when i.rep && i.read && i.fin >= inf && ti.ut ->
          (* the gated rule (tport F17, Core's queue): the item does not end
             the repeating read; it starts at the until end, an external
             event the check has no time for (eth_rx keeps clear of it) *)
          (gap "form not followed" (Printf.sprintf "pc %d: an item queued on port %d behind its repeating read with an until end (the gated rule: it starts at the until event, a time the check does not follow)" s.pc p))
      | Some i when not i.last || i.rep ->
          let e = if i.rep then rep_end x i (max s.lnow (w + accept)) else i.fin in
          if w > e - accept then (
            if ti.ours_clock && ti.pause then (
              (* a clock we drive pauses: the item must start inside
                 Window.paused (its stretch: Clock_out's bound) *)
              let st = w + accept in
              if not (Jscore.Core.Window.inside (Jscore.Core.Window.paused ~fin:e ~stretch:ti.stretch) st) then
                raise (Miss (Printf.sprintf "pc %d: port %d's clock pauses %d cycles, past its stretch %d (Window.paused)" s.pc p (st - e) (Option.value ti.stretch ~default:0)));
              incr pauses;
              (st, max 0 (e + i.sp - st)))
            else raise (Miss (Printf.sprintf "pc %d: port %d's item is %d cycles late" s.pc p (w - (e - accept)))))
          else (e, i.sp)
      | Some i -> let st = max i.fin (w + accept) in (st, max 0 (i.fin + i.sp - st))
      | None -> (
          match List.assoc_opt p s.at with
          | Some (Some (tt, sp)) ->
              (* the item, queued behind AT's delay segment, starts at the real T (open by T's span) *)
              let tr = tt + Chip_pkg.Pkg.x_stage in
              if w > tr - accept then raise (Miss (Printf.sprintf "pc %d: the item after AT on port %d is %d cycles late" s.pc p (w - (tr - accept)))) else (tr, sp)
          | _ ->
              let st = max (w + accept) (List.fold_left (fun a i -> max a i.fin) 0 x.items) in
              (st, List.fold_left (fun a i -> max a (i.fin + i.sp - st)) 0 x.items))
    in
    let items = List.map (fun i -> if i.rep && i.fin >= inf then { i with fin = start; sp = sps } else i) x.items in
    let dep = if read then start + ((n - 1) * ip) + is else inf in
    let it = { start; fin = (if dur >= inf then inf else start + dur); n; read; drv; rep; last; arb; alt; ip; is; dep; sps; sp = sps + dsp } in
    let s = { s with at = List.remove_assoc p s.at } in
    set_port s p { x with items = items @ [ it ] }
  and get s p = if (pt (get_port s p)).free then [ { s with lnow = max s.lnow s.t } ] else get_t s p
  and get_t s0 p =
    let reads s = List.filter (fun i -> i.read && i.dep < inf) (get_port s p).items in
    match reads s0 with
    | [] -> (gap "form not followed" (Printf.sprintf "pc %d: a Get on port %d with no read item" s0.pc p))
    | i0 :: _ ->
        List.map
          (fun s ->
            let x = get_port s p in
            let _ = pt x in
            let i, rest = match reads s with i :: rest -> (i, rest) | [] -> assert false in
            let dep = i.dep in
            let t_in = s.t and lnow0 = s.lnow in
            let s = wait_until { s with lnow = max s.lnow dep } (dep + sync) in
            (* the IN's take (its port write) in Window.take of the
               reference's: from the deposit as timed here (a blocked IN goes
               at its first slot after it can: wait_until, Issue_rule.go),
               and from lnow, as a deposit at any
               earlier cycle would have it (the event lnow is from may come at
               any phase of the port's: the reference takes at lnow, the IN
               when it is issued or readable) *)
            let lag = max (s.t + pipe - s.lnow) (max t_in (lnow0 + sync + s.iss.g - 1) + pipe - lnow0) in
            let _, hi = Jscore.Core.Window.take ~now:0 () in
            take := max !take lag;
            if lag > hi then raise (Miss (Printf.sprintf "pc %d: the IN on port %d takes %d cycles after the reference's Get (past Window.take's %d)" s.pc p lag hi));
            let d2 = overrun_at x i rest in
            (* d2 <= the reference's Get (lnow): it overruns too *)
            if d2 < inf && d2 > s.lnow && s.t + pipe > d2 + 1 then raise (Miss (Printf.sprintf "pc %d: port %d overruns by %d cycles" s.pc p (s.t + pipe - d2 - 1)));
            let items =
              List.map (fun j -> if j == i then { j with dep = (if j.rep && j.fin >= inf then dep + (j.n * j.ip) else inf) } else j) x.items
            in
            set_port s p { x with items })
          (List.map snd (settle s0 i0.dep i0.sp))
  in
  try
    (match follow with Some (_, root) -> go root; handlers := [] | None -> ());
    List.iter
      (* a transaction's entry: each narrower param within its width (W5g: pbounds) *)
      (fun pc -> go { pc; t = 0; iss = Tr.start k; lr = None; kv = []; lnow = 0; ports = []; tT = None; tx = false; at = []; trail = []; tv = []; tg = []; ttag = None; bd = List.sort compare pg.pbounds; al = []; cmpf = None; clr = []; fcl = []; ev = None })
      (if follow = None then roots else []);
    while !handlers <> [] do
      let h = !handlers in
      handlers := [];
      (* the ON's wake: the event at cycle 0 is a control op's issue (the
         handler's first op at least Window.abort's wake after it), and the
         thread's grid can be at any phase against the event: a root per
         phase (W11's cc: the first op at 2 at 4 slots, where the RTL can
         take 4, so an Abort there lands 8 after now, not the 6 seen) *)
      let g = Tr.slot_gap k in
      (* and a port the program drives can be driving at the event (an
         item issued after the ON armed, live at now: its Abort is held to
         Window.abort), whatever the arming's items were: a driven item
         ending just after the event *)
      let drives p = Array.exists (function B.Out { p = q; f; _ } -> q = p && f.tx | B.Drv { p = q; _ } -> q = p | _ -> false) pg.ops in
      let live = { start = -1; fin = 1; n = 0; read = false; rep = false; last = true; arb = false; drv = true; alt = false; ip = 1; is = 0; dep = inf; sps = 0; sp = 0 } in
      let with_live (s : st) = { s with ports = List.map (fun (p, x) -> if drives p && not (List.exists (fun i -> i.drv) x.items) then (p, { x with items = x.items @ [ live ] }) else (p, x)) s.ports } in
      List.iter
        (fun s ->
          for ph = 0 to g - 1 do
            go (with_live { s with t = 0; lnow = 0; iss = { Tr.g; base = ph; last = [ (0, { Tr.plain with control = true }) ] }; tT = None; ttag = None })
          done)
        h
    done;
    let why = match !gaps with (c, m) :: _ -> Printf.sprintf "%s: %s" c m | [] -> "" in
    { ok = !gaps = []; why; pauses = !pauses; states = !states; take = !take; abort = !abort; gaps = !gaps; witness = None; fb = None }
  with
  | Miss why -> { ok = false; why; pauses = !pauses; states = !states; take = !take; abort = !abort; gaps = !gaps; witness = !witness; fb = None }
  | Budget ->
      let gaps = !gaps @ [ ("state budget", Printf.sprintf "more than %d states" budget) ] in
      let c, m = List.hd gaps in
      { ok = false; why = Printf.sprintf "%s: %s" c m; pauses = !pauses; states = !states; take = !take; abort = !abort; gaps; witness = None; fb = None }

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

(* The slots: the fewest at which the check passes (Some k). Else the
   run at 8 says which "no" it is: a miss there (r.witness) refuses the
   process, the image running it at 8 anyway; only gaps there, and the
   process is a tool gap's: it runs at [fb], the fewest slots whose run
   found no miss on the paths it followed (gaps cut, budget stopped).
   Why that is sound as a fallback (W5g, the owner's rule: a gap must not
   cost the program resources): on the paths followed, every obligation
   holds at fb as at a checked count; what the gap leaves (the paths past
   it, the states past the budget) is unchecked at every count, 8
   included, so 8 entries bought no check, only took the table from a
   second process. The image still gives a thread every spare entry (its
   r3-b1 pass, 1 -> 2 -> 4 -> 8 while the table has room, a gap's
   process too): alone on a chip it runs at 8 as before. *)
let slots pg =
  let rs = roots pg in
  let fb = ref None in
  let rec first k =
    let r = run pg (min k 8) ~roots:rs in
    if Sys.getenv_opt "CT_WHY" <> None then Printf.eprintf "  k=%d: %s\n" k (if r.ok then "ok" else r.why);
    if r.ok then (Some k, r)
    else (
      if r.witness = None && !fb = None then fb := Some k;
      if k >= 8 then (None, { r with fb = (if r.witness = None then Some (Option.value !fb ~default:8) else None) }) else first (k + 1))
  in
  first (match Sys.getenv_opt "CT_K" with Some v -> int_of_string v | None -> 1)

(* A witness replayed alone: from its root, only the states on its steps
   (no other path, so no state the memo merged with another's): Ok the
   miss it ends in, the same as the witness's; Error what happened
   instead (a check bug: the refusal does not stand on its own path) *)
let replay (pg : L.program) (w : witness) =
  tv_reach := w.reach;
  tv_seen := 0;
  let r = run1 ~follow:(Array.of_list w.steps, w.root) pg w.wk ~roots:[] in
  let core m = match String.index_opt m '<' with Some i -> String.trim (String.sub m 0 (max 0 (i - 4))) | None -> m in
  if r.ok then Error "the path ends with no miss"
  else if core r.why = w.miss then Ok w.miss
  else Error ("ends in another reason: " ^ r.why)

(* a witness as text: each block it enters (Core_lower.where), the cycle
   of its first op there and the logical time, a WAIT's / IN's event (the
   next step's lnow) where it moves; the miss *)
let show_witness (pg : L.program) (w : witness) =
  let b = Buffer.create 512 in
  let block pc = let x = L.where pg.labels pc in match String.rindex_opt x '+' with Some i -> String.sub x 0 i | None -> x in
  let last = ref "" in
  let a = Array.of_list w.steps in
  Array.iteri
    (fun i st ->
      let l = block st.w_pc in
      if l <> !last then (last := l; Printf.bprintf b "  %-28s pc %4d  t %6d  now %6d\n" l st.w_pc st.w_t st.w_lnow);
      (match pg.ops.(st.w_pc) with
      | (B.Wait _ | B.In _) as op when i + 1 < Array.length a && a.(i + 1).w_lnow <> st.w_lnow ->
          Printf.bprintf b "    pc %4d %s: event at %d\n" st.w_pc (B.show op) a.(i + 1).w_lnow
      | _ -> ()))
    a;
  Printf.bprintf b "  at %d slots: %s\n" w.wk w.miss;
  Buffer.contents b

(* the class of a process the check does not pass: [`Refused] (a miss
   at 8, with a witness) or [`Gap] (the gaps' classes) *)
let verdict (k, (r : result)) = match k with Some k -> `Checked k | None -> if r.witness <> None then `Refused else `Gap (List.map fst r.gaps)
