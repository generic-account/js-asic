(* The core interpreter: the chip, cycle by cycle, running core
   processes (core.ml) placed by an old-DSL board (Ir.program: placement,
   instance names, host names). The reference (golden model) of the core.
   Its interface is dsl/interp/interp.mli's (the concrete part).

   Two parts:
   - [Make (D)]: a thread, the core's statement rules (core.ml
     "Semantics": zero-time statements, If / Goto / fall through, On's
     preemption, End), over a domain [D] of values (a Comb.S) that owns
     what a statement touches outside the thread: the blocking
     statements (Config, Put, Get, Wait, Push, Pop), Stamp, Abort (the
     port's bus) and the leaves (a pin, an event's level). Registers,
     tables and expressions (Core_eval.Make (D.V)) are the functor's.
     A blocked statement keeps the domain's [blocked] state until it
     completes, or the thread is cut off by On (then it is dropped). The
     concrete domain is the chip below; the validator (verif/cert, W6)
     runs the same rules over Smt_comb with its own hooks (the
     r4-cert2 Interp.Make pattern, dsl/interp/interp.ml).
   - the chip ([Concrete], then interp.mli's functions): ports, entries,
     channels, the host, the wiring, built only from the shared pieces:
     - ports: Port_spec.Make (Bits) (hw/src/port_spec.ml: the port's
       contract, the one definition the proofs and the RTL check use), one
       per process pin, the coder by Linecoder's step (inside Port_spec);
     - condition entries: Cond_spec.Make (Bits);
     - windows: Core.Window (the interpreter takes the earliest point).
     Its own: channels (16-bit word FIFOs, Push / Pop block on both
     sides), the host calls, and the chip's wiring (pads, the 2-flop
     synchronisers, the nets a port sees, clock-out and lanes routing).

   One [step] is one 60 MHz cycle c:
   1. pin_s of every pin is its wire 2 cycles ago (the synchroniser);
      port outputs and entry levels are functions of the state;
   2. each instance's thread runs its statements in zero time until it
      blocks (core.ml); port commands (one bus command a port a cycle,
      plus taking the result), entry clears, channel ops are made;
   3. ports and entries step (Port_spec / Cond_spec) on this cycle's
      inputs; the synchronisers shift in this cycle's wires.
   So an event at c is on the pad at c + 1, and a read at r sees the pad
   at r - 2 (core.ml).

   How core constructs map onto the port (the interpreter's choices):
   - a port's timer is 16 bits (Port_spec w = 16, no tick), so a Rate's
     a and b and a Seg's len are exact up to 65536 cycles (the chip's
     12-bit timer and tick are the target's matter); the port has F8 (a
     Put never waits on an unread result) and lanes (Port_spec.default);
   - Config sets the port's registers at once (it blocks while busy),
     and the pin takes the idle level and drive; a load-time Config
     (Core.Load) also sets them at create (the pin's level from before
     cycle 0);
     Nets: 0 the Clock_in clock pin, 1 the read_from pin, 2 the until
     entry's L (its LUT output, bchip), 3 a following segment's entry's L;
   - Put: one bus command; with At t, the barrel's delay segment
     (Port_spec.at_seg: the item's first level on the pad exactly at t;
     late if t - now is not in 5..4098), then the item; the Put ends when
     the item is accepted;
   - Seg len 0: a 1-cycle segment with last (its level holds; the next
     item starts as from idle, no underrun);
   - msb words: Bisa_sem's out_word / align (wire order LSB first); a
     hunting word's pattern goes through out_word too (tport: the last n
     reads, newest at bit 0); lanes words (n a multiple of 4, msb): the
     value's top nibble first, a result's n bits as read, first at the top;
   - Abort (Port p): STOP, its flags cleared at once; Abort (Cond c):
     fired cleared at once (a rise in that cycle is kept);
   - a statement's events are levels this cycle: Taken p = txr, Result p
     = rxv (and not taken this cycle), Flag p = a flag set;
   - Get: takes the result in the first cycle it is there (Window.take's
     start; CORE_TAKE=late: Window.take's end);
   - Wait's deadline: Within d fires at now + d (Window.within's lower
     end), At_t r at Window.at_t (r mod 2^16 within [now, now + 2^15), else
     at once: the RTL's signed compare); events
     win over the deadline in the same cycle;
   - On: before each statement (and each retry of a blocked one), the
     first armed event that holds disarms and jumps;
   - blocks fall through to the next block when their statements end;
   - [?jitter] is accepted and ignored: the core has no costs.

   Speed (r5-w8c), the same definitions: values are Ibits (ibits.ml:
   Comb.S over native ints, Bits' operators; the interface stays Bits);
   a port's step that repeats the last one (a fixed point, or a running
   timer: step_port) and an entry's fixed point (step_entry) are not
   computed again, and a port's outputs and the pins are computed once
   per state. CORE_MEMO_CHECK=1 computes every skipped step and fails on
   a difference. *)
open Protodsl
module R = Protointerp.Interp
module B = Hardcaml.Bits
(* the values inside: Hardcaml.Comb.S over native ints (ibits.ml), the
   same operators as Bits; the interface (interp.mli's) stays Bits *)
module I = Ibits
module Port_spec = Js_asic.Port_spec
module PS = Port_spec.Make (I)
module CS = Js_asic.Cond_spec.Make (I)
module Sem = Js_asic.Bisa_sem.Make (I)
module Tport = Js_asic.Tport

type out = R.out = { value : bool; enable : bool }
type status = R.status = Idle | Busy | Done | Failed of int | Stopped

exception Unsupported of string
exception Timing_violation of string

let unsupported fmt = Printf.ksprintf (fun s -> raise (Unsupported s)) fmt

(* ==== the thread's rules, over a domain ==== *)

(* a hook's answer: done (with its value), or blocked (retried in the
   next cycle with this state) *)
type ('a, 'b) outcome = Go of 'a | Blocked of 'b

module type D = sig
  module V : Hardcaml.Comb.S

  type ctx (* the instance: its ports, entries, channels, the time *)
  type blocked (* a blocked statement's state, kept while it waits *)

  val decide : ctx -> V.t -> bool (* a branch on a 1-bit value *)
  val where : ctx -> string (* for messages: the instance, the cycle *)
  val show : V.t -> string

  (* the leaves *)
  val pin : ctx -> Core.pin -> V.t (* 1 bit: the level as a port reads it *)
  val event : ctx -> Core.event -> V.t (* 1 bit: the event's level now *)
  val armed : ctx -> Core.event -> V.t (* the same, as an armed On tests it before a statement *)

  (* the statements outside the thread; [b]: the state the statement
     blocked with last cycle (None: its first try); [ev] evaluates an
     expression of the thread *)
  val config : ctx -> blocked option -> Core.pin -> Core.coder -> ev:(Core.expr -> V.t) -> (unit, blocked) outcome
  val put : ctx -> blocked option -> Core.pin -> Core.item -> at:V.t option -> ev:(Core.expr -> V.t) -> (unit, blocked) outcome
  val get : ctx -> blocked option -> Core.pin -> int -> (V.t, blocked) outcome (* the n-bit read, 16 bits *)
  val abort : ctx -> blocked option -> [ `Port of Core.pin | `Cond of Core.cond ] -> (unit, blocked) outcome

  (* [fired]: one of the Wait's events holds (the rules pick which) *)
  val wait : ctx -> blocked option -> fired:bool -> [ `Within of int | `At of V.t ] option -> ([ `Event | `Deadline ], blocked) outcome
  val push : ctx -> blocked option -> Core.chan -> V.t -> (unit, blocked) outcome
  val pop : ctx -> blocked option -> Core.chan -> (V.t, blocked) outcome
  val stamp : ctx -> V.t (* a cycle >= now, 16 bits *)
end

module Make (D : D) = struct
  module V = D.V
  module E = Core_eval.Make (V)

  type thread = {
    pr : Core.process;
    regs : (int, V.t) Hashtbl.t;
    tables : (int, V.t array) Hashtbl.t;
    mutable pc : Core.stmt list;
    mutable blocks : Core.block list;
    mutable cur : Core.label; (* the block the pc is in (for the fall through) *)
    mutable status : status;
    mutable armed : (Core.event * Core.label) list;
    mutable blocked : D.blocked option; (* the head statement's, while it blocks *)
    mutable pending : Core.transaction option; (* a start, from the next cycle *)
  }

  let thread pr = { pr; regs = Hashtbl.create 16; tables = Hashtbl.create 4; pc = []; blocks = []; cur = ""; status = Idle; armed = []; blocked = None; pending = None }
  let k16 v = V.of_int ~width:16 (v land 0xFFFF)
  let reg th (r : Core.reg) = Option.value ~default:(k16 0) (Hashtbl.find_opt th.regs r.r_id)
  let set_reg th (r : Core.reg) v = Hashtbl.replace th.regs r.r_id (E.set r v)

  let table th (tb : Core.table) =
    match Hashtbl.find_opt th.tables tb.t_id with
    | Some a -> a
    | None ->
        let a = Array.init tb.t_len (fun i -> match tb.t_init with Some a when i < Array.length a -> k16 a.(i) | _ -> k16 0) in
        Hashtbl.replace th.tables tb.t_id a;
        a

  (* an element (past the end: 0), a store (past the end: none), at any index *)
  let idx a (i : V.t) =
    let n = Array.length a in
    if n = 0 then k16 0 else V.(mux2 (i <:. n) (if n = 1 then a.(0) else mux (sel_bottom i (max 1 (Base.Int.ceil_log2 n))) (Array.to_list a)) (k16 0))

  let store a (i : V.t) v = Array.iteri (fun k x -> a.(k) <- V.(mux2 (i ==:. k) v x)) a

  let eval cx th (x : Core.expr) =
    E.eval ~leaf:{ Core_eval.reg = reg th; idx = (fun tb i -> idx (table th tb) i); pin = D.pin cx; ev = D.event cx } x

  let truth cx v = D.decide cx V.(v <>:. 0)
  let holds cx e = D.decide cx (D.event cx e)

  let block_of th l =
    match List.find_opt (fun (b : Core.block) -> b.name = l) th.blocks with Some b -> b.body | None -> unsupported "%s: no block %s" th.pr.pr_name l

  (* the block after block l (fall through) *)
  let after th l =
    let rec go = function (b : Core.block) :: (b' :: _ as rest) -> if b.name = l then Some b' else go rest | _ -> None in
    go th.blocks

  let jump th l =
    th.pc <- block_of th l;
    th.cur <- l;
    th.blocked <- None

  type res = Next | Block | Jump of Core.label | Ended of status

  let blk th = function Go x -> th.blocked <- None; Some x | Blocked b -> th.blocked <- Some b; None

  let exec cx th (s : Core.stmt) : res =
    let ev = eval cx th in
    let b = th.blocked in
    let go o k = match blk th o with Some x -> k x | None -> Block in
    match s with
    | Set (r, e) -> set_reg th r (ev e); Next
    | Store (tb, i, e) ->
        let i = ev i in
        store (table th tb) i (ev e);
        Next
    | Crc (r, hi, c, e, n) ->
        let lo, h = E.crc c ~state:(reg th r) ~state1:(Option.map (reg th) hi) (ev e) n in
        set_reg th r lo;
        Option.iter (fun q -> set_reg th q h) hi;
        Next
    | If (c, a, b) ->
        th.pc <- (if truth cx (ev c) then a else b) @ List.tl th.pc;
        Next
    | Goto l -> Jump l
    | Config (p, c) -> go (D.config cx b p c ~ev) (fun () -> Next)
    | Put (p, item, at) -> go (D.put cx b p item ~at:(Option.map (reg th) at) ~ev) (fun () -> Next)
    | Get (p, r, n) -> go (D.get cx b p n) (fun v -> set_reg th r v; Next)
    | Abort a -> go (D.abort cx b a) (fun () -> Next)
    | Wait (evs, dl) ->
        (* the first event that holds; in one cycle an event wins over the deadline *)
        let fired = List.find_opt (fun (e, _) -> holds cx e) evs in
        let dlv = Option.map (fun (t, _) -> match t with Core.Within d -> `Within d | At_t r -> `At (reg th r)) dl in
        go (D.wait cx b ~fired:(fired <> None) dlv) (fun w ->
            let l = match (w, fired, dl) with `Event, Some (_, l), _ -> l | `Deadline, _, Some (_, l) -> l | _ -> None in
            match l with Some l -> Jump l | None -> Next)
    | On l -> th.armed <- l; Next
    | Push (c, e) -> go (D.push cx b c (ev e)) (fun () -> Next)
    | Pop (c, r) -> go (D.pop cx b c) (fun v -> set_reg th r v; Next)
    | Stamp r -> set_reg th r (D.stamp cx); Next
    | End None -> Ended Done
    | End (Some e) -> Ended (Failed e)

  let max_steps = 100_000

  (* CORE_DEBUG=1: each statement run, to stderr *)
  let debug = Sys.getenv_opt "CORE_DEBUG" <> None
  let debug_regs = match Sys.getenv_opt "CORE_DEBUG_REGS" with Some l -> String.split_on_char ',' l | None -> []

  let show_stmt (s : Core.stmt) =
    match s with
    | Set (r, _) -> "Set " ^ r.r_name
    | Store (tb, _, _) -> "Store " ^ tb.t_name
    | Crc (r, _, _, _, _) -> "Crc " ^ r.r_name
    | If _ -> "If"
    | Goto l -> "Goto " ^ l
    | Config (p, _) -> "Config " ^ p.p_name
    | Put (p, Word _, at) -> "Put word " ^ p.p_name ^ if at <> None then " at" else ""
    | Put (p, Seg _, at) -> "Put seg " ^ p.p_name ^ if at <> None then " at" else ""
    | Get (p, r, n) -> Printf.sprintf "Get %s %s %d" p.p_name r.r_name n
    | Abort (`Port p) -> "Abort " ^ p.p_name
    | Abort (`Cond c) -> Printf.sprintf "Abort cond %d" c.k
    | Wait _ -> "Wait"
    | On l -> Printf.sprintf "On %d" (List.length l)
    | Push (c, _) -> "Push " ^ c.c_name
    | Pop (c, r) -> "Pop " ^ c.c_name ^ " " ^ r.r_name
    | Stamp r -> "Stamp " ^ r.r_name
    | End _ -> "End"

  (* a transaction begins (from a start) *)
  let begin_ th (tr : Core.transaction) =
    th.blocks <- tr.blocks;
    th.armed <- [];
    th.status <- Busy;
    th.blocked <- None;
    th.pc <- (match tr.blocks with b :: _ -> b.body | [] -> []);
    th.cur <- (match tr.blocks with b :: _ -> b.name | [] -> "")

  (* the thread's statements in zero time, until one blocks or it ends *)
  let run cx th =
    (match th.pending with Some tr -> th.pending <- None; begin_ th tr | None -> ());
    let n = ref 0 in
    let rec go () =
      incr n;
      if !n > max_steps then raise (Timing_violation (Printf.sprintf "%s: %d statements in a cycle (a loop with no blocking statement)" (D.where cx) max_steps));
      match List.find_opt (fun (e, _) -> D.decide cx (D.armed cx e)) th.armed with
      | Some ((_, l) as a) ->
          (* On: the entry disarms, the running statement is cut off *)
          th.armed <- List.filter (fun x -> x != a) th.armed;
          jump th l;
          go ()
      | None -> (
          match th.pc with
          | [] -> (match after th th.cur with Some b -> th.cur <- b.name; th.pc <- b.body; go () | None -> th.status <- Done)
          | s :: rest -> (
              let r = exec cx th s in
              if debug then
                Printf.eprintf "%s %s: %s%s\n" (D.where cx) (show_stmt s)
                  (match r with Next -> "next" | Block -> "block" | Jump l -> "-> " ^ l | Ended _ -> "end")
                  (String.concat "" (List.map (fun (r : Core.reg) -> if List.mem r.r_name debug_regs then Printf.sprintf " %s=%s" r.r_name (D.show (reg th r)) else "") th.pr.regs));
              match r with
              | Next -> (match s with If _ -> () | _ -> th.pc <- rest); go ()
              | Block -> ()
              | Jump l -> jump th l; go ()
              | Ended st -> th.status <- st; th.pc <- []; th.armed <- []))
    in
    if th.status = Busy then go ()
end

(* ==== the chip (the concrete domain) ==== *)

let pins = 24
let index = R.index
let resolve = R.resolve
let default_jitter : (int * int) option ref = ref None
let jitter_of_string = R.jitter_of_string

(* [lo]: a cascade pair's low entry (Cond_spec.pair: a Held past one
   entry's reach); [cfg] / [cs] are then its high entry, the cond's *)
type entry = { cond : Core.cond; cfg : CS.cfg; mutable cs : CS.state; mutable clr_fired : bool; mutable lo : (CS.cfg * CS.state) option; mutable efix : (I.t * I.t * I.t) option (* step_entry *) }

(* what the last step of a port showed (step_port) *)
type memo =
  | No
  | Fixed of PS.state * PS.inputs (* step s i = s *)
  | Count of PS.state * PS.inputs * I.t (* step s i = s with gcnt + 1, while gcnt is not this target *)

type port = {
  pin : Core.pin;
  phys : int;
  uo : bool;
  mutable pp : Port_spec.params;
  mutable st : PS.state;
  mutable po : PS.outputs; (* PS.outputs pp st: set with st (set_st) *)
  mutable memo : memo; (* step_port *)
  mutable bank : I.t list;
  mutable coder : Core.coder option;
  mutable follow : entry option; (* the entry a following segment follows *)
  (* this cycle *)
  mutable cmd : (int * int * int) option; (* op, f, wd *)
  mutable rd : bool;
  mutable bit : int; (* the longest bit (a + b) a Rate or Clock_out Config gave it: e2e's line tolerance (W10a) *)
}

type chan = { ch : Core.chan; q : int Queue.t; mutable overflow : bool; mutable underrun : bool; elt : int (* the host's element: words (Core.Host) *) }

(* the chip's pads and time *)
type io = {
  mutable cycle : int;
  wire1 : bool array; (* the wires a cycle ago *)
  wire2 : bool array; (* two cycles ago: pin_s *)
  conflicts : bool array;
}

(* an instance as the thread's rules see it *)
type cx = { name : string; io : io; ports : port list; entries : entry list; chans : chan list; take_lag : int option (* the image's Window.take lag *) }

let b1 = I.of_bool
let bi w v = I.of_int ~width:w v
let tb = I.to_bool
let pin_s (io : io) phys = io.wire2.(phys)

let find_port cx (p : Core.pin) =
  match List.find_opt (fun pt -> pt.pin.p_id = p.p_id) cx.ports with Some x -> x | None -> unsupported "%s: pin %s has no port" cx.name p.p_name

let find_entry cx (c : Core.cond) =
  match List.find_opt (fun e -> e.cond.k = c.k) cx.entries with Some x -> x | None -> unsupported "%s: no entry %d" cx.name c.k

let find_chan cx (c : Core.chan) =
  match List.find_opt (fun x -> x.ch.c_id = c.c_id) cx.chans with Some x -> x | None -> unsupported "%s: no channel %s" cx.name c.c_name

let entry_level e = tb (CS.out e.cfg e.cs)
(* a port's outputs are functions of its state: computed once per state *)
let set_st pt s = pt.st <- s; pt.po <- PS.outputs pt.pp s; pt.memo <- No
let pout pt = pt.po
let port_result pt = tb (pout pt).rxv && not pt.rd && pt.cmd <> Some (Tport.op_stop, 0, 0)
let port_room pt = tb (pout pt).txr && pt.cmd = None

let event_level cx (ev : Core.event) =
  match ev with
  | Fired c -> tb (find_entry cx c).cs.fired
  | Level c -> entry_level (find_entry cx c)
  | Taken p -> port_room (find_port cx p)
  | Result p -> port_result (find_port cx p)
  | Flag p -> I.to_int (pout (find_port cx p)).flags <> 0
  | Data c -> not (Queue.is_empty (find_chan cx c).q)
  | Room c ->
      let ch = find_chan cx c in
      Queue.length ch.q < ch.ch.depth

(* ---- the coder as port registers ---- *)

let edge_bits (e : Core.edge) =
  match e with Rise -> 1 lsl Tport.m_erise | Fall -> 1 lsl Tport.m_efall | Both -> (1 lsl Tport.m_erise) lor (1 lsl Tport.m_efall)

let is_nrz (c : Linecoder.t) = c.name = "nrz" && not c.inv
let lanes_on (pt : port) = match pt.coder with Some c -> c.lanes <> [] | None -> false

(* A coder's port registers (tport.ml section 2; Port_spec's state): the
   one definition the interpreter (below) and the validator
   (verif/cert/cc.ml, which compares the ISA's PCFG writes with it) use.
   Nets as the interpreter wires them (0 the Clock_in clock, 1 the
   read_from pin, 2 the until entry, 3 a following segment's entry); the
   timer's phases as the coder gives them: [`Rate (a, b)] expressions (the
   caller evaluates them), or constant cycles. *)
type cregs = { mode : int; xr : int; xc : int; xu : int; xcd : int; phases : [ `Rate of Core.expr * Core.expr | `K of int * int ]; alt : (Core.expr * Core.expr) option (* x10 a2, x11 b2 *) }

let coder_regs ~where (c : Core.coder) =
  (if c.lanes <> [] then
     let bad why = unsupported "%s: lanes %s" where why in
     if List.length c.lanes <> 3 then bad "(not 3 more pins)";
     if not (is_nrz c.code) then bad "with a code";
     if c.od then bad "with od";
     if not c.msb then bad "(lanes go MSB first: msb)";
     if c.hunt || c.until <> None || c.start_on <> None || c.resync <> None then bad "with hunt / until / start_on / resync";
     match c.timing with Rate _ | Clock_out _ -> () | _ -> bad "(timing: Rate or Clock_out)");
  (* a coded line's Released idle is High (the pull-up; core.ml): idle_lvl
     1, not driven, the coder's fresh level (compile/core's rule too) *)
  let rel_high = c.idle = Released && not (is_nrz c.code) in
  let level_bits = match c.idle with Low -> 1 lsl Tport.m_idle_drv | High -> (1 lsl Tport.m_idle_drv) lor (1 lsl Tport.m_idle_lvl) | Released -> if rel_high then 1 lsl Tport.m_idle_lvl else 0 in
  let od = if c.od then 1 lsl Tport.m_od else 0 in
  let edges = ref None in
  let want e = match !edges with None -> edges := Some e | Some e' when e' = e -> () | Some _ -> unsupported "%s: two edge selections" where in
  let timing_mode, phases, xc =
    match c.timing with
    | Rate { a; b; alt } -> ((match alt with Some { on_one = true; _ } -> 1 lsl Tport.m_altr | _ -> 0), `Rate (a, b), 0)
    | Clock_in { sample; hold; _ } ->
        if sample = Both then unsupported "%s: Clock_in on both edges" where;
        want sample;
        (1 lsl Tport.m_ck, `K (hold, 1), 0)
    | Clock_out { a; b; cpol; cpha; od_clock; _ } ->
        (0, `Rate (a, b), 1 lor (Bool.to_int cpol lsl 1) lor (Bool.to_int cpha lsl 2) lor (Bool.to_int od_clock lsl 3))
    | Edges e ->
        want e;
        (1 lsl Tport.m_stamp, `K (1, 1), 0)
  in
  let es = match c.start_on with Some e -> want e; 1 lsl Tport.m_es | None -> 0 in
  let rsy = match c.resync with Some e -> want e; 1 lsl Tport.m_rsy | None -> 0 in
  let hs = if c.hunt then 1 lsl Tport.m_hs else 0 in
  let ln = if c.lanes <> [] then 1 lsl Tport.m_lanes else 0 in
  (* an idle that follows (core.ml): net 3, the entry's L; driven *)
  let ifol =
    match c.follow with
    | None -> 0
    | Some f ->
        if not (Core.net_ok f) then unsupported "%s: an idle that follows cond %d, not Plain (Core.net_ok)" where f.k;
        if c.idle = Released then unsupported "%s: an idle that follows with idle Released (it drives: Low or High)" where;
        if c.lanes <> [] then unsupported "%s: an idle that follows with lanes" where;
        1 lsl Tport.m_ifol
  in
  let eb = match !edges with Some e -> edge_bits e | None -> 0 in
  (* edges with read_from: from the read pin (net 1, nsel), as core_lower
     configures it: the port's own pin may be an output the chip does not
     sense *)
  let nsel = match (c.read_from, c.timing) with Some _, (Rate _ | Clock_out _) when es lor rsy <> 0 -> (1 lsl Tport.m_nsel) lor (1 lsl Tport.m_csel) | _ -> 0 in
  let mode = level_bits lor od lor timing_mode lor es lor rsy lor hs lor ln lor eb lor nsel lor ifol in
  let xcd = if is_nrz c.code then 0 else Linecoder.port_word c.code in
  let xr = match c.read_from with Some _ -> 1 lor (1 lsl 1) | None -> 0 in
  let xu = match c.until with Some _ -> 1 lor (2 lsl 1) | None -> 0 in
  let alt = match c.timing with Rate { alt = Some { a2; b2; _ }; _ } -> Some (a2, b2) | _ -> None in
  if alt <> None && c.lanes <> [] then unsupported "%s: a second rate pair with lanes" where;
  { mode; xr; xc; xu; xcd; phases; alt }

(* the entry a port's net 3 is (a Seg Follow's, an idle's: one a port) *)
let set_follow cx pt (f : Core.cond option) =
  match f with
  | None -> ()
  | Some c ->
      let e = find_entry cx c in
      (match pt.follow with Some e' when e' != e -> unsupported "%s %s: two follow entries (tport has one net 3)" cx.name pt.pin.p_name | _ -> ());
      pt.follow <- Some e

(* the interpreter's port under a coder (core.ml's: a 16-bit timer, no
   tick; the coder's state bits and rows), and the pin's level and drive
   a Config puts it at (its idle; a coded line's Released is High): the
   one definition configure below and the line lemmas (verif/spec/
   line_core.ml) use *)
let port_params (c : Core.coder) =
  { (if is_nrz c.code then { Port_spec.default with sb = 2; rows = 4 } else { Port_spec.default with sb = Linecoder.sb_of c.code; rows = 1 lsl Linecoder.sb_of c.code }) with w = 16; tk = 0 }

let idle_pin (c : Core.coder) =
  let rel_high = c.idle = Released && not (is_nrz c.code) in
  (c.idle = High || rel_high, c.idle <> Released)

let configure cx pt (c : Core.coder) ~ev =
  let ev x = I.to_int (ev x) in
  let r = coder_regs ~where:(cx.name ^ " " ^ pt.pin.p_name) c in
  let a, b = match r.phases with `Rate (a, b) -> (ev a, ev b) | `K (a, b) -> (a, b) in
  let a2, b2 = match r.alt with Some (a2, b2) -> (ev a2, ev b2) | None -> (0, 1) in
  let pp = port_params c in
  let lvl, drv = idle_pin c in
  let bank =
    List.init pp.rows (fun s -> if (not (is_nrz c.code)) && s < Linecoder.states c.code then I.of_bits (Linecoder.row_bits c.code s) else I.zero (Linecoder.row_w ~sb:pp.sb))
  in
  let w16 v = if v < 1 || v > 65536 then unsupported "%s: a timer phase of %d cycles" cx.name v else bi 16 (v land 0xFFFF) in
  let st = pt.st in
  pt.pp <- pp;
  pt.bank <- bank;
  (match c.until with Some u when not (Core.net_ok u) -> unsupported "%s: until on cond %d, not Plain (Core.net_ok: a net is the entry's LUT output)" cx.name u.k | _ -> ());
  pt.coder <- Some c;
  set_follow cx pt c.follow;
  (* a line's bit; not a segment pin's 1-cycle coder (Lib_clocked.seg_pin: rate 1 1) *)
  (match c.timing with Rate _ | Clock_out _ when a + b > 2 -> pt.bit <- max pt.bit (a + b) | _ -> ());
  set_st pt @@ { st with mode = bi 16 r.mode; xr = bi 3 r.xr; xc = bi 4 r.xc; xu = bi 3 r.xu; xcd = bi 11 r.xcd; a = (if a = 0 then I.zero 16 else w16 a); b = w16 b;
             a2 = (if a2 = 0 then I.zero 16 else w16 a2); b2 = w16 b2;
             cs = I.uresize st.cs pp.sb;
             (* the pin takes the coder's idle level and drive at once (the
                port is idle: Config blocks while busy). tport's mode write
                does not move the pin (it moves at the next event): the
                compiler adds what makes it so *)
             glvl = b1 lvl; glane = I.repeat (b1 (c.idle = High)) 3; gdrv = b1 drv }

(* ---- port commands ---- *)

(* The bus commands a statement makes (tport.ml section 2: f, wd), over
   any Comb.S: the one definition the interpreter (Bits, below) and the
   validator (verif/cert/cc.ml, Smt_comb) both use. [item]: a Put's item
   command (f, wd) on a port under [coder] ([lanes]: its lanes are on),
   the word's value [v], its count [n] (1..16), a segment's length [len],
   [follow]: a following segment's (its entry is the caller's);
   [result]: what a Get of n bits returns from the port's result q. *)
module Cmd (C : Hardcaml.Comb.S) = struct
  module Sm = Js_asic.Bisa_sem.Make (C)

  let fl k b = if b then 1 lsl k else 0

  let item ~where ~(coder : Core.coder option) ~lanes (item : Core.item) ~(v : C.t) ~n ~(len : C.t) ~follow =
    match item with
    | Word { drive; read; check; rep; last; raw; alt; _ } ->
        if n < 1 || n > 16 then unsupported "%s: a word of %d bits" where n;
        (match coder with
        | Some { timing = Rate { alt = Some _; _ }; _ } -> ()
        | _ -> if alt then unsupported "%s: an alt word on a coder without a second rate pair" where);
        (* a shadow word (core.ml): not repeating, not on a hunt (tport's legal use) *)
        if check = `Mon && (not drive) && (rep || match coder with Some c -> c.hunt | None -> false) then
          unsupported "%s: a shadow word (drive false, check Mon) with rep or on a hunting coder" where;
        let flags =
          fl Tport.f_tx drive lor fl Tport.f_keep read lor fl Tport.f_last last lor fl Tport.f_rep rep lor fl Tport.f_mon (check = `Mon)
          lor fl Tport.f_arb (check = `Arb) lor fl Tport.f_raw raw lor fl Tport.f_alt alt
        in
        if lanes then (
          (* 4 bits a cell, the value's top nibble first *)
          if n mod 4 <> 0 then unsupported "%s: a lanes word of %d bits (4 a cell)" where n;
          if check <> `No || raw then unsupported "%s: a lanes word with a check or raw" where;
          (((n / 4) - 1) lor flags, C.(sll v (16 - n))))
        else
          let msb = match coder with Some c -> c.msb | None -> false in
          let hunting = match coder with Some c -> c.hunt && read && not drive | None -> false in
          (* a hunting word on a coded line: tport compares cells, the
             pattern's bits flipped as the code reads them (Linecoder.hunt_flip) *)
          let v =
            match coder with
            | Some c when hunting && not (is_nrz c.code) -> (
                match Linecoder.hunt_flip c.code with
                | Some true -> C.(v ^: of_int ~width:16 ((1 lsl n) - 1))
                | Some false -> v
                | None -> unsupported "%s: a hunt on code %s (not one cell a bit)" where c.code.name)
            | _ -> v
          in
          (* a hunting word's pattern (the word's bit order) as tport hs
             compares it: the newest read at bit 0, the wire order reversed *)
          let wd = Sm.out_word ~msb:(C.of_bool (if hunting then not msb else msb)) ~n:(C.of_int ~width:5 n) v in
          ((n - 1) lor flags, wd)
    | Seg { level; _ } ->
        (* a coded line's Released segment is High (the pull-up), as its idle *)
        let rel_high = match coder with Some c -> not (is_nrz c.code) | None -> false in
        let lvl, drv = match level with `Low -> (false, true) | `High -> (true, true) | `Released -> (rel_high, false) | `Follow _ -> (false, true) in
        let zero = C.(len ==:. 0) in
        (* len 0: a 1-cycle segment with last (its level holds) *)
        let last = match C.to_constant zero |> Hardcaml.Constant.to_int with 1 -> true | _ -> false | exception _ -> unsupported "%s: a segment of a run-time length 0 or not" where in
        let f = fl Tport.f_seg true lor fl Tport.f_keep lvl lor fl Tport.f_tx drv lor fl Tport.f_last last lor fl Port_spec.f_follow follow in
        (f, if last then C.of_int ~width:16 1 else len)

  let result ~(coder : Core.coder option) ~lanes ~n (q : C.t) =
    if lanes then C.uresize (C.sel_bottom q n) 16
    else
      let msb = match coder with Some c -> c.msb | None -> false in
      Sm.align ~msb:(C.of_bool msb) ~raw:C.gnd ~n:(C.of_int ~width:5 n) q
end

module CmdI = Cmd (I)

let put_cmd cx pt (item : Core.item) ~ev =
  let where = cx.name in
  match item with
  | Word { v; n; _ } ->
      let n = I.to_int (ev n) in
      let f, wd = CmdI.item ~where ~coder:pt.coder ~lanes:(lanes_on pt) item ~v:(ev v) ~n ~len:(I.zero 16) ~follow:false in
      (f, I.to_int wd)
  | Seg { level; len } ->
      let len = ev len in
      if I.to_int len > 65535 then unsupported "%s: a segment of %d cycles" cx.name (I.to_int len);
      let follow =
        match level with
        | `Follow c -> if not (Core.net_ok c) then unsupported "%s: Seg Follow of cond %d, not Plain (Core.net_ok)" cx.name c.k; pt.follow <- Some (find_entry cx c); true
        | _ -> false
      in
      let f, wd = CmdI.item ~where ~coder:pt.coder ~lanes:false item ~v:(I.zero 16) ~n:1 ~len ~follow in
      (f, I.to_int wd)

module Concrete = struct
  module V = I

  type ctx = cx

  (* Wait: the cycle it began; Put At: its delay segment written; Get: the
     cycle its result was there (CORE_TAKE=late) *)
  type blocked = Wait_from of int | At_written | Take_from of int | Retry

  (* where in Core.Window.take a Get ends: at its start (the default, the
     earliest), or at its end (CORE_TAKE=late: the latest take the target
     may make, for the e2e reference's sensitivity to it) *)
  let take_late = Sys.getenv_opt "CORE_TAKE" = Some "late"

  let decide _ v = tb v
  let where cx = Printf.sprintf "%d %s" cx.io.cycle cx.name
  let show v = Printf.sprintf "%x" (I.to_int v)
  let pin cx p = b1 (pin_s cx.io (find_port cx p).phys)
  let event cx e = b1 (event_level cx e)
  let armed = event

  let config cx _ p c ~ev =
    let pt = find_port cx p in
    if tb (pout pt).busy || pt.cmd <> None then Blocked Retry else (configure cx pt c ~ev; Go ())

  let put cx b p item ~at ~ev =
    let pt = find_port cx p in
    if not (port_room pt) then Blocked (Option.value b ~default:Retry)
    else
      match at with
      | Some t when b <> Some At_written ->
          let f, wd = PS.at_seg ~t ~now:(bi 16 (cx.io.cycle land 0xFFFF)) ~busy:(pout pt).busy ~lvl:pt.st.glvl ~drv:pt.st.gdrv in
          pt.cmd <- Some (Tport.op_item, I.to_int f, I.to_int (I.sel_bottom wd 16));
          Blocked At_written
      | _ ->
          let f, wd = put_cmd cx pt item ~ev in
          pt.cmd <- Some (Tport.op_item, f, wd);
          Go ()

  let get cx b p n =
    let pt = find_port cx p in
    if not (port_result pt) then Blocked Retry
    else
      let from = match b with Some (Take_from c) -> c | _ -> cx.io.cycle in
      if take_late && cx.io.cycle < snd (Core.Window.take ?lag:cx.take_lag ~now:from ()) then Blocked (Take_from from)
      else (
        pt.rd <- true;
        Go (CmdI.result ~coder:pt.coder ~lanes:(lanes_on pt) ~n (pout pt).q))

  let abort cx _ = function
    | `Port p ->
        let pt = find_port cx p in
        if pt.cmd <> None && pt.cmd <> Some (Tport.op_stop, 0, 0) then Blocked Retry
        else (
          pt.cmd <- Some (Tport.op_stop, 0, 0);
          set_st pt @@ { pt.st with gfl = I.zero 5 };
          Go ())
    | `Cond c ->
        let e = find_entry cx c in
        e.cs <- { e.cs with fired = I.gnd };
        e.efix <- None;
        e.clr_fired <- true;
        Go ()

  let wait cx b ~fired dl =
    let now = cx.io.cycle in
    let from = match b with Some (Wait_from f) -> f | _ -> now in
    if fired then Go `Event
    else
      let due =
        match dl with
        | None -> false
        | Some (`Within d) -> now >= fst (Core.Window.within ~now:from d)
        | Some (`At r) ->
            let r = I.to_int r in
            if now = from && not (Core.Window.at_t_ok ~now:from r) then
              Printf.eprintf "Core_interp: cycle %d: an At_t deadline %d outside [now, now + 2^15) (Window.at_t): reached at once\n%!" from r;
            now >= Core.Window.at_t ~now:from r
      in
      if due then Go `Deadline else Blocked (Wait_from from)

  let push cx _ c v =
    let ch = find_chan cx c in
    if Queue.length ch.q >= ch.ch.depth then Blocked Retry else (Queue.add (I.to_int v land 0xFFFF) ch.q; Go ())

  let pop cx _ c =
    let ch = find_chan cx c in
    if Queue.is_empty ch.q then Blocked Retry else Go (bi 16 (Queue.take ch.q))

  let stamp cx = bi 16 (cx.io.cycle land 0xFFFF)
end

module T = Make (Concrete)

type inst = { cx : cx; pr : Core.process; th : T.thread }

type t = {
  insts : inst list;
  io : io;
  agree : (int, bool * bool) Hashtbl.t; (* a shared clock pin: the level and enable its data ports last agreed on *)
  mutable outs : out array option; (* the pins (outputs): functions of the state, which only [step] changes *)
  driver : string option array; (* each pin's one driving instance (Core.Wiring.driver) *)
}

let reg_get inst (r : Core.reg) = I.to_int (T.reg inst.th r)

(* ---- placement (the one definition: Core_interp, Core_barrel) ----
   A core pin's chip pin is the old instance's pin of its name. A core pin
   [p ^ "_from"] the instance does not place is the source of the
   program's copy (not inverted) onto p's chip pin: the old chip copy, as
   the core process's own (its idle follows that pin: Core.coder
   [follow], C1). [placement] gives the old pin (None for a copy's
   source) and the chip pin. *)
let copy_from = "_from"

let placement ~(copies : Ir.copy list) (ii : Ir.instance) name =
  let at n = List.find_opt (fun ((q : Ir.pin), _) -> q.pin_name = n) ii.pins in
  match at name with
  | Some (q, ph) -> Some (Some q, ph)
  | None -> (
      let n = String.length name and k = String.length copy_from in
      if n <= k || String.sub name (n - k) k <> copy_from then None
      else
        match at (String.sub name 0 (n - k)) with
        | Some (_, ph) -> List.find_map (fun (c : Ir.copy) -> if c.pin = ph && not c.inverted then Some (None, c.from) else None) copies
        | None -> None)

(* the copies a core version runs: those whose target some instance's
   core process reads the source of as [p ^ "_from"] *)
let copy_run ~(lookup : Ir.instance -> Core.process option) (prog : Ir.program) (c : Ir.copy) =
  List.exists
    (fun (ii : Ir.instance) ->
      match lookup ii with
      | None -> false
      | Some pr -> List.exists (fun ((p : Core.pin), _) -> match placement ~copies:[ c ] ii p.p_name with Some (None, _) -> true | _ -> false) pr.pins)
    prog.instances

(* ---- create ---- *)

(* [insts]: each instance's name, process, its pins' chip pins (index, by
   pin name; None: not placed), a channel's host element in words, and its
   image's Window.take lag *)
let create_placed (insts : (string * Core.process * (string -> int option) * (string -> int) * int option) list) =
  let io = { cycle = 0; wire1 = Array.make pins true; wire2 = Array.make pins true; conflicts = Array.make pins false } in
  let insts =
    List.map
      (fun (iname, (pr : Core.process), at, elt_words, take_lag) ->
        let ports =
          List.map
            (fun ((p : Core.pin), _dir) ->
              match at p.p_name with
              | None -> unsupported "%s: pin %s is not placed" iname p.p_name
              | Some phys ->
                  let pp = { Port_spec.default with w = 16; tk = 0; sb = 2; rows = 4 } in
                  { pin = p; phys; uo = phys >= 8 && phys < 16; pp; st = PS.reset pp; po = PS.outputs pp (PS.reset pp); memo = No; bank = List.init 4 (fun _ -> I.zero (Linecoder.row_w ~sb:2));
                    coder = None; follow = None; cmd = None; rd = false; bit = 0 })
            pr.pins
        in
        let entries =
          List.map
            (fun (c : Core.cond) ->
              match (Js_asic.Cond_spec.pair c.mode, c.mode) with
              | Some _, Held t ->
                  let lo, hi = CS.pair_cfg ~lut:c.lut t in
                  { cond = c; cfg = hi; cs = CS.reset; clr_fired = false; lo = Some (lo, CS.reset); efix = None }
              | _ -> { cond = c; cfg = CS.cfg_of ~lut:c.lut c.mode; cs = CS.reset; clr_fired = false; lo = None; efix = None })
            pr.conds
        in
        (* load time (Core.Load): each load-time Config's idle level and
           drive (and od) from before cycle 0 *)
        List.iter
          (fun ((p : Core.pin), (c : Core.coder)) ->
            match List.find_opt (fun pt -> pt.pin.p_id = p.p_id) ports with
            | None -> ()
            | Some pt ->
                let lb = match c.idle with Low -> 1 lsl Tport.m_idle_drv | High -> (1 lsl Tport.m_idle_drv) lor (1 lsl Tport.m_idle_lvl) | Released -> 0 in
                let mode = lb lor (if c.od then 1 lsl Tport.m_od else 0) lor if c.follow <> None then 1 lsl Tport.m_ifol else 0 in
                (* an idle that follows: its entry is net 3 from load *)
                (match c.follow with Some f -> pt.follow <- List.find_opt (fun e -> e.cond.k = f.k) entries | None -> ());
                set_st pt @@ { pt.st with mode = bi 16 mode; glvl = b1 (c.idle = High); glane = I.repeat (b1 (c.idle = High)) 3; gdrv = b1 (c.idle <> Released) };
                (* a clock out's register is load time too (the image's boot
                   sets x1): its clock pin rests at cpol from load *)
                match c.timing with
                | Clock_out { cpol; cpha; od_clock; _ } ->
                    pt.coder <- Some c;
                    set_st pt @@ { pt.st with xc = bi 4 (1 lor (Bool.to_int cpol lsl 1) lor (Bool.to_int cpha lsl 2) lor (Bool.to_int od_clock lsl 3)) }
                | _ -> ())
          (Core.Load.configs pr);
        let cx = { name = iname; io; ports; entries; take_lag; chans = List.map (fun c -> { ch = c; q = Queue.create (); overflow = false; underrun = false; elt = elt_words c.Core.c_name }) pr.chans } in
        { cx; pr; th = T.thread pr })
      insts
  in
  (* one driver a pin, one port user a pin (Core.Wiring); a pin shows its driver *)
  let placed = List.map (fun i -> (i.cx.name, i.pr, fun (p : Core.pin) -> Option.map (fun pt -> pt.phys) (List.find_opt (fun pt -> pt.pin.p_id = p.p_id) i.cx.ports))) insts in
  (match (Core.Wiring.shared_drive placed, Core.Wiring.shared_port placed) with
  | Some (k, names), _ -> unsupported "pin %s driven by %s (one driver a pin: tie two pins on the board)" (Board.pin_name k) (String.concat " and " names)
  | None, Some (k, names) -> unsupported "pin %s a port of %s (one port user a pin: a chip pin is one port; tie two pins on the board)" (Board.pin_name k) (String.concat " and " names)
  | None, None -> ());
  let driver = Array.init pins (Core.Wiring.driver placed) in
  { insts; io; agree = Hashtbl.create 4; outs = None; driver }

(* a core board (Board.t): a channel's host element is one 16-bit word
   (docs/arch.md section 7 c) *)
let create_board ?(take_lag = fun (_ : string) -> None) (b : Board.t) =
  create_placed (List.map (fun (i : Board.inst) -> (i.name, i.pr, (fun n -> List.assoc_opt n i.at), (fun _ -> 1), take_lag i.name)) b.insts)

(* an old DSL program whose instances [lookup] gives core versions of (the
   core bench, until W10c): the old placement, the old channels' element *)
let create ?jitter ?(take_lag = fun (_ : Ir.instance) -> None) ~(lookup : Ir.instance -> Core.process option) (prog : Ir.program) =
  ignore jitter;
  create_placed
    (List.map
       (fun (ii : Ir.instance) ->
         let pr = match lookup ii with Some p -> p | None -> unsupported "process %s has no core version" ii.process.p_name in
         List.iter (fun ((ip : Ir.pin), _) -> match ip.kind with Lanes _ -> unsupported "%s: lanes pin %s (core lanes are pins of their own)" ii.i_name ip.pin_name | _ -> ()) ii.pins;
         (* the old placement, a copy's source too (placement) *)
         let at n = Option.map (fun (_, ph) -> index ph) (placement ~copies:prog.copies ii n) in
         (* the host's element width of a channel: the old process's (Core.Host) *)
         let widths = Jscompile.Barrel_image.chans_of ii.process in
         let elt_words n = Hashtbl.fold (fun _ (c : Ir.channel) acc -> if c.chan_name = n then Core.Host.words c.chan_width else acc) widths 1 in
         (ii.i_name, pr, at, elt_words, take_lag ii))
       prog.instances)

let cycle t = t.io.cycle

(* each chip pin's longest configured bit so far (e2e's line tolerance) *)
let bits t =
  List.concat_map
    (fun i ->
      List.concat_map
        (fun pt ->
          if pt.bit <= 0 then []
          else
            (* the line's clock (a Clock_out's) and lanes have its bit too *)
            let others = match pt.coder with Some c -> (match c.timing with Clock_out { clock; _ } -> [ clock ] | _ -> []) @ c.lanes | None -> [] in
            (pt.phys, pt.bit) :: List.filter_map (fun (q : Core.pin) -> List.find_map (fun p2 -> if p2.pin.p_id = q.p_id then Some (p2.phys, pt.bit) else None) i.cx.ports) others)
        i.cx.ports)
    t.insts

(* ---- the pads ---- *)

(* the ports that drive each pin (instances sharing a pin: an inout
   each, push-pull) *)
let drivers t =
  let n = Array.make pins 0 in
  List.iter (fun inst -> List.iter (fun pt -> if tb (pout pt).pin_oe then n.(pt.phys) <- n.(pt.phys) + 1) inst.cx.ports) t.insts;
  n
(* the data ports clocking [clock] (Clock_out), their (ck_o, ck_oe) *)
let clock_srcs inst (clock : Core.pin) =
  List.filter_map
    (fun pt -> match pt.coder with Some { timing = Clock_out { clock = c; _ }; _ } when c.p_id = clock.p_id -> let po = pout pt in Some (tb po.ck_o, tb po.ck_oe) | _ -> None)
    inst.cx.ports

(* bchip's shared clock: the data ports sit at the clock's idle outside
   their words, so the merged net is the one away from the level they last
   all agreed on: all, or any and not agree (bchip.ml, merged) *)
let clock_merge t inst (clock : Core.pin) =
  match clock_srcs inst clock with
  | [ x ] -> x
  | l ->
      let ag_o, ag_e = Option.value ~default:(false, false) (Hashtbl.find_opt t.agree (find_port inst.cx clock).phys) in
      let m f ag = let all_ = List.for_all f l and any = List.exists f l in all_ || (any && not ag) in
      (m fst ag_o, m snd ag_e)

(* one cycle: each shared clock's agree flop *)
let clock_agree t =
  List.iter
    (fun inst ->
      List.iter
        (fun pt ->
          match List.filter (fun q -> match q.coder with Some { timing = Clock_out { clock; _ }; _ } -> clock.p_id = pt.pin.p_id | _ -> false) inst.cx.ports with
          | _ :: _ :: _ ->
              let l = clock_srcs inst pt.pin in
              let ag_o, ag_e = Option.value ~default:(false, false) (Hashtbl.find_opt t.agree pt.phys) in
              let upd f ag = let all_ = List.for_all f l and any = List.exists f l in if all_ || not any then all_ else ag in
              Hashtbl.replace t.agree pt.phys (upd fst ag_o, upd snd ag_e)
          | _ -> ())
        inst.cx.ports)
    t.insts

let compute_outputs t =
  let o = Array.make pins { value = false; enable = false } in
  (* a pin shows its one driver (Core.Wiring); the instances reading it
     (a slave reading SCK) do not *)
  let shows inst k = match t.driver.(k) with None -> true | Some n -> n = inst.cx.name in
  List.iter
    (fun inst ->
      List.iter
        (fun pt ->
          let po = pout pt in
          if shows inst pt.phys then o.(pt.phys) <- { value = tb po.pin_o; enable = tb po.pin_oe || pt.uo })
        inst.cx.ports;
      List.iter
        (fun pt ->
          match pt.coder with
          | Some c ->
              let po = pout pt in
              (* a Clock_out's clock pin shows the data port's clock; one
                 several data ports clock (in turn) shows their merge *)
              (match c.timing with
              | Clock_out { clock; _ } ->
                  let ck = find_port inst.cx clock in
                  let v, e = clock_merge t inst clock in
                  o.(ck.phys) <- { value = v; enable = e || ck.uo }
              | _ -> ());
              (* the lanes' pins show the leader's lanes *)
              List.iteri
                (fun k l ->
                  let lp = find_port inst.cx l in
                  o.(lp.phys) <- { value = tb (I.bit po.lane_o k); enable = tb po.lane_oe || lp.uo })
                c.lanes
          | None -> ())
        inst.cx.ports)
    t.insts;
  (* a uo pin is always driven (interp.mli) *)
  Array.mapi (fun i (x : out) -> if i >= 8 && i < 16 then { x with enable = true } else x) o

let outputs t =
  match t.outs with
  | Some o -> Array.copy o
  | None ->
      let o = compute_outputs t in
      t.outs <- Some o;
      Array.copy o

(* ---- one cycle ---- *)

(* A port's step is PS.step (a pure function of the state and the
   inputs), but most cycles of a port repeat the last one, and those are
   not computed again:
   - a fixed point (an idle port on still inputs): the last step, from the
     state now on the same inputs, gave this state: so does this one;
   - counting (a phase's timer runs): the last step, on the same inputs,
     changed only the timer, gcnt to gcnt + 1, and did not fire. PS.step
     reads gcnt only in [fire] (gcnt = the phase's target, [ev.tgt_sc],
     a function of the other fields) and in gcnt's own next value, so
     from the same state with another gcnt c (c not the target) it gives
     the same state with c + 1. (The last gcnt was >= 1, so c + 1 was
     not the reset value, 1: the step counted, it did not restart.)
   Inputs are the same when equal but for the time base outside stamp
   mode (PS.step reads it only into a stamp's result). The port's outputs
   do not read gcnt. CORE_MEMO_CHECK=1: each skipped step is computed too
   and compared (also the outputs) *)
let memo_check = Sys.getenv_opt "CORE_MEMO_CHECK" <> None
let tzero = I.zero 16
let veq (a : I.t) b = I.equal a b

let same_inputs (a : PS.inputs) (b : PS.inputs) =
  veq a.wr b.wr && veq a.op b.op && veq a.f b.f && veq a.wd b.wd && veq a.rd b.rd && veq a.pin_s b.pin_s && veq a.lane_s b.lane_s && veq a.nets b.nets && veq a.tbase b.tbase
  && (a.bank == b.bank || List.equal veq a.bank b.bank)

let[@cold] memo_differs pt what = failwith (Printf.sprintf "Core_interp: the memo of %s's step differs (%s)" pt.pin.p_name what)

let check_memo pt (i : PS.inputs) s' =
  if memo_check then (
    let s = PS.step pt.pp pt.st i in
    if s <> s' then memo_differs pt "state";
    if PS.outputs pt.pp s <> pt.po then memo_differs pt "outputs")

let step_port pt (i : PS.inputs) =
  let key = if I.to_int (I.bit pt.st.mode Tport.m_stamp) = 0 then { i with tbase = tzero } else i in
  match pt.memo with
  | Fixed (s, k) when s == pt.st && same_inputs k key -> check_memo pt i s
  | Count (s, k, tgt) when s == pt.st && (not (veq s.gcnt tgt)) && same_inputs k key ->
      let s' = { s with gcnt = I.( +:. ) s.gcnt 1 } in
      check_memo pt i s';
      pt.st <- s';
      pt.memo <- Count (s', k, tgt)
  | _ ->
      let s = pt.st in
      let s', ev = PS.step_ev pt.pp s i in
      if s' = s then pt.memo <- Fixed (s, key) (* the state stays *)
      else (
        set_st pt s';
        if I.to_int s.gcnt >= 1 && (not (I.to_bool ev.fire)) && veq s'.gcnt (I.( +:. ) s.gcnt 1) && { s' with gcnt = s.gcnt } = s then pt.memo <- Count (s', key, ev.tgt_sc))

(* an entry's step (CS.step, pure) likewise: a fixed point on the same
   sources and clears stays. The time base is read only into the stamp at
   a rise, and a fixed point has none (its out_prev is its out) *)
let step_entry e ~a ~b ~tbase =
  let a = I.of_bool a and b = I.of_bool b and clr = I.of_bool e.clr_fired in
  match e.efix with
  | Some (a0, b0, c0) when veq a a0 && veq b b0 && veq clr c0 ->
      if memo_check && CS.step e.cfg e.cs ~a ~b ~clr_fired:clr ~clr_cnt:I.gnd ~tbase <> e.cs then failwith "Core_interp: the memo of an entry's step differs"
  | _ ->
      let s' = CS.step e.cfg e.cs ~a ~b ~clr_fired:clr ~clr_cnt:I.gnd ~tbase in
      if s' = e.cs then e.efix <- Some (a, b, clr) else (e.cs <- s'; e.efix <- None)

let step t (wire : bool array) =
  let io = t.io in
  let outs = outputs t in
  t.outs <- None;
  Array.iteri (fun i (o : out) -> if o.enable && o.value <> wire.(i) then io.conflicts.(i) <- true) outs;
  Array.iteri (fun i k -> if k > 1 then io.conflicts.(i) <- true) (drivers t);
  clock_agree t;
  (* 2: threads *)
  List.iter (fun inst -> T.run inst.cx inst.th) t.insts;
  (* 3: ports and entries step on this cycle's inputs *)
  let tbase = bi 16 (io.cycle land 0xFFFF) in
  List.iter
    (fun inst ->
      let cx = inst.cx in
      let ps p = pin_s io (find_port cx p).phys in
      let lane_s pt = match pt.coder with Some { lanes = _ :: _ as l; _ } -> I.concat_lsb (List.map (fun p -> b1 (ps p)) l) | _ -> I.zero 3 in
      let srcv (s : Core.src) =
        match s with
        | Spin p -> ps p
        | Sentry k -> (match List.find_opt (fun e -> e.cond.k = k) cx.entries with Some e -> entry_level e | None -> false)
        | Sflag r -> reg_get inst r land 1 = 1
      in
      (* the entries' sources (levels from this cycle's state) before any steps *)
      let ins = List.map (fun e -> (e, srcv e.cond.a, match e.cond.b with Some b -> srcv b | None -> false)) cx.entries in
      let nets pt =
        (* a net is the entry's L, its LUT on this cycle's sources (bchip:
           no register; Core.net_ok: a Plain entry), not its level (L a
           cycle late) *)
        let lv = function Some e -> let _, a, b = List.find (fun (e', _, _) -> e' == e) ins in tb (CS.lut e.cfg e.cs ~a:(b1 a) ~b:(b1 b)) | None -> false in
        let n0, n1, n2 =
          match pt.coder with
          | None -> (false, false, false)
          | Some c ->
              ( (match c.timing with Clock_in { clock; _ } -> ps clock | _ -> false),
                (match c.read_from with Some p -> ps p | None -> false),
                lv (Option.map (find_entry cx) c.until) )
        in
        I.concat_lsb [ b1 n0; b1 n1; b1 n2; b1 (lv pt.follow) ]
      in
      List.iter
        (fun pt ->
          let op, f, wd = match pt.cmd with Some c -> c | None -> (0, 0, 0) in
          let i =
            { PS.wr = b1 (pt.cmd <> None); op = bi 2 op; f = bi 14 f; wd = bi 16 wd; rd = b1 pt.rd; pin_s = b1 (pin_s io pt.phys); lane_s = lane_s pt; nets = nets pt; tbase;
              bank = pt.bank }
          in
          step_port pt i;
          pt.cmd <- None;
          pt.rd <- false)
        cx.ports;
      List.iter
        (fun (e, a, b) ->
          (match e.lo with
           | None -> step_entry e ~a ~b ~tbase
           | Some (lc, ls) ->
               (* the pair: H ticks on L's wrap, L restarts at its thr *)
               let a = b1 a and b = b1 b in
               let w = CS.wrap lc ls in
               e.lo <- Some (lc, CS.step ~succ:I.vdd lc ls ~a ~b ~clr_fired:I.gnd ~clr_cnt:I.gnd ~tbase);
               e.cs <- CS.step ~casc:w e.cfg e.cs ~a ~b ~clr_fired:(b1 e.clr_fired) ~clr_cnt:I.gnd ~tbase);
          e.clr_fired <- false)
        ins)
    t.insts;
  Array.blit io.wire1 0 io.wire2 0 pins;
  Array.blit wire 0 io.wire1 0 pins;
  io.cycle <- io.cycle + 1;
  outputs t

(* ---- the host ---- *)

let inst t name = match List.find_opt (fun i -> i.cx.name = name) t.insts with Some i -> i | None -> invalid_arg ("Core_interp: no instance " ^ name)

let take_lag t name = (inst t name).cx.take_lag

let start t name tr =
  let i = inst t name in
  if i.th.status = Busy || i.th.pending <> None then invalid_arg (name ^ ": busy");
  match List.find_opt (fun (x : Core.transaction) -> x.tr_name = tr) i.pr.transactions with
  | Some x -> i.th.pending <- Some x
  | None -> invalid_arg (Printf.sprintf "%s: no transaction %s" name tr)

let stop t name =
  let i = inst t name in
  i.th.pending <- None;
  if i.th.status = Busy then i.th.status <- Stopped;
  i.th.pc <- [];
  i.th.armed <- [];
  i.th.blocked <- None

let status t name =
  let i = inst t name in
  if i.th.pending <> None then Busy else i.th.status

let find_reg i name =
  match List.find_opt (fun (r : Core.reg) -> r.r_name = name) i.pr.regs with Some r -> r | None -> invalid_arg (Printf.sprintf "%s: no register %s" i.cx.name name)

(* a host value's words: [rname], then [rname#1], ... (Core.Host) *)
let host_regs i rname =
  let rec go k = match List.find_opt (fun (r : Core.reg) -> r.r_name = Core.Host.name rname k) i.pr.regs with Some r -> r :: go (k + 1) | None -> [] in
  match go 0 with [] -> [ find_reg i rname ] | l -> l

let write t name rname v =
  let i = inst t name in
  if status t name = Busy then invalid_arg (name ^ ": busy");
  List.iteri
    (fun k (r : Core.reg) ->
      if r.r_kind <> `Param then invalid_arg (rname ^ ": not a param");
      let w = B.width v in
      T.set_reg i.th r (I.of_bits (if 16 * k >= w then B.zero 16 else B.uresize (B.select v (min (w - 1) ((16 * k) + 15)) (16 * k)) 16)))
    (host_regs i rname)

let read t name rname =
  let i = inst t name in
  B.concat_lsb (List.map (fun (r : Core.reg) -> I.to_bits (I.sel_bottom (T.reg i.th r) r.r_width)) (host_regs i rname))

let find_table i name =
  match List.find_opt (fun (x : Core.table) -> x.t_name = name) i.pr.tables with Some x -> x | None -> invalid_arg (Printf.sprintf "%s: no table %s" i.cx.name name)

let write_elt t name tname k v =
  let i = inst t name in
  let a = T.table i.th (find_table i tname) in
  if k < Array.length a then a.(k) <- I.of_bits (B.uresize v 16)

let read_elt t name tname k =
  let i = inst t name in
  let a = T.table i.th (find_table i tname) in
  if k < Array.length a then I.to_bits a.(k) else B.of_int ~width:16 0

let chan_of t name cname =
  let i = inst t name in
  match List.find_opt (fun c -> c.ch.c_name = cname) i.cx.chans with Some c -> c | None -> invalid_arg (Printf.sprintf "%s: no channel %s" name cname)

(* a host element is [elt] words, low first (Core.Host) *)
let push t name cname v =
  let c = chan_of t name cname in
  let v = B.uresize v (16 * c.elt) in
  if Queue.length c.q + c.elt > c.ch.depth then (c.overflow <- true; false)
  else (List.iter (fun k -> Queue.add (B.to_int (B.select v ((16 * k) + 15) (16 * k))) c.q) (List.init c.elt Fun.id); true)

let pop t name cname =
  let c = chan_of t name cname in
  (* a host pop of nothing is None, no flag (the old interpreter's; the RTL host reads the count first) *)
  if Queue.length c.q < c.elt then None
  else Some (B.concat_lsb (List.init c.elt (fun _ -> B.of_int ~width:16 (Queue.take c.q))))

let level t name cname = let c = chan_of t name cname in Queue.length c.q / c.elt
(* the words a host push may add now (Host_bytes driver: no overflow flag) *)
let room t name cname = let c = chan_of t name cname in c.ch.depth - Queue.length c.q
let fifo_flags t name cname = let c = chan_of t name cname in (c.overflow, c.underrun)
let clear_fifo_flags t name cname = let c = chan_of t name cname in c.overflow <- false; c.underrun <- false
let conflict t x = t.io.conflicts.(index x)
let clear_conflict t x = t.io.conflicts.(index x) <- false

(* every process of the program has a core version *)
(* a program's Ir copies: each one a core process runs (copy_run), else
   the program has no core version (the old reference runs it) *)
let covers ~(lookup : Ir.instance -> Core.process option) (prog : Ir.program) =
  List.for_all (copy_run ~lookup prog) prog.copies && List.for_all (fun (i : Ir.instance) -> lookup i <> None) prog.instances
