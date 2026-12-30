(* The core interpreter: the chip, cycle by cycle, running core
   processes (core.ml) placed by an old-DSL board (Ir.program: placement,
   instance names, host names). The reference (golden model) of the core.
   Its interface is dsl/interp/interp.mli's.

   It is built only from the shared executable pieces:
   - expressions: Core_eval.Make (Bits);
   - ports: Port_spec.Make (Bits), one per process pin, the coder by
     Linecoder's step (inside Port_spec);
   - condition entries: Cond_spec.Make (Bits);
   - windows: Core.Window (the interpreter takes the earliest point).
   What is its own: threads (core.ml's statement rules), channels (16-bit
   word FIFOs), the host calls, and the chip's wiring (pads, the 2-flop
   synchronisers, the nets a port sees, clock-out routing).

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
     12-bit timer and tick are the target's matter);
   - Config sets the port's registers at once (it blocks while busy),
     and the pin takes the idle level and drive; a load-time Config
     (Core.Load) also sets them at create (the pin's level from before
     cycle 0);
     Nets: 0 the Clock_in clock pin, 1 the read_from pin, 2 the until
     entry's level, 3 a following segment's entry level;
   - Put: one bus command; with At t, the barrel's delay segment
     (Port_spec.at_seg: the item's first level on the pad exactly at t;
     late if t - now is not in 5..4098), then the item; the Put ends when
     the item is accepted;
   - Seg len 0: a 1-cycle segment with last (its level holds; the next
     item starts as from idle, no underrun);
   - msb words: Bisa_sem's out_word / align (wire order LSB first); a
     hunting word's pattern goes through out_word too (tport: the last n
     reads, newest at bit 0);
   - Abort (Port p): STOP, its flags cleared at once; Abort (Cond c):
     fired cleared at once (a rise in that cycle is kept);
   - a statement's events are levels this cycle: Taken p = txr, Result p
     = rxv (and not taken this cycle), Flag p = a flag set;
   - Wait's deadline: Within d fires at now + d (Window.within's lower
     end), At_t r at the first cycle >= now that is r mod 2^16; events
     win over the deadline in the same cycle;
   - On: before each statement (and each retry of a blocked one), the
     first armed event that holds disarms and jumps;
   - blocks fall through to the next block when their statements end;
   - [?jitter] is accepted and ignored: the core has no costs. *)
open Protodsl
module R = Protointerp.Interp
module B = Hardcaml.Bits
module PS = Port_spec.Make (B)
module CS = Cond_spec.Make (B)
module E = Core_eval.Make (B)
module Sem = Js_asic.Bisa_sem.Make (B)
module Tport = Js_asic.Tport

type out = R.out = { value : bool; enable : bool }
type status = R.status = Idle | Busy | Done | Failed of int | Stopped

exception Unsupported of string
exception Timing_violation of string

let unsupported fmt = Printf.ksprintf (fun s -> raise (Unsupported s)) fmt
let pins = 24
let index = R.index
let resolve = R.resolve
let default_jitter : (int * int) option ref = ref None
let jitter_of_string = R.jitter_of_string

(* ---- the registry: process name -> its core version ---- *)
let registry : (string, Core.process) Hashtbl.t = Hashtbl.create 16
let register (p : Core.process) = Hashtbl.replace registry p.pr_name p
let lookup_default (ii : Ir.instance) = Hashtbl.find_opt registry ii.process.p_name

(* ---- state ---- *)

type entry = { cond : Core.cond; cfg : CS.cfg; mutable cs : CS.state; mutable clr_fired : bool }

type port = {
  pin : Core.pin;
  phys : int;
  uo : bool;
  mutable pp : Port_spec.params;
  mutable st : PS.state;
  mutable bank : B.t list;
  mutable coder : Core.coder option;
  mutable follow : entry option; (* the entry a following segment follows *)
  (* this cycle *)
  mutable cmd : (int * int * int) option; (* op, f, wd *)
  mutable rd : bool;
}

type chan = { ch : Core.chan; q : int Queue.t; mutable overflow : bool; mutable underrun : bool }

type thread = {
  mutable pc : Core.stmt list;
  mutable blocks : Core.block list;
  mutable cur : Core.label; (* the block the pc is in (for the fall through) *)
  mutable status : status;
  mutable armed : (Core.event * Core.label) list;
  mutable wait_from : int option; (* the head Wait's start cycle *)
  mutable at_phase : bool; (* the head Put At: its delay segment written *)
  mutable pending : Core.transaction option; (* a start, from the next cycle *)
}

type inst = {
  name : string;
  pr : Core.process;
  ports : port list;
  entries : entry list;
  regs : (int, int) Hashtbl.t;
  tables : (int, int array) Hashtbl.t;
  chans : chan list;
  th : thread;
}

type t = {
  prog : Ir.program;
  insts : inst list;
  mutable cycle : int;
  wire1 : bool array; (* the wires a cycle ago *)
  wire2 : bool array; (* two cycles ago: pin_s *)
  conflicts : bool array;
  snap : (string * int, int) Hashtbl.t; (* soft flags at the cycle's start *)
}

let b1 = B.of_bool
let bi w v = B.of_int ~width:w v
let tb = B.to_bool
let mask w v = if w >= 62 then v else v land ((1 lsl w) - 1)

(* ---- lookups ---- *)

let pin_s t phys = t.wire2.(phys)

let find_port inst (p : Core.pin) =
  match List.find_opt (fun pt -> pt.pin.p_id = p.p_id) inst.ports with Some x -> x | None -> unsupported "%s: pin %s has no port" inst.name p.p_name

let find_entry inst (c : Core.cond) =
  match List.find_opt (fun e -> e.cond.k = c.k) inst.entries with Some x -> x | None -> unsupported "%s: no entry %d" inst.name c.k

let find_chan inst (c : Core.chan) =
  match List.find_opt (fun x -> x.ch.c_id = c.c_id) inst.chans with Some x -> x | None -> unsupported "%s: no channel %s" inst.name c.c_name

let entry_level e = tb (CS.out e.cfg e.cs)
let pout pt = PS.outputs pt.st
let reg_get inst (r : Core.reg) = Option.value ~default:0 (Hashtbl.find_opt inst.regs r.r_id)
let reg_set inst (r : Core.reg) v = Hashtbl.replace inst.regs r.r_id (mask r.r_width v)

let table inst (tb : Core.table) =
  match Hashtbl.find_opt inst.tables tb.t_id with
  | Some a -> a
  | None ->
      let a = match tb.t_init with Some a -> Array.init tb.t_len (fun i -> if i < Array.length a then a.(i) land 0xFFFF else 0) | None -> Array.make tb.t_len 0 in
      Hashtbl.replace inst.tables tb.t_id a;
      a

(* ---- events and expressions ---- *)

let port_result pt = tb (pout pt).rxv && not pt.rd && pt.cmd <> Some (Tport.op_stop, 0, 0)
let port_room pt = tb (pout pt).txr && pt.cmd = None

let event_level _t inst (ev : Core.event) =
  match ev with
  | Fired c -> tb (find_entry inst c).cs.fired
  | Level c -> entry_level (find_entry inst c)
  | Taken p -> port_room (find_port inst p)
  | Result p -> port_result (find_port inst p)
  | Flag p -> B.to_int (pout (find_port inst p)).flags <> 0
  | Data c -> not (Queue.is_empty (find_chan inst c).q)
  | Room c ->
      let ch = find_chan inst c in
      Queue.length ch.q < ch.ch.depth

let eval t inst (x : Core.expr) =
  let leaf =
    {
      Core_eval.reg = (fun r -> bi 16 (reg_get inst r));
      idx =
        (fun tbl i ->
          let a = table inst tbl in
          let i = B.to_int i in
          bi 16 (if i < Array.length a then a.(i) else 0));
      pin = (fun p -> b1 (pin_s t (find_port inst p).phys));
      ev = (fun e -> b1 (event_level t inst e));
    }
  in
  B.to_int (E.eval ~leaf x)

(* ---- the coder as port registers ---- *)

let edge_bits (e : Core.edge) =
  match e with Rise -> 1 lsl Tport.m_erise | Fall -> 1 lsl Tport.m_efall | Both -> (1 lsl Tport.m_erise) lor (1 lsl Tport.m_efall)

let is_nrz (c : Linecoder.t) = c.name = "nrz" && not c.inv

let configure t inst pt (c : Core.coder) =
  if c.lanes <> [] then unsupported "%s: lanes" inst.name;
  let ev x = eval t inst x in
  (* a coded line's Released idle is High (the pull-up; core.ml): idle_lvl
     1, not driven, the coder's fresh level (compile/core's rule too) *)
  let rel_high = c.idle = Released && not (is_nrz c.code) in
  let level_bits = match c.idle with Low -> 1 lsl Tport.m_idle_drv | High -> (1 lsl Tport.m_idle_drv) lor (1 lsl Tport.m_idle_lvl) | Released -> if rel_high then 1 lsl Tport.m_idle_lvl else 0 in
  let od = if c.od then 1 lsl Tport.m_od else 0 in
  let edges = ref None in
  let want e = match !edges with None -> edges := Some e | Some e' when e' = e -> () | Some _ -> unsupported "%s: two edge selections on %s" inst.name pt.pin.p_name in
  let timing_mode, a, b, xc =
    match c.timing with
    | Rate { a; b } -> (0, ev a, ev b, 0)
    | Clock_in { sample; hold; _ } ->
        if sample = Both then unsupported "%s: Clock_in on both edges" inst.name;
        want sample;
        (1 lsl Tport.m_ck, hold, 1, 0)
    | Clock_out { a; b; cpol; cpha; od_clock; _ } ->
        (0, a, b, 1 lor (Bool.to_int cpol lsl 1) lor (Bool.to_int cpha lsl 2) lor (Bool.to_int od_clock lsl 3))
    | Edges e ->
        want e;
        (1 lsl Tport.m_stamp, 1, 1, 0)
  in
  let es = match c.start_on with Some e -> want e; 1 lsl Tport.m_es | None -> 0 in
  let rsy = match c.resync with Some e -> want e; 1 lsl Tport.m_rsy | None -> 0 in
  let hs = if c.hunt then 1 lsl Tport.m_hs else 0 in
  let eb = match !edges with Some e -> edge_bits e | None -> 0 in
  let mode = level_bits lor od lor timing_mode lor es lor rsy lor hs lor eb in
  let pp = { (if is_nrz c.code then { Port_spec.default with sb = 2; rows = 4 } else { Port_spec.default with sb = Linecoder.sb_of c.code; rows = 1 lsl Linecoder.sb_of c.code }) with w = 16; tk = 0 } in
  let bank =
    List.init pp.rows (fun s -> if (not (is_nrz c.code)) && s < Linecoder.states c.code then Linecoder.row_bits c.code s else B.zero (Linecoder.row_w ~sb:pp.sb))
  in
  let xcd = if is_nrz c.code then 0 else Linecoder.port_word c.code in
  let xr = match c.read_from with Some _ -> 1 lor (1 lsl 1) | None -> 0 in
  let xu = match c.until with Some _ -> 1 lor (2 lsl 1) | None -> 0 in
  let w16 v = if v < 1 || v > 65536 then unsupported "%s: a timer phase of %d cycles" inst.name v else bi 16 (v land 0xFFFF) in
  let st = pt.st in
  pt.pp <- pp;
  pt.bank <- bank;
  pt.coder <- Some c;
  pt.st <- { st with mode = bi 16 mode; xr = bi 3 xr; xc = bi 4 xc; xu = bi 3 xu; xcd = bi 11 xcd; a = (if a = 0 then B.zero 16 else w16 a); b = w16 b;
             cs = B.uresize st.cs pp.sb;
             (* the pin takes the coder's idle level and drive at once (the
                port is idle: Config blocks while busy). tport's mode write
                does not move the pin (it moves at the next event): the
                compiler adds what makes it so *)
             glvl = b1 (c.idle = High || rel_high); gdrv = b1 (c.idle <> Released) }

(* ---- port commands ---- *)

let put_cmd t inst pt (item : Core.item) =
  match item with
  | Word { v; n; drive; read; check; rep; last; raw } ->
      let n = eval t inst n in
      if n < 1 || n > 16 then unsupported "%s: a word of %d bits" inst.name n;
      let v = eval t inst v in
      let msb = match pt.coder with Some c -> c.msb | None -> false in
      (* a hunting word on a coded line: tport compares cells, the pattern's
         bits flipped as the code reads them (Linecoder.hunt_flip) *)
      let v =
        match pt.coder with
        | Some c when c.hunt && read && (not drive) && not (is_nrz c.code) -> (
            match Linecoder.hunt_flip c.code with
            | Some true -> v lxor ((1 lsl n) - 1)
            | Some false -> v
            | None -> unsupported "%s: a hunt on code %s (not one cell a bit)" inst.name c.code.name)
        | _ -> v
      in
      (* a hunting word's pattern (the word's bit order) as tport hs
         compares it: the newest read at bit 0, the wire order reversed *)
      let hunting = match pt.coder with Some c -> c.hunt && read && not drive | None -> false in
      let wd = B.to_int (Sem.out_word ~msb:(b1 (if hunting then not msb else msb)) ~n:(bi 5 n) (bi 16 v)) in
      let fl k b = if b then 1 lsl k else 0 in
      let f =
        (n - 1) lor fl Tport.f_tx drive lor fl Tport.f_keep read lor fl Tport.f_last last lor fl Tport.f_rep rep lor fl Tport.f_mon (check = `Mon)
        lor fl Tport.f_arb (check = `Arb) lor fl Tport.f_raw raw
      in
      (f, wd)
  | Seg { level; len } ->
      let len = eval t inst len in
      if len > 65535 then unsupported "%s: a segment of %d cycles" inst.name len;
      let fl k b = if b then 1 lsl k else 0 in
      let lvl, drv, fol = match level with `Low -> (false, true, false) | `High -> (true, true, false) | `Released -> (false, false, false) | `Follow c -> pt.follow <- Some (find_entry inst c); (false, true, true) in
      let f = fl Tport.f_seg true lor fl Tport.f_keep lvl lor fl Tport.f_tx drv lor fl Tport.f_last (len = 0) lor fl Port_spec.f_follow fol in
      (f, if len = 0 then 1 else len)

(* ---- threads ---- *)

let block_of inst th l =
  match List.find_opt (fun (b : Core.block) -> b.name = l) th.blocks with
  | Some b -> b.body
  | None -> unsupported "%s: no block %s" inst.name l

(* the statements after block l (fall through) *)
let after inst th l =
  let rec go = function (b : Core.block) :: (b' :: _ as rest) -> if b.name = l then Some b' else go rest | _ -> None in
  ignore inst;
  go th.blocks

let jump inst th l =
  th.pc <- block_of inst th l;
  th.wait_from <- None;
  th.at_phase <- false

type res = Next | Block | Jump of Core.label | Ended of status

let exec t inst th (s : Core.stmt) : res =
  let now = t.cycle in
  let ev = eval t inst in
  match s with
  | Set (r, e) -> reg_set inst r (ev e); Next
  | Store (tbl, i, e) ->
      let a = table inst tbl in
      let i = ev i in
      if i < Array.length a then a.(i) <- ev e land 0xFFFF;
      Next
  | Crc (r, c, e, n) ->
      let v = E.crc c ~state:(bi 16 (reg_get inst r)) (bi 16 (ev e)) n in
      reg_set inst r (B.to_int v);
      Next
  | If (c, a, b) ->
      th.pc <- (if ev c <> 0 then a else b) @ List.tl th.pc;
      Next
  | Goto l -> Jump l
  | Config (p, c) ->
      let pt = find_port inst p in
      if tb (pout pt).busy || pt.cmd <> None then Block else (configure t inst pt c; Next)
  | Put (p, item, at) -> (
      let pt = find_port inst p in
      if not (port_room pt) then Block
      else
        match at with
        | Some r when not th.at_phase ->
            let f, wd = PS.at_seg ~t:(bi 16 (reg_get inst r)) ~now:(bi 16 (now land 0xFFFF)) ~busy:(pout pt).busy ~lvl:pt.st.glvl ~drv:pt.st.gdrv in
            pt.cmd <- Some (Tport.op_item, B.to_int f, B.to_int (B.sel_bottom wd 16));
            th.at_phase <- true;
            Block
        | _ ->
            let f, wd = put_cmd t inst pt item in
            pt.cmd <- Some (Tport.op_item, f, wd);
            th.at_phase <- false;
            Next)
  | Get (p, r, n) ->
      let pt = find_port inst p in
      if not (port_result pt) then Block
      else (
        let msb = match pt.coder with Some c -> c.msb | None -> false in
        let q = (pout pt).q in
        reg_set inst r (B.to_int (Sem.align ~msb:(b1 msb) ~raw:B.gnd ~n:(bi 5 n) q));
        pt.rd <- true;
        Next)
  | Abort (`Port p) ->
      let pt = find_port inst p in
      if pt.cmd <> None && pt.cmd <> Some (Tport.op_stop, 0, 0) then Block
      else (
        pt.cmd <- Some (Tport.op_stop, 0, 0);
        pt.st <- { pt.st with gfl = B.zero 5 };
        Next)
  | Abort (`Cond c) ->
      let e = find_entry inst c in
      e.cs <- { e.cs with fired = B.gnd };
      e.clr_fired <- true;
      Next
  | Wait (evs, dl) -> (
      let from = match th.wait_from with Some f -> f | None -> th.wait_from <- Some now; now in
      match List.find_opt (fun (e, _) -> event_level t inst e) evs with
      | Some (_, l) -> th.wait_from <- None; (match l with Some l -> Jump l | None -> Next)
      | None -> (
          let due =
            match dl with
            | None -> false
            | Some (Within d, _) -> now >= fst (Core.Window.within ~now:from d)
            | Some (At_t r, _) ->
                let r = reg_get inst r land 0xFFFF in
                let c = from + ((r - from) land 0xFFFF) in
                now >= c
          in
          match (due, dl) with
          | true, Some (_, l) -> th.wait_from <- None; (match l with Some l -> Jump l | None -> Next)
          | _ -> Block))
  | On l -> th.armed <- l; Next
  | Push (c, e) ->
      let ch = find_chan inst c in
      if Queue.length ch.q >= ch.ch.depth then Block else (Queue.add (ev e land 0xFFFF) ch.q; Next)
  | Pop (c, r) ->
      let ch = find_chan inst c in
      if Queue.is_empty ch.q then Block else (reg_set inst r (Queue.take ch.q); Next)
  | Stamp r -> reg_set inst r (now land 0xFFFF); Next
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
  | Crc (r, _, _, _) -> "Crc " ^ r.r_name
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

let run_thread t inst =
  let th = inst.th in
  (match th.pending with
  | Some tr ->
      th.pending <- None;
      th.blocks <- tr.blocks;
      th.armed <- [];
      th.status <- Busy;
      th.wait_from <- None;
      th.at_phase <- false;
      th.pc <- (match tr.blocks with b :: _ -> b.body | [] -> []);
      th.cur <- (match tr.blocks with b :: _ -> b.name | [] -> "")
  | None -> ());
  let n = ref 0 in
  let cur = { contents = th.cur } in
  let set_cur l = cur := l; th.cur <- l in
  let rec go () =
    incr n;
    if !n > max_steps then raise (Timing_violation (Printf.sprintf "%s: %d statements in cycle %d (a loop with no blocking statement)" inst.name max_steps t.cycle));
    match List.find_opt (fun (e, _) -> event_level t inst e) th.armed with
    | Some ((e, l) as a) ->
        ignore e;
        th.armed <- List.filter (fun x -> x != a) th.armed;
        set_cur l;
        jump inst th l;
        go ()
    | None -> (
        match th.pc with
        | [] -> (
            match after inst th !cur with
            | Some b -> set_cur b.name; th.pc <- b.body; go ()
            | None -> th.status <- Done)
        | s :: rest -> (
            let r = exec t inst th s in
            if debug then
              Printf.eprintf "%d %s %s: %s%s\n" t.cycle inst.name (show_stmt s)
                (match r with Next -> "next" | Block -> "block" | Jump l -> "-> " ^ l | Ended _ -> "end")
                (String.concat "" (List.map (fun (r : Core.reg) -> if List.mem r.r_name debug_regs then Printf.sprintf " %s=%x" r.r_name (reg_get inst r) else "") inst.pr.regs));
            match r with
            | Next -> (match s with If _ -> () | _ -> th.pc <- rest); go ()
            | Block -> ()
            | Jump l -> set_cur l; jump inst th l; go ()
            | Ended st -> th.status <- st; th.pc <- []; th.armed <- []))
  in
  if th.status = Busy then go ()

(* ---- create ---- *)

let create ?jitter ?(lookup = lookup_default) (prog : Ir.program) =
  ignore jitter;
  let insts =
    List.map
      (fun (ii : Ir.instance) ->
        let pr = match lookup ii with Some p -> p | None -> unsupported "process %s has no core version" ii.process.p_name in
        let ports =
          List.map
            (fun ((p : Core.pin), _dir) ->
              match List.find_opt (fun ((ip : Ir.pin), _) -> ip.pin_name = p.p_name) ii.pins with
              | None -> unsupported "%s: pin %s is not placed" ii.i_name p.p_name
              | Some (ip, ph) ->
                  (match ip.kind with Lanes _ -> unsupported "%s: lanes pin %s" ii.i_name p.p_name | _ -> ());
                  let pp = { Port_spec.default with w = 16; tk = 0; sb = 2; rows = 4 } in
                  { pin = p; phys = index ph; uo = (match ph with Uo _ -> true | _ -> false); pp; st = PS.reset pp; bank = List.init 4 (fun _ -> B.zero (Linecoder.row_w ~sb:2));
                    coder = None; follow = None; cmd = None; rd = false })
            pr.pins
        in
        let entries = List.map (fun (c : Core.cond) -> { cond = c; cfg = CS.cfg_of c; cs = CS.reset; clr_fired = false }) pr.conds in
        (* load time (Core.Load): each load-time Config's idle level and
           drive (and od) from before cycle 0 *)
        List.iter
          (fun ((p : Core.pin), (c : Core.coder)) ->
            match List.find_opt (fun pt -> pt.pin.p_id = p.p_id) ports with
            | None -> ()
            | Some pt ->
                let lb = match c.idle with Low -> 1 lsl Tport.m_idle_drv | High -> (1 lsl Tport.m_idle_drv) lor (1 lsl Tport.m_idle_lvl) | Released -> 0 in
                let mode = lb lor if c.od then 1 lsl Tport.m_od else 0 in
                pt.st <- { pt.st with mode = bi 16 mode; glvl = b1 (c.idle = High); gdrv = b1 (c.idle <> Released) })
          (Core.Load.configs pr);
        {
          name = ii.i_name;
          pr;
          ports;
          entries;
          regs = Hashtbl.create 16;
          tables = Hashtbl.create 4;
          chans = List.map (fun c -> { ch = c; q = Queue.create (); overflow = false; underrun = false }) pr.chans;
          th = { pc = []; blocks = []; cur = ""; status = Idle; armed = []; wait_from = None; at_phase = false; pending = None };
        })
      prog.instances
  in
  { prog; insts; cycle = 0; wire1 = Array.make pins true; wire2 = Array.make pins true; conflicts = Array.make pins false; snap = Hashtbl.create 8 }

let cycle t = t.cycle

(* ---- the pads ---- *)

let outputs t =
  let o = Array.make pins { value = false; enable = false } in
  List.iter
    (fun inst ->
      List.iter
        (fun pt ->
          let po = pout pt in
          o.(pt.phys) <- { value = tb po.pin_o; enable = tb po.pin_oe || pt.uo })
        inst.ports;
      (* a Clock_out's clock pin shows the data port's clock *)
      List.iter
        (fun pt ->
          match pt.coder with
          | Some { timing = Clock_out { clock; _ }; _ } ->
              let ck = find_port inst clock in
              let po = pout pt in
              o.(ck.phys) <- { value = tb po.ck_o; enable = tb po.ck_oe || ck.uo }
          | _ -> ())
        inst.ports)
    t.insts;
  List.iter
    (fun (c : Ir.copy) ->
      let p = index c.pin and f = index c.from in
      (* as the old interpreter: [from]'s drive if a port of the chip is
         on it (none while it does not drive), else its level *)
      let driven = List.exists (fun i -> List.exists (fun pt -> pt.phys = f) i.ports) t.insts in
      if not o.(p).enable then
        if driven then (if o.(f).enable then o.(p) <- { value = o.(f).value <> c.inverted; enable = true })
        else o.(p) <- { value = t.wire2.(f) <> c.inverted; enable = true })
    t.prog.copies;
  (* a uo pin is always driven (interp.mli) *)
  Array.mapi (fun i (x : out) -> if i >= 8 && i < 16 then { x with enable = true } else x) o

(* ---- one cycle ---- *)

let step t (wire : bool array) =
  let outs = outputs t in
  Array.iteri (fun i (o : out) -> if o.enable && o.value <> wire.(i) then t.conflicts.(i) <- true) outs;
  (* 2: threads *)
  List.iter (fun inst -> run_thread t inst) t.insts;
  (* 3: ports and entries step on this cycle's inputs *)
  let tbase = bi 16 (t.cycle land 0xFFFF) in
  List.iter
    (fun inst ->
      let nets pt =
        let lv = function Some e -> entry_level e | None -> false in
        let n0, n1, n2 =
          match pt.coder with
          | None -> (false, false, false)
          | Some c ->
              ( (match c.timing with Clock_in { clock; _ } -> pin_s t (find_port inst clock).phys | _ -> false),
                (match c.read_from with Some p -> pin_s t (find_port inst p).phys | None -> false),
                lv (Option.map (find_entry inst) c.until) )
        in
        B.concat_lsb [ b1 n0; b1 n1; b1 n2; b1 (lv pt.follow) ]
      in
      let srcv (s : Core.src) =
        match s with
        | Spin p -> pin_s t (find_port inst p).phys
        | Sentry k -> (match List.find_opt (fun e -> e.cond.k = k) inst.entries with Some e -> entry_level e | None -> false)
        | Sflag r -> reg_get inst r land 1 = 1
      in
      (* the entries' sources (levels from this cycle's state) before any steps *)
      let ins = List.map (fun e -> (e, srcv e.cond.a, match e.cond.b with Some b -> srcv b | None -> false)) inst.entries in
      List.iter
        (fun pt ->
          let op, f, wd = match pt.cmd with Some c -> c | None -> (0, 0, 0) in
          let i =
            { PS.wr = b1 (pt.cmd <> None); op = bi 2 op; f = bi 14 f; wd = bi 16 wd; rd = b1 pt.rd; pin_s = b1 (pin_s t pt.phys); nets = nets pt; tbase; bank = pt.bank }
          in
          pt.st <- PS.step pt.pp pt.st i;
          pt.cmd <- None;
          pt.rd <- false)
        inst.ports;
      List.iter
        (fun (e, a, b) ->
          e.cs <- CS.step e.cfg e.cs ~a:(b1 a) ~b:(b1 b) ~clr_fired:(b1 e.clr_fired) ~clr_cnt:B.gnd ~tbase;
          e.clr_fired <- false)
        ins)
    t.insts;
  Array.blit t.wire1 0 t.wire2 0 pins;
  Array.blit wire 0 t.wire1 0 pins;
  t.cycle <- t.cycle + 1;
  outputs t

(* ---- the host ---- *)

let inst t name = match List.find_opt (fun i -> i.name = name) t.insts with Some i -> i | None -> invalid_arg ("Core_interp: no instance " ^ name)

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
  i.th.armed <- []

let status t name =
  let i = inst t name in
  if i.th.pending <> None then Busy else i.th.status

let find_reg i name =
  match List.find_opt (fun (r : Core.reg) -> r.r_name = name) i.pr.regs with Some r -> r | None -> invalid_arg (Printf.sprintf "%s: no register %s" i.name name)

let write t name rname v =
  let i = inst t name in
  if status t name = Busy then invalid_arg (name ^ ": busy");
  let r = find_reg i rname in
  if r.r_kind <> `Param then invalid_arg (rname ^ ": not a param");
  reg_set i r (B.to_int v)

let read t name rname =
  let i = inst t name in
  let r = find_reg i rname in
  bi r.r_width (reg_get i r)

let find_table i name =
  match List.find_opt (fun (x : Core.table) -> x.t_name = name) i.pr.tables with Some x -> x | None -> invalid_arg (Printf.sprintf "%s: no table %s" i.name name)

let write_elt t name tname k v =
  let i = inst t name in
  let a = table i (find_table i tname) in
  if k < Array.length a then a.(k) <- B.to_int v land 0xFFFF

let read_elt t name tname k =
  let i = inst t name in
  let a = table i (find_table i tname) in
  bi 16 (if k < Array.length a then a.(k) else 0)

let chan_of t name cname =
  let i = inst t name in
  match List.find_opt (fun c -> c.ch.c_name = cname) i.chans with Some c -> c | None -> invalid_arg (Printf.sprintf "%s: no channel %s" name cname)

let push t name cname v =
  let c = chan_of t name cname in
  if Queue.length c.q >= c.ch.depth then (c.overflow <- true; false) else (Queue.add (B.to_int v land 0xFFFF) c.q; true)

let pop t name cname =
  let c = chan_of t name cname in
  match Queue.take_opt c.q with Some v -> Some (bi 16 v) | None -> c.underrun <- true; None

let level t name cname = Queue.length (chan_of t name cname).q
let fifo_flags t name cname = let c = chan_of t name cname in (c.overflow, c.underrun)
let clear_fifo_flags t name cname = let c = chan_of t name cname in c.overflow <- false; c.underrun <- false
let conflict t x = t.conflicts.(index x)
let clear_conflict t x = t.conflicts.(index x) <- false

(* every process of the program has a core version *)
let covers ?(lookup = lookup_default) (prog : Ir.program) = List.for_all (fun (i : Ir.instance) -> lookup i <> None) prog.instances
