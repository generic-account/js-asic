(* cv: the certifying validator (docs/studies/certify.md).

     cv CERT_DIR [INSTANCE ...]      check the certificates (jsc -cert)
     cv -mutants CERT                each op mutated in turn: refuted?

   A certificate names cut points (transaction entries, machine states)
   and, per cut, its timing modes (Barrel_cert's [tmode] lines): the shape
   of each port's queue, the IR's bit grid, and a time bound. The
   validator checks, from every mode of every cut, every ISA path to the
   next cut (loop free: a path that runs 200 ops without one is refused,
   as an uncertifiable program) against the IR's paths to the next state:

   - functional: per pin the same bit drives (enable, level) and reads,
     the same host words popped and pushed, the same end, and every var
     live at the end cut equal in its home;
   - timing: every drive and read at the same cycle on both sides; every
     run's length (the IR's existential: a run takes the target's time)
     witnessed by the ISA's cycles and not negative; the port's contract
     on the ISA side (no overrun of a held result);
   - coverage: for every ISA path some IR path's condition holds (the IR
     choices, under the witnesses);
   - the end state in one of the target cut's modes (the induction step).

   Every mode of every cut checked means: for every input, every
   execution of the program, of any length, makes the IR's events at
   IR-allowed times. No exploration budget.

   Semantics used (the trusted base):
   - ISA: Js_asic.Bisa_step.Make (Smt_comb) (the per-instruction
     reference the RTL is proved against, make formal-isa), with
     Bisa_sem's data semantics;
   - issue: Barrel_model.issue (the issue rule, shared with the
     compiler) on Barrel_time.facts; a blocked op goes at its first slot
     at or after the cycle it can (its slot grid);
   - port: Port_spec (hw/src/port_spec.ml, the definition
     tport_props proves of the RTL: start, txr again, E_read a after
     E_change, the next change b later, a and b as w-bit counts, es
     re-arm from the last read, result valid, over at the next deposit)
     with Barrel_model's pipe / sync figures (the barrel's side);
   - IR: the reference interpreter itself, Interp.Make (Symd) (symd.ml:
     terms for values and times, a branch a fork); this file only relates
     its events and end state to the ISA's. A segment starts with a run
     (the IR's time at a cut is its earliest: any later is allowed);
     witnesses: a drive, read or hunt fixes the last open run before it,
     a pop no event fixes takes its word's arrival, the rest 0.
   - the outside world (assumed): a host word's cycle below 2^28, the
     words of a channel in order; run lengths below 2^30. *)
module S = Jsverif.Smt
module SC = Jsverif.Smt_comb
module B = Js_asic.Bisa
module St = Js_asic.Bisa_step.Make (Jsverif.Smt_comb)
module R = Protodsl.Barrel_model
(* the port's contract (hw/src/port_spec.ml), proved of the RTL by
   tport_props: event times, absolute (unsigned) *)
module K = struct
  include Js_asic.Port_spec.Make (Jsverif.Smt_comb)
  include Times (struct let signed = false end)
end
module I = Protodsl.Ir
module IM = Map.Make (Int)
module SM = Map.Make (String)

exception Unsup of string

let unsup fmt = Printf.ksprintf (fun s -> raise (Unsup s)) fmt
let sp = Printf.sprintf
let trace = Sys.getenv_opt "CV_TRACE" = Some "1"

(* ---------------- time: 32-bit terms ---------------- *)

let tw = 32
let tc n = S.of_int ~width:tw n
let tadd a n = if n = 0 then a else S.add a (tc n)
let tmax a b = S.ite (S.ult a b) b a
let tle = S.ule
let tlt = S.ult
let tvar name = S.var name tw
let z32 (x : S.t) = S.zext x tw
let mulc k x = List.fold_left (fun acc _ -> S.add acc x) (tc 0) (List.init k Fun.id)
let range t = S.ult t (tc (1 lsl 28))
let half (p : S.t) = S.zext (S.extract p (tw - 1) 1) tw

(* ---------------- the certificate's timing part ---------------- *)

(* a port's queue at a cut, and the IR's grid with it *)
type shape_kind = Kidle | Kbusy | Karmf | Karmc | Kentry

type mode = { maddr : int; mport : int; kind : shape_kind; bound : int option (* tI <= x + K *) }

type tcert = { slots : int; cfgs : (int * int) list (* port, mode word: a / b = the line's read point / rest *); modes : mode list }

let read_tcert file =
  let ic = open_in file in
  let slots = ref 1 and cfgs = ref [] and modes = ref [] in
  (try
     while true do
       match String.split_on_char ' ' (input_line ic) with
       | [ "slots"; k ] -> slots := int_of_string k
       | [ "tcfg"; p; m ] -> cfgs := (int_of_string p, int_of_string m) :: !cfgs
       | [ "tmode"; a; p; k; b ] ->
           let kind = match k with "idle" -> Kidle | "busy" -> Kbusy | "armf" -> Karmf | "armc" -> Karmc | "entry" -> Kentry | _ -> failwith ("tmode " ^ k) in
           let b = int_of_string b in
           modes := { maddr = int_of_string a; mport = int_of_string p; kind; bound = (if b < 0 then None else Some b) } :: !modes
       | _ -> ()
     done
   with End_of_file -> ());
  close_in ic;
  { slots = !slots; cfgs = List.rev !cfgs; modes = List.rev !modes }

let show_kind = function Kidle -> "idle" | Kbusy -> "busy" | Karmf -> "armf" | Karmc -> "armc" | Kentry -> "entry"


(* ---------------- IR side: the interpreter, symbolic ---------------- *)

module Sym = Protointerp.Interp.Make (Symd)

let param_name id k = sp "v%d.%d" id k

(* a var's value at a cut: its home words (16-bit symbols, the low bits
   used), MSB first *)
let cutval ns id width =
  let n = (width + 15) / 16 in
  S.concat_list (List.init n (fun i -> let k = n - 1 - i in let wk = min 16 (width - (16 * k)) in S.extract (S.var (ns ^ param_name id k) 16) (wk - 1) 0))

let line_key = Jscompile.Barrel_lower.line_key

(* a line's idle level on its wire (the bit unit's release level) *)
let wire_idle (l : I.line) = if not l.inverted then l.idle else match l.idle with High -> Low | Low -> High | Released -> Released

(* what an IR path shows, per line *)
type irun = {
  e : Sym.engine;
  fin : Sym.seg_end;
  obs : (S.t, S.t, S.t, Symd.level) Protointerp.Interp.obs list;
  ipc : S.t list;
  iassume : S.t list;
  delays : string list;
  pv : S.t * S.t; (* the mode line's bit time and read point, IR terms *)
}

let unsup_of = function Protointerp.Interp.Unsupported m -> Some m | Unsup m -> Some m | _ -> None
(* ---------------- ISA side ---------------- *)

type shape =
  | Idle
  | Busy of { left : S.t; lr : S.t; fin : S.t } (* the last item queued: the cycle it left the buffer, its last read, its end (the next change due) *)
  | Arm of { x : S.t; n : int } (* a repeating RX word, its next start: the first edge at or after x *)

type xport = { cfg : S.t IM.t; shape : shape }

type xev =
  | Xslot of { line : string; oe : S.t; tx : S.t; rx : S.t option; t : S.t }
  | Xarm of string * S.t * S.t (* the re-arm x, the fall found *)
  | Xpush of int * S.t
  | Xpop of int * S.t (* the channel, the cycle *)

type xst = {
  th : St.st;
  pc : int;
  page : S.t IM.t;
  ports : xport IM.t;
  org : S.t; (* the issue rule's origin: the cycle of the op before the first *)
  ibase : int;
  ilast : (int * R.facts) list;
  now : S.t; (* the issue cycle of the last op *)
  xevs : xev list;
  xpc : S.t list;
  xpos : int SM.t;
  faults : (string * S.t) list; (* a port fault under this condition *)
  nops : int;
  ns : string;
  units : (S.t * S.t * int) list; (* the port's read point and bit time as used, as names: (a, a + b, port) *)
  defs : S.t list; (* definitions of named times (name = term): part of the path condition, left out of the first, abstract try *)
}

type xfin = Xat of int | Xdone | Xfail of int | Xstuck of string

type env = {
  ops : B.op array;
  cert : Cert.t;
  tc : tcert;
  g : int;
  cuts : int list;
  chan_width : int -> int;
}

let xsplit st c f g =
  match S.to_bool c with
  | Some true -> f st
  | Some false -> g st
  | None -> f { st with xpc = c :: st.xpc } @ g { st with xpc = S.bnot c :: st.xpc }

let issue env st (op : B.op) =
  let s = { R.g = env.g; base = st.ibase; last = st.ilast } in
  let off = R.issue s (Jscompile.Barrel_time.facts op) in
  (S.add st.org (tc off), { st with ibase = s.base; ilast = s.last })

(* the op issued at t0 blocks until it can go at cycle r: its first slot
   at or after r (the thread's slots every g cycles from t0) *)
let block env st (op : B.op) t0 r k =
  xsplit st (tle r t0)
    (fun st -> k st t0)
    (fun st ->
      let tn = tvar (sp "%sT@%d#%d" st.ns st.pc st.nops) in
      let lg = let rec go n = if 1 lsl n >= env.g then n else go (n + 1) in go 0 in
      let on_grid = if lg = 0 then S.tru else S.eq (S.extract (S.sub tn t0) (lg - 1) 0) (S.zero lg) in
      let c = S.ands [ tle r tn; tlt tn (tadd r env.g); on_grid; range tn ] in
      k { st with xpc = c :: st.xpc; org = tn; ibase = 0; ilast = [ (0, Jscompile.Barrel_time.facts op) ] } tn)

let xnext st k = let n = Option.value ~default:0 (SM.find_opt k st.xpos) in (n, { st with xpos = SM.add k (n + 1) st.xpos })
let port st p = match IM.find_opt p st.ports with Some x -> x | None -> { cfg = IM.empty; shape = Idle }
let set_port st p x = { st with ports = IM.add p x st.ports }
let lkey env p = match List.assoc_opt p env.cert.ports with Some k -> k | None -> unsup "port %d not in the certificate" p
let chan_id env ix = match List.assoc_opt ix env.cert.chans with Some c -> c | None -> unsup "channel %d not in the certificate" ix
(* the port's a and a + b, as names defined by the config (so that a
   slot's cycle is s + j u on both sides, once u's equality with the IR's
   bit time is shown: see [pairs]) *)
let cfg_ab st p =
  let x = port st p in
  match (IM.find_opt 1 x.cfg, IM.find_opt 2 x.cfg) with
  | Some a, Some b ->
      let ua = tvar (sp "%su%d.a.%d" st.ns p a.S.id) and ubt = tvar (sp "%su%d.bt.%d.%d" st.ns p a.S.id b.S.id) in
      let ph x = K.phase ~w:Js_asic.Tport.default.w ~tick:0 x in
      let st = { st with xpc = S.eq ua (z32 (ph a)) :: S.eq ubt (z32 (K.bit_time ~a:(ph a) ~b:(ph b))) :: st.xpc; units = (ua, ubt, p) :: st.units } in
      (ua, ubt, st)
  | _ -> unsup "port %d: a / b not configured" p

let page_word st off = match IM.find_opt off st.page with Some v -> v | None -> S.var (sp "%sj.pg%d" st.ns off) 16

let exec_word env (st : xst) ~q ~mem =
  let word = SC.of_int ~width:32 (B.encode_a env.ops.(st.pc)) in
  let gl = S.fls and on = S.tru in
  let ports20 v = S.of_int ~width:20 v in
  let e : St.env_x =
    { time = S.var (sp "%sj.time@%d" st.ns st.nops) 16; treached = gl; txr = ports20 0xFFFFF; rxv = ports20 0xFFFFF; busy = ports20 0; pflags = List.init 20 (fun _ -> S.zero 5);
      q = List.init 20 (fun _ -> q); pin_low = S.zero 20; data = S.of_int ~width:8 0xFF; room = S.of_int ~width:8 0xFF; level = S.zero 8; fired = S.zero 8; c_q = S.zero 16;
      t_ok = on; t_addr = S.zero 10; stash_other = gl; page = S.zero 6; polys = List.init 4 (fun _ -> S.zero 32) }
  in
  let x = St.exec ~st:st.th ~word ~addr:(SC.of_int ~width:12 st.pc) ~e in
  let mem_dout = match S.to_int x.mem_addr with Some a when S.to_bool x.mem_ren = Some true -> mem a | _ -> S.zero 16 in
  let w = St.finish ~st0:st.th x { time_w = S.zero 16; txr_w = ports20 0xFFFFF; lvl_w = S.zero 20; drv_w = S.zero 20; busy_w = S.zero 20; mem_dout } in
  (x, w)

(* one op; then on to the next pc (a fork on a branch's condition) *)
let rec xrun env (st : xst) : (xst * xfin) list =
  if st.nops > 0 && List.mem st.pc env.cuts then [ (st, Xat st.pc) ]
  else if st.nops > 200 then unsup "200 ops without a cut (a loop the certificate does not cut)"
  else
    let op = env.ops.(st.pc) in
    if trace then Printf.eprintf "  isa %s@%d %s\n%!" st.ns st.pc (B.show op);
    let t0, st = issue env st op in
    let st = { st with nops = st.nops + 1 } in
    let go ?(q = S.zero 16) ?(mem = fun a -> S.var (sp "%sj.mem%d" st.ns a) 16) st t =
      let x, w = exec_word env { st with now = t } ~q ~mem in
      let st = { st with now = t; th = w.st_f } in
      let st = match (S.to_bool x.mem_wen, S.to_int x.mem_addr, op) with Some true, Some a, St _ -> { st with page = IM.add a x.mem_din st.page } | _ -> st in
      match op with
      | B.Done -> [ (st, Xdone) ]
      | B.Fail { e } -> [ (st, Xfail e) ]
      | _ -> (
          let rec pcs (t : S.t) = match S.to_int t with Some a -> [ ([], a) ] | None -> (match S.ite_parts t with Some (c, a, b) -> List.map (fun (l, x) -> (c :: l, x)) (pcs a) @ List.map (fun (l, x) -> (S.bnot c :: l, x)) (pcs b) | None -> unsup "a computed jump") in
          match pcs w.pc_f with
          | [ ([], a) ] -> xrun env { st with pc = a }
          | l -> List.concat_map (fun (cs, a) -> xrun env { st with pc = a; xpc = cs @ st.xpc }) l)
    in
    match op with
    | B.Ld { off; _ } -> go ~mem:(fun _ -> page_word st off) st t0
    | B.St _ | B.Nop | B.Alu _ | B.Ldi _ | B.Jmp _ | B.Bi _ | B.B _ | B.Dbnz _ | B.Done | B.Fail _ -> go st t0
    | B.Pop { ch; pair = false; nowait = false; _ } ->
        let cid = chan_id env ch in
        let k, st = xnext st (sp "host%d" cid) in
        let h = tvar (sp "%shpush[%d]#%d" st.ns cid k) in
        let hw = S.var (sp "%shost[%d]#%d" st.ns cid k) 16 in
        (* the host writes values of the channel's width (Bhost push: an
           entry's bits above it are 0) *)
        let w = env.chan_width cid in
        let hw = if w >= 16 then hw else S.zext (S.extract hw (w - 1) 0) 16 in
        block env st op t0 h (fun st t -> go ~mem:(fun _ -> hw) { st with xevs = Xpop (cid, t) :: st.xevs } t)
    | B.Push { ch; pair = false; _ } ->
        (* the host drains rx_data: room (an assumption, docs/studies/certify.md) *)
        let st' = st in
        let x, _ = exec_word env { st' with now = t0 } ~q:(S.zero 16) ~mem:(fun _ -> S.zero 16) in
        let st = { st with xevs = Xpush (chan_id env ch, x.mem_din) :: st.xevs } in
        go st t0
    | B.Pcfg { p; reg; _ } -> (
        let pt = port st p in
        match pt.shape with
        | Idle ->
            let x, _ = exec_word env { st with now = t0 } ~q:(S.zero 16) ~mem:(fun _ -> S.zero 16) in
            if reg > 2 then unsup "PCFG extended register";
            go (set_port st p { pt with cfg = IM.add reg x.p_wd pt.cfg }) t0
        | Busy _ -> unsup "PCFG on a busy port (waits for its end: not modelled)"
        | Arm _ -> [ (st, Xstuck (sp "PCFG p%d while a repeating RX word is current: it waits for idle for ever" p)) ])
    | B.Pabort { p } -> go (set_port st p { (port st p) with shape = Idle }) t0
    | B.Out { p; n = N n; f; _ } -> (
        let pt = port st p in
        let line = lkey env p in
        let a, bt, st = cfg_ab st p in
        let mode = match IM.find_opt 0 pt.cfg with Some m -> S.to_int m | None -> None in
        if f.seg || f.mon || f.arb then unsup "segment / mon / arb items";
        if f.tx && not f.keep && not f.rep then (
          if mode <> Some 3 && mode <> Some 1 && mode <> Some 0 && mode <> Some 2 then unsup "TX on port mode %s" (match mode with Some m -> string_of_int m | None -> "?");
          (* accepted at W = t + pipe once txr: on an idle port at once,
             else from the cycle after the item before left the buffer
             (Port_spec.Times.ready); starts at the later of the queue's
             end and W + accept (Port_spec.Times.start) *)
          let ready = match pt.shape with Busy { left; _ } -> S.sub (K.ready ~left) (tc R.pipe) | Idle -> tc 0 | Arm _ -> unsup "TX on an armed port" in
          block env st op t0 ready (fun st t ->
              let x, _ = exec_word env { st with now = t } ~q:(S.zero 16) ~mem:(fun _ -> S.zero 16) in
              let wd = x.p_wd in
              let wcyc = tadd t R.pipe in
              let s, left =
                match pt.shape with
                | Busy { fin; lr; _ } -> (K.start ~due:fin ~write:wcyc, K.left ~write:wcyc ~pop:lr)
                | _ -> (K.start_idle ~write:wcyc, K.left ~write:wcyc ~pop:(tc 0))
              in
              let st = List.fold_left (fun st j -> { st with xevs = Xslot { line; oe = S.tru; tx = S.bit wd j; rx = None; t = K.change_j ~start:s ~bt j } :: st.xevs }) st (List.init n Fun.id) in
              go (set_port st p { pt with shape = Busy { left; lr = K.read_j ~start:s ~a ~bt (n - 1); fin = K.change_j ~start:s ~bt n } }) t))
        else if f.keep && f.rep && not f.tx then (
          if mode <> Some 1536 && mode <> Some 1537 then unsup "an RX word on port mode %s (the prototype: es on the fall)" (match mode with Some m -> string_of_int m | None -> "?");
          match pt.shape with
          | Idle -> go (set_port st p { pt with shape = Arm { x = K.start_idle ~write:(tadd t0 R.pipe); n } }) t0
          | _ -> unsup "an RX word on a busy port")
        else unsup "OUT flags")
    | B.In { p; n = N n; al = Lsb; _ } -> (
        let pt = port st p in
        let line = lkey env p in
        let a, bt, st = cfg_ab st p in
        match pt.shape with
        | Arm { x; n = n' } when n = n' ->
            (* the next character: the first fall seen at or after x *)
            let k, st = xnext st ("fall:" ^ line) in
            let fall = tvar (sp "%sfall[%s]#%d" st.ns line k) in
            let reads = List.init n (fun j -> (S.var (sp "%srx[%s]#%d.%d" st.ns line k j) 1, K.read_j ~start:fall ~a ~bt j)) in
            let st = { st with xpc = tle x fall :: range fall :: st.xpc; xevs = Xarm (line, x, fall) :: st.xevs } in
            let st = List.fold_left (fun st (v, t) -> { st with xevs = Xslot { line; oe = S.fls; tx = S.fls; rx = Some v; t } :: st.xevs }) st reads in
            let r_last = tvar (sp "%sRlast[%s]#%d" st.ns line k) in
            let st = { st with xpc = range r_last :: st.xpc; defs = S.eq r_last (snd (List.nth reads (n - 1))) :: st.defs } in
            (* the result: valid after the last read, in q[15:16-n] *)
            let q = S.concat_list (List.init 16 (fun i -> let pos = 15 - i in if pos >= 16 - n then fst (List.nth reads (pos - (16 - n))) else S.fls)) in
            block env st op t0 (tadd r_last R.sync) (fun st t ->
                (* taken by the next deposit (the next character's last read,
                   at the earliest a full character after this one's) *)
                let x' = K.hunt_from ~last_read:r_last in
                let next_dep = K.deposit ~last_read:(K.read_j ~start:x' ~a ~bt (n - 1)) in
                let st = { st with faults = (sp "IN @%d takes its result after the next character's deposit: over, a character lost" st.pc, K.overrun ~deposit:next_dep ~take:(tadd t R.pipe)) :: st.faults } in
                go ~q (set_port st p { pt with shape = Arm { x = x'; n } }) t)
        | Arm _ -> unsup "IN of another width than the armed word"
        | _ -> [ (st, Xstuck (sp "IN p%d with no RX word: it waits for ever" p)) ])
    | o -> unsup "op %s" (B.show o)

(* ---------------- segments and obligations ---------------- *)

type verdict = { name : string; ok : bool; msgs : string list; cuts : int; modes : int; segs : int; isa_paths : int; ir_paths : int; pairs : int; queries : int; secs : float }

let off_send = Protodsl.Limits.latency_in + Protodsl.Limits.latency_out

let run_instance ?(quiet = false) solver (prog : I.program) (cert : Cert.t) (tcert : tcert) (inst : I.instance) =
  let t_start = Unix.gettimeofday () in
  let txs = inst.process.transactions in
  if List.length txs <> 1 then unsup "one transaction per process";
  let entry = match cert.entries with [ (0, a) ] -> a | _ -> unsup "one entry" in
  let states = List.filter_map (fun ((t, m, s), a) -> if t = 0 && m = 0 then Some (s, a) else None) cert.states in
  let cuts = List.sort_uniq compare (entry :: List.map snd states) in
  let lines = ref [] in
  Jscompile.Target.process_nodes inst.process (function I.Send (l, _) | I.Receive (l, _, _) -> lines := (line_key l, l) :: !lines | _ -> ());
  let lines = List.sort_uniq compare !lines in
  let chans = ref [] in
  Jscompile.Target.process_nodes inst.process (function I.Pop (c, _) | I.Push (c, _) -> chans := (c.chan_id, c.chan_width) :: !chans | _ -> ());
  let from_host = ref [] in
  Jscompile.Target.process_nodes inst.process (function I.Pop (c, _) | I.Peek (c, _, _) -> from_host := c.chan_id :: !from_host | _ -> ());
  let from_host = !from_host in
  let chan_width c = match List.assoc_opt c !chans with Some w -> w | None -> 16 in
  let line_of_port p = match List.assoc_opt p cert.ports with Some k -> (match List.assoc_opt k lines with Some l -> l | None -> unsup "port %d: no line" p) | None -> unsup "port %d not in the certificate" p in
  (* a pin's line, by the line's key: tx pins drive, rx pins read *)
  let pin_line = Hashtbl.create 8 in
  List.iter
    (fun (k, (l : I.line)) ->
      let mem = function None -> [] | Some (p : I.pin) -> (match p.kind with Lanes m -> m | _ -> [ p ]) in
      List.iter (fun (p : I.pin) -> Hashtbl.replace pin_line p.pin_id k) (mem l.tx @ mem l.rx))
    lines;
  let lkey_of_pin (p : I.pin) = match Hashtbl.find_opt pin_line p.pin_id with Some k -> k | None -> sp "pin%d" p.pin_id in
  let g = R.slot_gap tcert.slots in
  if g < R.worst_separation then unsup "a thread with %d slots (gap %d < the issue rule's worst separation: the cut origin's facts matter)" tcert.slots g;
  let env ns = { ops = cert.ops; cert; tc = tcert; g; cuts; chan_width } in
  let state_of_addr a = List.filter_map (fun (s, a') -> if a' = a then Some s else None) states in
  let addr_of_state s = List.assoc_opt s states in
  let msgs = ref [] and queries = ref 0 and pairs = ref 0 and nseg = ref 0 and nx = ref 0 and ni = ref 0 in
  let fail m = msgs := m :: !msgs in
  let homes = cert.homes in
  let modes_at a = List.filter (fun m -> m.maddr = a) tcert.modes in
  let mport = match tcert.modes with m :: _ -> m.mport | [] -> unsup "no tmode lines in the certificate" in
  if List.exists (fun m -> m.mport <> mport) tcert.modes then unsup "one port per instance";
  let line = line_of_port mport in
  let lk = line_key line in
  let tx_pins = match line.tx with None -> [] | Some p -> (match p.kind with Lanes m -> m | _ -> [ p ]) in
  let mk_grid ns ~next ~scan ~tx =
    let tv n = tvar (ns ^ "g." ^ n) and bv n = S.var (ns ^ "g." ^ n) 1 in
    { Sym.gline = line; fresh = false; next; scan; nrzi = bv "nrzi"; last_read = bv "lr"; c_seen = tv "c"; r_seen = tv "r"; resynced = false; dominant = bv "dom"; hi = tv "hi";
      tx_driven = tx; mid = tv "mid"; on_edge = None; cst = 0 }
  in
  let send_out = List.map (fun p -> (p, wire_idle line)) tx_pins in
  (* the start of a segment from mode m: the ISA's state, the IR's init *)
  let start (m : mode) ns =
    let ti = tvar (ns ^ "tI") and trv = tvar (ns ^ "tr") in
    let hv (id, k) = S.var (ns ^ param_name id k) 16 in
    let regs = Array.init 8 (fun i -> S.var (sp "%sj.r%d" ns i) 16) in
    let page = ref IM.empty in
    List.iter (fun (w, h) -> match h with Cert.Reg r -> regs.(r) <- hv w | Cert.Page off -> page := IM.add off (hv w) !page) homes;
    let fl = { St.z = S.var (ns ^ "j.Z") 1; c = S.var (ns ^ "j.C") 1; n = S.var (ns ^ "j.N") 1; p = S.var (ns ^ "j.P") 1 } in
    let th : St.st =
      { regs = Array.to_list regs; fl; tt = S.var (ns ^ "j.tt") 16; lr = S.var (ns ^ "j.lr") 12; on = List.init 4 (fun _ -> { St.armed = S.fls; src = S.zero 7; vec = S.zero 12 });
        running = S.tru; done_ = S.fls; failed = S.fls; err = S.zero 8; stash_v = S.fls; stash_d = S.zero 16 }
    in
    let pv = ref (tc 0, tc 0) in
    let assume = ref [ range ti; range trv ] in
    let shape, igrid =
      match m.kind with
      | Kentry -> assume := S.eq trv ti :: !assume; (Idle, `None)
      | Kidle -> assume := tle trv ti :: !assume; (Idle, `None)
      | Kbusy ->
          let l = tvar (ns ^ "left") and r = tvar (ns ^ "lr") and f = tvar (ns ^ "fin") in
          assume := [ range l; range r; range f; tle (tadd l 1) f; tle (tadd r 1) f; tle trv f ] @ !assume;
          (Busy { left = l; lr = r; fin = f }, `Send f)
      | Karmf | Karmc ->
          let x = tvar (ns ^ "x") in
          assume := [ range x; tle trv x ] @ (match m.bound with Some k -> [ tle ti (tadd x k) ] | None -> []) @ !assume;
          let n = match List.find_map (fun o -> match o with B.Out { p; n = N n; f; _ } when p = mport && f.rep -> Some n | _ -> None) (Array.to_list cert.ops) with Some n -> n | None -> unsup "armed mode without an RX word" in
          (Arm { x; n }, if m.kind = Karmc then `Recv x else `None)
    in
    (* the IR's engine at the cut: vars and params the cut's symbols, pin
       levels unknown (but at the entry: the transaction's start), the
       grid and release of the mode *)
    let init e =
      List.iter
        (fun (x : I.expr) -> match x.e with I.Reg (I.Shared, n, _) -> unsup "shared var %s" n | I.Reg (_, _, id) -> Sym.set_var e id (cutval ns id x.width) | _ -> ())
        (Sym.reg_exprs e);
      if m.kind <> Kentry then List.iter (fun (id, _) -> Sym.set_out e id { Symd.en = S.var (sp "%sout%d.en" ns id) 1; hi = S.var (sp "%sout%d.hi" ns id) 1 }) (Sym.out_levels e);
      (match igrid with
      | `None -> ()
      | `Send f ->
          Sym.set_grid e (Some (mk_grid ns ~next:(tadd f off_send) ~scan:(tvar (ns ^ "g.scan")) ~tx:true));
          Sym.set_line_out e send_out;
          Sym.set_release e (Some (Sym.Rel_at f, send_out))
      | `Recv x -> Sym.set_grid e (Some (mk_grid ns ~next:(tvar (ns ^ "g.next")) ~scan:(tadd x (-1)) ~tx:false)));
      pv := Sym.line_times e line
    in
    let cfg = match List.assoc_opt mport tcert.cfgs with
      | Some mw when m.kind <> Kentry -> `Cfg mw
      | _ -> `None
    in
    let xst pvv =
      let p, rp = pvv in
      let cfg = match cfg with `Cfg mw -> IM.of_seq (List.to_seq [ (0, S.of_int ~width:16 mw); (1, S.extract rp 15 0); (2, S.extract (S.sub p rp) 15 0) ]) | `None -> IM.empty in
      { th; pc = m.maddr; page = !page; ports = IM.singleton mport { cfg; shape }; org = ti; ibase = 0; ilast = [ (0, R.plain) ]; now = ti; xevs = []; xpc = []; xpos = SM.empty; faults = []; nops = 0; ns; units = []; defs = [] }
    in
    (xst, init, pv, trv, S.ands !assume)
  in
  (* liveness at each state: the vars whose value at the cut reaches what
     the IR does (its events, branches, end time) on a path from it, or a
     var live at the path's next state (a fixpoint) *)
  let live =
    let ids_in ns ts =
      let pre = ns ^ "v" in
      List.sort_uniq compare
        (List.concat_map
           (fun t ->
             List.filter_map
               (fun (x, _) ->
                 if String.length x > String.length pre && String.sub x 0 (String.length pre) = pre then
                   int_of_string_opt (List.hd (String.split_on_char '.' (String.sub x (String.length pre) (String.length x - String.length pre))))
                 else None)
               (S.vars t))
           ts)
    in
    let obs_terms = function
      | Protointerp.Interp.O_drive { lv; t; _ } -> [ lv.Symd.en; lv.hi; t ]
      | O_read { v; t; _ } -> [ v; t ]
      | O_hunt { from; at; _ } -> [ from; at ]
      | O_push { v; dropped; _ } -> [ v; dropped ]
      | O_pop { v; t; _ } -> [ v; t ]
    in
    let per =
      List.map
        (fun (s, a) ->
          let ns = sp "L%d." s in
          let paths =
            match modes_at a with
            | [] -> []
            | m :: _ -> (
                let _, init, _, trv, assume = start m ns in
                try fst (Symd.explore ~base:assume solver ns (fun () -> Sym.segment prog inst ~from:(`State (0, s)) ~now:trv ~init)) with _ -> [])
          in
          let direct =
            List.concat_map
              (fun ((e, _), obs, pc, _, _) -> ids_in ns ((Sym.engine_now e :: pc) @ List.concat_map obs_terms obs))
              paths
          in
          let ends =
            List.filter_map
              (fun ((e, fin), _, _, _, _) ->
                match fin with
                | Sym.S_state s' -> Some (s', List.map (fun (x : I.expr) -> match x.e with I.Reg (_, _, id) -> (id, ids_in ns [ Sym.get_var e id x.width ]) | _ -> (-1, [])) (Sym.reg_exprs e))
                | _ -> None)
              paths
          in
          (s, direct, ends))
        states
    in
    let live = Hashtbl.create 4 in
    List.iter (fun (s, d, _) -> Hashtbl.replace live s (List.sort_uniq compare d)) per;
    let changed = ref true in
    while !changed do
      changed := false;
      List.iter
        (fun (s, _, ends) ->
          let cur = Hashtbl.find live s in
          let add =
            List.concat_map (fun (s', vs) -> let l' = Option.value ~default:[] (Hashtbl.find_opt live s') in List.concat_map (fun (id, u) -> if List.mem id l' then u else []) vs) ends
          in
          let nw = List.sort_uniq compare (cur @ add) in
          if nw <> cur then (Hashtbl.replace live s nw; changed := true))
        per
    done;
    live
  in
  (* the IR's state at a segment's end against the target mode, given the
     ISA's port (the mode's times are the ISA's) *)
  let end_rel sub (xs : xst) (ir : irun) a =
    let ms = modes_at a in
    let pt = port xs mport in
    let p, rp = ir.pv in
    let grid = Sym.get_grid ir.e and rel = Sym.get_release ir.e and lo = Sym.get_line_out ir.e in
    let inow = sub (Sym.engine_now ir.e) in
    let kind =
      match (pt.shape, grid) with
      | Idle, None -> Some Kidle
      | Busy _, Some g when g.tx_driven -> Some Kbusy
      | Arm _, None -> Some Karmf
      | Arm _, Some g when not g.tx_driven -> Some Karmc
      | _ -> None
    in
    match List.find_opt (fun m -> Some m.kind = kind) ms with
    | None ->
        Error (sp "the end at %d fits none of its modes (%s; ISA port %s, IR grid %s)" a (String.concat "," (List.map (fun m -> show_kind m.kind) ms))
          (match pt.shape with Idle -> "idle" | Busy _ -> "busy" | Arm _ -> "armed") (match grid with None -> "none" | Some g -> if g.tx_driven then "send" else "receive"))
    | Some m -> (
        let structural =
          match grid with
          | None -> None
          | Some g ->
              if not (I.(g.gline = line)) then Some "the IR grid is another line's"
              else if g.fresh || g.resynced || g.on_edge <> None || g.cst <> 0 then Some "the IR grid's state (fresh, resynced, ~on_edge, cells) differs from the mode's"
              else None
        in
        let left = List.filter (fun (c, n, tk) -> (n > 0 || tk > 0) && List.mem c from_host) (Sym.fifo_levels ir.e) in
        let structural = if structural = None && left <> [] then Some "a host word taken in but not popped at the cut" else structural in
        match structural with
        | Some why -> Error why
        | None ->
            let cfg_ok =
              match List.assoc_opt mport tcert.cfgs with
              | Some mw ->
                  let get r = match IM.find_opt r pt.cfg with Some v -> v | None -> S.var "unconfigured" 16 in
                  [ ("the port's mode", S.eq (get 0) (S.of_int ~width:16 mw)); ("the port's a = the line's read point", S.eq (z32 (get 1)) rp); ("the port's b = the bit time - a", S.eq (z32 (get 2)) (S.sub p rp)) ]
              | None -> []
            in
            let rel_is f = match rel with Some (Sym.Rel_at c, pins) when pins = send_out -> [ ("the IR's release at the port's queue end", S.eq (sub c) f) ] | _ -> [ ("the IR's release", S.fls) ] in
            let shape_ok =
              match (pt.shape, grid, m.kind) with
              | Busy { left; lr; fin }, Some g, Kbusy ->
                  [ ("left + 1 <= end", tle (tadd left 1) fin); ("last read + 1 <= end", tle (tadd lr 1) fin); ("the IR grid's next change = the port's queue end (as seen)", S.eq (sub g.next) (tadd fin off_send));
                    ("the IR run's earliest end <= the queue end", tle inow fin) ]
                  @ rel_is fin
                  @ if lo = send_out then [] else [ ("the IR's line pins", S.fls) ]
              | Idle, None, Kidle ->
                  [ ("the IR run's earliest end <= the thread's", tle inow xs.now) ]
                  @ (if rel = None then [] else [ ("the IR's release done", S.fls) ])
                  @ if lo = [] then [] else [ ("the IR's line pins", S.fls) ]
              | Arm { x; _ }, g, (Karmf | Karmc) ->
                  (match g with Some g -> [ ("the IR's scan = the port's re-arm", S.eq (tadd (sub g.scan) 1) x) ] | None -> [])
                  @ [ ("the IR run's earliest end <= the re-arm", tle inow x) ]
                  @ (if rel = None then [] else [ ("the IR's release done", S.fls) ])
                  @ (match m.bound with Some k -> [ (sp "the thread at most %d after the re-arm (tmode bound)" k, tle xs.now (tadd x k)) ] | None -> [])
              | _ -> [ ("shape", S.fls) ]
            in
            let lv = match state_of_addr a with s :: _ -> Option.value ~default:[] (Hashtbl.find_opt live s) | [] -> [] in
            let var_ok =
              List.filter_map
                (fun ((id, k), h) ->
                  let xv = match h with Cert.Reg r -> List.nth xs.th.regs r | Cert.Page off -> page_word xs off in
                  match List.find_opt (fun (x : I.expr) -> match x.e with I.Reg (_, _, id') -> id = id' | _ -> false) (Sym.reg_exprs ir.e) with
                  | None -> None
                  | Some { e = I.Reg (kind, _, _); _ } when kind <> I.Param && not (List.mem id lv) -> None
                  | Some x ->
                      let v = sub (Sym.get_var ir.e id x.width) in
                      if 16 * k >= v.S.width then None
                      else
                        let wk = min 16 (v.S.width - (16 * k)) in
                        Some (sp "var v%d.%d in its home" id k, S.eq (S.extract xv (wk - 1) 0) (S.extract v ((16 * k) + wk - 1) (16 * k))))
                homes
            in
            Ok (cfg_ok @ shape_ok @ var_ok))
  in
  let segment (m : mode) =
    incr nseg;
    let ns = sp "s%d." !nseg in
    let xst, init, pvr, trv, assume = start m ns in
    let e = env ns in
    let from = if m.kind = Kentry then `Entry 0 else match state_of_addr m.maddr with s :: _ -> `State (0, s) | [] -> unsup "cut %d: no state" m.maddr in
    let world = ref S.tru in
    let ips =
      try
        List.map
          (fun ((e, fin), obs, ipc, iassume, delays) -> { e; fin; obs; ipc; iassume; delays; pv = !pvr })
          (let ps, w = Symd.explore ~base:assume solver ns (fun () -> Sym.segment prog inst ~from ~now:(S.add trv (Symd.delay ())) ~init) in
           world := w;
           ps)
      with ex -> (match unsup_of ex with Some u -> fail (sp "@%d %s: IR: unsupported: %s" m.maddr (show_kind m.kind) u); [] | None -> raise ex)
    in
    let pvv = match ips with r :: _ -> r.pv | [] -> (tc 0, tc 0) in
    let xs0 = xst pvv in
    let xps = try xrun e xs0 with Unsup u -> fail (sp "@%d %s: ISA: unsupported: %s" m.maddr (show_kind m.kind) u); [] in
    nx := !nx + List.length xps;
    ni := !ni + List.length ips;
    let pl, rpl = pvv in
    List.iter
      (fun ((xs : xst), xf) ->
        (match xf with
        | Xstuck why ->
            incr queries;
            (match S.Solver.check solver (S.ands (assume :: xs.xpc)) with S.Solver.Sat _ -> fail (sp "@%d %s: the ISA blocks for ever: %s" m.maddr (show_kind m.kind) why) | _ -> ())
        | _ -> ());
        let xevs = List.rev xs.xevs in
        let usub_t = Hashtbl.create 4 in
        List.iter (fun ((ua : S.t), (ubt : S.t), _) -> (match ua.node with S.Var n -> Hashtbl.replace usub_t n rpl | _ -> ()); match ubt.node with S.Var n -> Hashtbl.replace usub_t n pl | _ -> ()) xs.units;
        let usub t = S.subst (fun n -> Hashtbl.find_opt usub_t n) t in
        let x_drv l = List.filter_map (function Xslot r when r.line = l && r.rx = None -> Some (r.oe, r.tx, r.t) | _ -> None) xevs in
        let x_rd l = List.filter_map (function Xslot r when r.line = l -> Option.map (fun v -> (v, r.t)) r.rx | _ -> None) xevs in
        let x_arm l = List.filter_map (function Xarm (l', x, f) when l' = l -> Some (x, f) | _ -> None) xevs in
        (* per IR path: the substitution (its reads and edges := the ISA's,
           its run lengths := witnesses), the obligations, the condition *)
        let per_ir (ir : irun) =
          let why = ref [] and obl = ref [] in
          let add n c = obl := (n, c) :: !obl and shape msg = why := msg :: !why in
          let sigma = Hashtbl.create 16 in
          let sub t = S.subst (fun n -> Hashtbl.find_opt sigma n) t in
          let is_delay n = List.mem n ir.delays in
          (* the run lengths in a time not yet witnessed: all but the last 0,
             the last := the ISA's cycle less the rest *)
          let witness name tau x =
            let free = List.filter (fun n -> is_delay n && not (Hashtbl.mem sigma n)) (List.map fst (S.vars tau)) in
            let free = List.filter (fun n -> List.mem n free) ir.delays in
            match List.rev free with
            | [] -> ()
            | last :: others ->
                List.iter (fun n -> Hashtbl.replace sigma n (tc 0)) others;
                Hashtbl.replace sigma last (tc 0);
                let tau0 = sub tau in
                Hashtbl.replace sigma last (S.sub x tau0);
                add (sp "%s: a run's length in its window (not negative)" name) (tle tau0 x)
          in
          let cnt = Hashtbl.create 8 in
          let next k = let n = Option.value ~default:0 (Hashtbl.find_opt cnt k) in Hashtbl.replace cnt k (n + 1); n in
          let ip = ref [] and ipop = Hashtbl.create 4 and pops = ref [] in
          List.iter
            (function
              | Protointerp.Interp.O_drive { pin; lv; t; bit = true } ->
                  let l = lkey_of_pin pin in
                  let j = next ("d" ^ l) in
                  (match List.nth_opt (x_drv l) j with
                  | Some (xo, xt, xtm) ->
                      witness (sp "line %s drive %d" l j) t xtm;
                      let en = sub lv.Symd.en and hi = sub lv.hi in
                      add (sp "line %s slot %d: driven alike" l j) (S.band (S.eq xo en) (S.implies xo (S.eq xt hi)));
                      add (sp "line %s slot %d: at the same cycle" l j) (S.eq (usub xtm) (usub (sub t)))
                  | None -> ())
              | O_drive _ -> ()
              | O_read { pin; v; t } ->
                  let l = lkey_of_pin pin in
                  let j = next ("r" ^ l) in
                  (match List.nth_opt (x_rd l) j with
                  | Some (xv, xtm) ->
                      witness (sp "line %s read %d" l j) t xtm;
                      (match v.S.node with S.Var n -> Hashtbl.replace sigma n xv | _ -> ());
                      add (sp "line %s read %d: at the same cycle" l j) (S.eq (usub xtm) (usub (sub t)))
                  | None -> ())
              | O_hunt { pin; from; at } ->
                  let l = lkey_of_pin pin in
                  let j = next ("h" ^ l) in
                  (match List.nth_opt (x_arm l) j with
                  | Some (x, f) ->
                      witness (sp "line %s receive %d's hunt" l j) from x;
                      (match at.S.node with S.Var n -> Hashtbl.replace sigma n f | _ -> ());
                      add (sp "line %s receive %d: the port hunts from the IR's scan" l j) (S.eq x (sub from))
                  | None -> ())
              | O_push { ch; v; dropped } ->
                  ip := (ch.chan_id, v, dropped) :: !ip
              | O_pop { ch; t; _ } ->
                  let j = Option.value ~default:0 (Hashtbl.find_opt ipop ch.chan_id) in
                  pops := (ch.chan_id, j, t) :: !pops;
                  Hashtbl.replace ipop ch.chan_id (j + 1))
            ir.obs;
          (* counts per line *)
          let ikeys = List.sort_uniq compare (List.map fst lines) in
          List.iter
            (fun l ->
              let c k = Option.value ~default:0 (Hashtbl.find_opt cnt (k ^ l)) in
              if c "d" <> List.length (x_drv l) then shape (sp "line %s: %d bit drives (ISA) vs %d (IR)" l (List.length (x_drv l)) (c "d"));
              if c "r" <> List.length (x_rd l) then shape (sp "line %s: %d reads (ISA) vs %d (IR)" l (List.length (x_rd l)) (c "r"));
              if c "h" <> List.length (x_arm l) then shape (sp "line %s: %d receive starts (ISA) vs %d (IR)" l (List.length (x_arm l)) (c "h")))
            ikeys;
          (* the ISA uses no line the IR does not *)
          List.iter (function Xslot r when not (List.mem r.line ikeys) -> shape ("ISA line " ^ r.line ^ " not the IR's") | _ -> ()) xevs;
          (* host words *)
          let ip = List.rev !ip in
          let chs = List.sort_uniq compare (List.filter_map (function Xpush (c, _) | Xpop (c, _) -> Some c | _ -> None) xevs @ List.map (fun (c, _, _) -> c) ip @ Hashtbl.fold (fun c _ a -> c :: a) ipop []) in
          List.iter
            (fun c ->
              let xp = List.filter_map (function Xpush (c', v) when c' = c -> Some v | _ -> None) xevs in
              let yp = List.filter_map (fun (c', v, d) -> if c' = c then Some (v, d) else None) ip in
              let np = List.length (List.filter (function Xpop (c', _) -> c' = c | _ -> false) xevs) and nq = Option.value ~default:0 (Hashtbl.find_opt ipop c) in
              if np <> nq then shape (sp "channel %d: %d pops (ISA) vs %d (IR)" c np nq);
              if List.length xp <> List.length yp then shape (sp "channel %d: %d pushes (ISA) vs %d (IR)" c (List.length xp) (List.length yp))
              else
                List.iteri
                  (fun j (x, (y, d)) ->
                    let w = y.S.width in
                    add (sp "channel %d push %d: the same word" c j) (S.eq (S.extract x (w - 1) 0) (sub y));
                    add (sp "channel %d push %d: not dropped (the IR's FIFO full)" c j) (S.bnot (sub d)))
                  (List.combine xp yp))
            chs;
          List.iter (fun (n, c) -> add n (S.bnot c)) xs.faults;
          (* the runs to a pop no later event witnessed: the first as long as
             the word's arrival needs, the rest 0 (the segment's j-th pop
             takes its j-th word; the IR tests for it after its first run) *)
          List.iter
            (fun (c, j, t) ->
              let hp = tvar (sp "%shpush[%d]#%d" xs.ns c j) in
              let free = List.filter (fun n -> is_delay n && not (Hashtbl.mem sigma n)) (List.map fst (S.vars t)) in
              match List.filter (fun n -> List.mem n free) ir.delays with
              | [] -> ()
              | first :: others ->
                  List.iter (fun n -> Hashtbl.replace sigma n (tc 0)) (first :: others);
                  let tau0 = sub t in
                  Hashtbl.replace sigma first (S.sub (tmax tau0 hp) tau0))
            (List.rev !pops);
          (* the run lengths no event witnessed: 0 *)
          List.iter (fun n -> if not (Hashtbl.mem sigma n) then Hashtbl.replace sigma n (tc 0)) ir.delays;
          (* the line's units: lemmas, then rewrites *)
          List.iter (fun (ua, ubt, _) -> add "the port's a = the line's read point" (S.eq ua rpl); add "the port's a + b = the line's bit time" (S.eq ubt pl)) (List.sort_uniq compare xs.units);
          (match (xf, ir.fin) with
          | Xat a, Sym.S_state s -> (
              match addr_of_state s with
              | Some a' when a' = a -> (match end_rel sub xs ir a with Ok l -> List.iter (fun (n, c) -> add ("at the end: " ^ n) (usub c)) l | Error m -> shape m)
              | _ -> shape (sp "ends differ: ISA at %d, IR at state %d (%s)" a s (match addr_of_state s with Some a' -> string_of_int a' | None -> "no address")))
          | Xdone, S_done -> ()
          | Xfail e, S_fail e' when e = e' -> ()
          | _, S_violation v -> shape ("the IR is late: " ^ v)
          | Xstuck _, _ -> shape "the ISA blocks"
          | _ -> shape "ends differ");
          let cond = S.ands (List.map sub (ir.ipc @ ir.iassume)) in
          (List.rev !why, List.rev !obl, cond, sub)
        in
        let irs = List.map (fun ir -> (ir, per_ir ir)) ips in
        let pcs_abs = S.ands ([ assume; !world ] @ xs.xpc) in
        let pcs = S.band pcs_abs (S.ands xs.defs) in
        let check q =
          if S.to_bool q = Some false then S.Solver.Unsat
          else (
            incr queries;
            let t0 = Unix.gettimeofday () in
            (* a fresh solver per pair (bitwuzla's incremental mode is far
               slower on these: one query 5 s alone, over 10 min after the
               prunes) *)
            let a =
              let ls = S.Solver.create () in
              let a = S.Solver.check ls q in
              S.Solver.close ls;
              a
            in
            if trace then Printf.eprintf "query %d from %d %s: %.2fs\n%!" !queries m.maddr (show_kind m.kind) (Unix.gettimeofday () -. t0);
            a)
        in
        (* abstract first (the named times' definitions left out), then whole *)
        let check2 body = match check (S.band pcs_abs body) with S.Solver.Unsat -> S.Solver.Unsat | _ when xs.defs <> [] -> check (S.band pcs body) | a -> a in
        let good (why, ob, cond, _) = if why <> [] then S.fls else S.band cond (S.ands (List.map snd ob)) in
        let pair_bad =
          List.filter_map
            (fun (ir, ((why, ob, cond, _) as r)) ->
              incr pairs;
              let q = if why <> [] then cond else S.band cond (S.bnot (S.ands (List.map snd ob))) in
              match check2 q with S.Solver.Unsat -> None | a -> Some (ir, r, a))
            irs
        in
        let cover = S.bnot (S.ors (List.map (fun (_, (_, _, cond, _)) -> cond) irs)) in
        let covered () = match check2 cover with S.Solver.Unsat -> None | a -> Some a in
        let refute model why_l (ir, (why, ob, _, sub)) =
          let env = S.env_of model in
          if Sys.getenv_opt "CV_TRACE" = Some "3" then (
            (match Sym.get_grid ir.e with Some g -> Printf.eprintf "   IR end scan = %s, now %s\n" (S.show (S.eval env (sub g.scan))) (S.show (S.eval env (sub (Sym.engine_now ir.e)))) | None -> Printf.eprintf "   IR end: no grid\n");
            (match (port xs mport).shape with Arm { x; _ } -> Printf.eprintf "   ISA end re-arm %s\n" (S.show (S.eval env x)) | _ -> ());
            List.iter (fun n -> Printf.eprintf "   %s := %s\n" n (S.show (S.eval env (sub (S.var n 32))))) ir.delays;
            List.iter (fun (k, v) -> Printf.eprintf "   model %s = %s\n" k (match S.to_int (S.const_bits v) with Some n -> string_of_int n | None -> v)) model);
          let bad = if why <> [] then why else List.filter_map (fun (n, c) -> match S.to_int (S.eval env c) with Some 0 -> Some n | _ -> None) ob in
          let show_t t = match S.to_int (S.eval env t) with Some v -> string_of_int v | None -> S.show (S.eval env t) in
          let xs_ = String.concat "; " (List.filter_map (function Xslot r -> Some (sp "%s@%s" (match r.rx with Some _ -> "rd" | None -> "tx=" ^ show_t r.tx) (show_t r.t)) | Xarm (_, x, _) -> Some ("hunt@" ^ show_t x) | Xpush (c, v) -> Some (sp "push%d %s" c (show_t v)) | Xpop (c, t) -> Some (sp "pop%d@%s" c (show_t t))) xevs) in
          let is_ =
            String.concat "; "
              (List.filter_map
                 (function
                   | Protointerp.Interp.O_drive { lv; t; bit = true; _ } -> Some (sp "tx=%s@%s" (show_t (sub lv.Symd.hi)) (show_t (sub t)))
                   | O_drive _ -> None
                   | O_read { t; _ } -> Some ("rd@" ^ show_t (sub t))
                   | O_hunt { from; _ } -> Some ("hunt@" ^ show_t (sub from))
                   | O_push { ch; v; _ } -> Some (sp "push%d %s" ch.chan_id (show_t (sub v)))
                   | O_pop { ch; _ } -> Some (sp "pop%d" ch.chan_id))
                 ir.obs)
          in
          let inputs = String.concat " " (List.filter_map (fun (k, v) -> if String.length k > 2 && (String.contains k '#' || List.exists (fun suf -> Filename.check_suffix k suf) [ ".fin"; ".start"; ".tr"; ".tI"; "g.scan"; "g.c" ]) then Some (sp "%s=%s" k (match S.to_int (S.const_bits v) with Some n -> string_of_int n | None -> v)) else None) model) in
          fail
            (sp "REFUTED from %d (%s), ISA path to %s, IR path to %s:%s\n   broken: %s\n   ISA: %s\n   IR:  %s\n   inputs: %s" m.maddr (show_kind m.kind)
               (match xf with Xat a -> string_of_int a | Xdone -> "done" | Xfail e -> "fail " ^ string_of_int e | Xstuck _ -> "stuck")
               (match ir.fin with S_state s -> "state " ^ string_of_int s | S_done -> "done" | S_fail e -> "fail " ^ string_of_int e | S_violation _ -> "late")
               why_l
               (String.concat "; " (List.filteri (fun i _ -> i < 4) bad)) xs_ is_ (String.sub inputs 0 (min 600 (String.length inputs))))
        in
        match pair_bad with
        | [] -> (
            match covered () with
            | None -> ()
            | Some (S.Solver.Sat model) -> (match irs with r :: _ -> refute model " (no IR path's choices fit the ISA's)" r | [] -> fail (sp "@%d: no IR path" m.maddr))
            | Some (S.Solver.Unknown x) -> fail ("solver: " ^ x)
            | Some S.Solver.Unsat -> ())
        | bad -> (
            (* some IR path does not fit: does another, under every input? *)
            match check2 (S.bnot (S.ors (List.map (fun (_, r) -> good r) irs))) with
            | S.Solver.Unsat -> ()
            | S.Solver.Unknown x -> fail ("solver: " ^ x)
            | S.Solver.Sat model -> (
                let env = S.env_of model in
                let holds (_, (_, _, cond, _)) = S.to_int (S.eval env cond) = Some 1 in
                match List.find_opt holds irs with
                | Some r -> refute model "" r
                | None ->
                    if Sys.getenv_opt "CV_TRACE" = Some "3" then
                      List.iteri
                        (fun i ((ir : irun), (why, _, _, sub)) ->
                          Printf.eprintf "  IR path %d (%s):\n" i (String.concat "; " why);
                          List.iter (fun c -> if S.to_int (S.eval env (sub c)) <> Some 1 then Printf.eprintf "     false: %s\n" (let x = S.show c in String.sub x 0 (min 300 (String.length x)))) (ir.ipc @ ir.iassume))
                        irs;
                    (match bad with (ir, r, _) :: _ -> refute model " (no IR path's choices fit)" (ir, r) | [] -> ()))))
      xps
  in
  List.iter (fun m -> try segment m with Unsup u -> fail (sp "@%d %s: unsupported: %s" m.maddr (show_kind m.kind) u) | Protointerp.Interp.Unsupported u -> fail (sp "@%d %s: IR: unsupported: %s" m.maddr (show_kind m.kind) u)) tcert.modes;
  (* every cut has a mode; the entry's is the entry mode *)
  if not (List.exists (fun m -> m.maddr = entry && m.kind = Kentry) tcert.modes) then fail "no entry mode";
  List.iter (fun (s, a) -> if modes_at a = [] then fail (sp "state %d (@%d): no mode" s a)) states;
  { name = cert.board ^ "/" ^ cert.instance; ok = !msgs = []; msgs = List.rev !msgs; cuts = List.length cuts; modes = List.length tcert.modes; segs = !nseg; isa_paths = !nx; ir_paths = !ni; pairs = !pairs; queries = !queries; secs = Unix.gettimeofday () -. t_start }
let boards = All_boards.all

let check_file ?(ops = None) solver file =
  let cert = Cert.read file in
  let cert = match ops with Some o -> { cert with ops = o } | None -> cert in
  let tcert = read_tcert file in
  let prog = match List.assoc_opt cert.board boards with Some p -> p | None -> failwith ("no board " ^ cert.board) in
  let ir = Protodsl.Proto.ir prog in
  let inst = List.find (fun (i : I.instance) -> i.i_name = cert.instance) ir.instances in
  try run_instance solver ir cert tcert inst
  with Unsup u -> { name = cert.board ^ "/" ^ cert.instance; ok = false; msgs = [ "unsupported: " ^ u ]; cuts = 0; modes = 0; segs = 0; isa_paths = 0; ir_paths = 0; pairs = 0; queries = 0; secs = 0. }

let report v =
  Printf.printf "%s %s: %d cuts, %d modes, %d segments, %d+%d paths, %d pairs, %d SMT, %.2f s\n" (if v.ok then "PROVED" else "REFUTED") v.name v.cuts v.modes v.segs v.isa_paths v.ir_paths v.pairs v.queries v.secs;
  List.iter (fun m -> Printf.printf "  %s\n" m) v.msgs

let mutants file =
  let cert = Cert.read file in
  let solver = S.Solver.create () in
  let mutate (o : B.op) : B.op option =
    match o with
    | Ldi r -> Some (Ldi { r with imm = r.imm lxor 1 })
    | Alu ({ f = EXT | INS | BREV | SET | PAR; _ } as r) -> Some (Alu { r with aux = r.aux lxor 1 })
    | Alu ({ b = I i; _ } as r) -> Some (Alu { r with b = I (i lxor 1) })
    | Alu ({ b = R x; _ } as r) -> Some (Alu { r with b = R ((x + 1) mod 8) })
    | Bi r -> Some (Bi { r with imm = r.imm lxor 1 })
    | Out ({ n = N k; _ } as r) when k > 1 -> Some (Out { r with n = N (k - 1) })
    | In ({ n = N k; _ } as r) when k > 1 -> Some (In { r with n = N (k - 1) })
    | Pcfg ({ b = I i; _ } as r) -> Some (Pcfg { r with b = I (i lxor 1) })
    | Push r -> Some (Push { r with rd = (r.rd + 1) mod 8 })
    | _ -> None
  in
  let total = ref 0 and killed = ref 0 in
  Array.iteri
    (fun a o ->
      match mutate o with
      | None -> ()
      | Some o' ->
          incr total;
          let ops = Array.copy cert.ops in
          ops.(a) <- o';
          let v = check_file ~ops:(Some ops) solver file in
          if not v.ok then incr killed else Printf.printf "survivor @%d: %s -> %s\n%!" a (B.show o) (B.show o'))
    cert.ops;
  S.Solver.close solver;
  Printf.printf "%s/%s: %d of %d mutants refuted\n" cert.board cert.instance !killed !total

let () =
  match List.tl (Array.to_list Sys.argv) with
  | [ "-mutants"; file ] -> mutants file
  | dir :: filt ->
      let solver = S.Solver.create () in
      let files = List.sort compare (List.filter (fun f -> Filename.check_suffix f ".cert") (Array.to_list (Sys.readdir dir))) in
      let files = List.filter (fun f -> filt = [] || List.exists (fun p -> String.length f >= String.length p && String.sub f 0 (String.length p) = p) filt) files in
      let bad = ref 0 in
      List.iter (fun f -> let v = check_file solver (Filename.concat dir f) in report v; if not v.ok then incr bad) files;
      S.Solver.close solver;
      exit (if !bad > 0 then 1 else 0)
  | [] -> prerr_endline "cv CERT_DIR [INSTANCE ...] | cv -mutants CERT"; exit 2
