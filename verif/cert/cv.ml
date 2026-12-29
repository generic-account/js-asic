(* cv: the certifying validator, prototype (docs/studies/certify.md).

     cv CERT_DIR [INSTANCE ...]      check the certificates (jsc -cert)
     cv -mutants CERT                each op mutated in turn: refuted?

   A certificate names cut points (transaction entries, machine states)
   and, per cut, its timing modes (Barrel_cert's [tmode] lines): the shape
   of each port's queue, the IR's bit grid, and a time bound. The
   validator checks, from every mode of every cut, every ISA path to the
   next cut (loop free: a path that runs 200 ops without one is refused,
   as an uncertifiable program) against every IR path to the next state:

   - functional: the same bit slots per line (driven level, read input),
     the same host words popped and pushed, the same end, and every var
     live at the end cut equal in its home;
   - timing: every slot at the same cycle on both sides; every IR start
     inside the DSL's window for it (Istart, Iarm below); the port's
     contract on the ISA side (no overrun of a held result);
   - the end state in one of the target cut's modes (the induction step).

   Every mode of every cut checked means: for every input, every
   execution of the program, of any length, makes the IR's events at the
   IR's times. One SMT query per pair, no exploration budget.

   Semantics used (the trusted base):
   - ISA: Js_asic.Bisa_step.Make (Smt_comb) (the per-instruction
     reference the RTL is proved against, make formal-isa), with
     Bisa_sem's data semantics;
   - issue: Barrel_model.issue (the issue rule, shared with the
     compiler) on Barrel_time.facts; a blocked op goes at its first slot
     at or after the cycle it can (its slot grid);
   - port: Tport_contract (hw/src/tport_contract.ml, the definition
     tport_props proves of the RTL: start, txr again, E_read a after
     E_change, the next change b later, a and b as w-bit counts, es
     re-arm from the last read, result valid, over at the next deposit)
     with Barrel_model's pipe / sync figures (the barrel's side);
   - IR: the walker below, a transcription of dsl/interp/interp.ml's rules
     for the constructs the prototype covers (period lines, chars, pop,
     push, branch, machine, goto), with time symbolic: a run takes any
     time (proto.mli, Time: "a run takes the target's time"), so a timed
     step starts anywhere in its window and the ISA's cycle is the
     witness. This walker is the stand-in for Interp.Make (Sym) (the
     study's step 1): it is a second IR semantics until then. *)
module S = Jsverif.Smt
module SC = Jsverif.Smt_comb
module B = Js_asic.Bisa
module St = Js_asic.Bisa_step.Make (Jsverif.Smt_comb)
module R = Protodsl.Barrel_model
(* the port's contract (hw/src/tport_contract.ml), proved of the RTL by
   tport_props: event times, absolute (unsigned) *)
module K = Js_asic.Tport_contract.Make (Jsverif.Smt_comb) (struct let signed = false end)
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

(* ---------------- the IR's line timing (interp.ml line_lengths, Ir.read_point) ---------------- *)

module Ev = Protodsl.Ir_eval.Make (Jsverif.Smt_comb)

let param_name id k = sp "v%d.%d" id k

(* a var's value at a cut: its home words (16-bit symbols, the low bits
   used), MSB first *)
let cutval ns id width =
  let n = (width + 15) / 16 in
  S.concat_list (List.init n (fun i -> let k = n - 1 - i in let wk = min 16 (width - (16 * k)) in S.extract (S.var (ns ^ param_name id k) 16) (wk - 1) 0))

let rec cycles (ev : I.expr -> S.t) ?(floor = 0) (t : I.time) =
  match t with
  | I.Cycles k -> tc (max floor k)
  | I.Cycles_of (x, m) ->
      let v = z32 (ev x) in
      let m = match m with Some m -> cycles ev m | None -> tc 0 in
      tmax m (tmax (tc floor) v)

(* the bit time and read point of a period line *)
let period ev (l : I.line) =
  match l.timing with
  | Period { bit; sample; resync = None; _ } when l.coding = I.Nrz && not l.inverted ->
      let p = cycles ev ~floor:4 bit in
      let r = match sample with Some s -> cycles ev s | None -> half p in
      (p, r)
  | _ -> unsup "a line that is not plain NRZ period (the prototype covers period lines)"

let line_key = Jsverif.Irsem.Names.line_key

(* ---------------- IR side ---------------- *)

type grid = { gline : string; c : S.t (* a send: the change after the last bit, as issued *); scan : S.t (* a receive: the last read *); sendg : bool }

type iev =
  | Islot of { line : string; oe : S.t; tx : S.t; rx : string option; t : S.t }
  | Istart of { line : string; lo : S.t; s : string } (* a send's first bit: at s (any cycle >= lo) *)
  | Iarm of { line : string; x : [ `Exact of S.t | `Free of S.t ] } (* a receive's start: the first fall at or after x *)
  | Ipush of int * S.t
  | Ipop of int

type ist = {
  vars : S.t IM.t;
  evs : iev list;
  pc : S.t list;
  pos : int SM.t;
  tr : S.t; (* the earliest end of the run going on: the last timed step's end *)
  grid : grid option;
  live : int list;
  ins : string;
}

type ifin = Iat of int | Idone | Ifail of int

let next_pos st k = let n = Option.value ~default:0 (SM.find_opt k st.pos) in (n, { st with pos = SM.add k (n + 1) st.pos })

let ieval (st : ist) (x : I.expr) : S.t * ist =
  let st = ref st in
  let leaf (y : I.expr) =
    match y.e with
    | I.Reg (I.Param, _, id) -> cutval !st.ins id y.width
    | I.Reg (_, _, id) -> (
        match IM.find_opt id !st.vars with
        | Some v -> v
        | None ->
            st := { !st with live = id :: !st.live };
            cutval !st.ins id y.width)
    | _ -> unsup "IR leaf (pins, edges, channel levels)"
  in
  let v = try Ev.eval ~leaf x with Protodsl.Ir_eval.Unsupported m -> unsup "%s" m in
  (v, !st)

let rec iassign st (d : I.expr) (v : S.t) =
  match d.e with
  | I.Reg (I.Param, n, _) -> unsup "assignment to param %s" n
  | I.Reg (_, _, id) -> { st with vars = IM.add id v st.vars }
  | I.Concat l ->
      snd (List.fold_left (fun (hi, st) (p : I.expr) -> let lo = hi - p.width + 1 in (lo - 1, iassign st p (S.extract v hi lo))) (v.width - 1, st) l)
  | _ -> unsup "store into an expression"

let isplit st c f g =
  match S.to_bool c with
  | Some true -> f st
  | Some false -> g st
  | None -> f { st with pc = c :: st.pc } @ g { st with pc = S.bnot c :: st.pc }

let emit st e = { st with evs = e :: st.evs }

(* a chars transfer on a period line: interp.ml transfer / period_bit /
   char_start / char_end. Bits: start, data (the line's order), parity,
   stops. A send's first change is issued at s, any cycle from the
   window's start lo: the later of the run's earliest end and the grid's
   next change (a fresh grid: the release, after a transfer before; a
   continuing grid's chars start bit: at its place or as the run ends,
   period_bit); bit j at s + j P. A receive waits for the first fall at
   or after its scan (continuing: the last read + 1; fresh: where its
   timed step starts, any cycle from the run's earliest end) and reads
   bit j at fall + read point + j P. *)
let transfer ~send (l : I.line) (items : I.node list) (st : ist) : (ist * [ `Next | `El of I.node list ]) list =
  let pv, st = (fun () -> let r = ref st in let ev x = let v, s = ieval !r x in r := s; v in let p = period ev l in (p, !r)) () in
  let p, rp = pv in
  let lkey = line_key l in
  match items with
  | [ I.Chars { parity; stop; ok; over = [ I.Field { x; bits = None; into = None; order = None } ]; else_; data } ] when x.width = data ->
      let lsb = l.bit_order = I.Lsb_first in
      let nb = 1 + data + (if parity = None then 0 else 1) + stop in
      if send then (
        let v, st = ieval st x in
        let dbits = List.init data (fun j -> S.bit v (if lsb then j else data - 1 - j)) in
        let par = List.fold_left S.xor S.fls dbits in
        let pbits = match parity with None -> [] | Some `Even -> [ par ] | Some `Odd -> [ S.bnot par ] in
        let bits = (S.fls :: dbits) @ pbits @ List.init stop (fun _ -> S.tru) in
        let k, st = next_pos st ("start:" ^ lkey) in
        let sname = sp "%sirS[%s]#%d" st.ins lkey k in
        let s = tvar sname in
        let lo = match st.grid with Some g when g.gline = lkey && g.sendg -> tmax st.tr g.c | _ -> st.tr in
        let st = emit st (Istart { line = lkey; lo; s = sname }) in
        let st = List.fold_left (fun (st, j) b -> (emit st (Islot { line = lkey; oe = S.tru; tx = b; rx = None; t = S.add s (mulc j p) }), j + 1)) (st, 0) bits |> fst in
        let st = { st with grid = Some { gline = lkey; c = S.add s (mulc nb p); scan = tc 0; sendg = true }; tr = tadd (S.add s (S.add (mulc (nb - 1) p) rp)) 1 } in
        [ (st, `Next) ])
      else (
        let x0 = match st.grid with Some g when g.gline = lkey && not g.sendg -> `Exact (tadd g.scan 1) | _ -> `Free st.tr in
        let k, st = next_pos st ("fall:" ^ lkey) in
        let fall = tvar (sp "%sfall[%s]#%d" st.ins lkey k) in
        let st = emit st (Iarm { line = lkey; x = x0 }) in
        let reads = List.init nb (fun j -> (S.var (sp "%srx[%s]#%d.%d" st.ins lkey k j) 1, S.add fall (S.add rp (mulc j p)))) in
        let st = List.fold_left (fun st (v, t) -> emit st (Islot { line = lkey; oe = S.fls; tx = S.fls; rx = Some (S.show v); t })) st reads in
        let rv = Array.of_list (List.map fst reads) in
        let st = match ok with Some o -> iassign st o S.tru | None -> st in
        (* the field: data bits 1..data, in the line's order *)
        let dbits = List.init data (fun j -> rv.(1 + j)) in
        let value = S.concat_list (List.init data (fun i -> let pos = data - 1 - i in List.nth dbits (if lsb then pos else data - 1 - pos))) in
        let st = iassign st x value in
        let par = List.fold_left S.xor S.fls dbits in
        let good_par = match parity with None -> S.tru | Some `Even -> S.eq rv.(1 + data) par | Some `Odd -> S.eq rv.(1 + data) (S.bnot par) in
        let r_last = snd (List.nth reads (nb - 1)) in
        let st = { st with grid = Some { gline = lkey; c = tc 0; scan = r_last; sendg = false }; tr = tadd r_last 1 } in
        (* parity: with ~ok, no ~else_ (char_end); stops: the ~else_ *)
        let stop_ok = List.fold_left S.band S.tru (List.init stop (fun i -> rv.(1 + data + (if parity = None then 0 else 1) + i))) in
        if parity <> None && ok = None then unsup "parity without ~ok";
        isplit st stop_ok
          (fun st -> [ ((match ok with Some o -> iassign st o good_par | None -> st), `Next) ])
          (fun st ->
            match else_ with
            | Some el -> [ (st, `El el) ]
            | None -> [ ((match ok with Some o -> iassign st o S.fls | None -> st), `Next) ]))
  | _ -> unsup "a frame other than one chars character of one field"

let rec isteps (st : ist) (l : I.node list) : (ist * [ `Next | `Goto of int | `Fail of int ]) list =
  match l with
  | [] -> [ (st, `Next) ]
  | n :: rest -> List.concat_map (fun (st, o) -> match o with `Next -> isteps st rest | o -> [ (st, o) ]) (istep st n)

and istep st (n : I.node) =
  match n with
  | I.Goto s -> [ (st, `Goto s) ]
  | I.Fail k -> [ (st, `Fail k) ]
  | I.Branch (c, a, b) ->
      let v, st = ieval st c in
      isplit st v (fun st -> isteps st a) (fun st -> isteps st b)
  | I.Assign (d, x) ->
      let v, st = ieval st x in
      [ (iassign st d v, `Next) ]
  | I.Push (ch, x) ->
      let v, st = ieval st x in
      [ (emit st (Ipush (ch.chan_id, v)), `Next) ]
  | I.Pop (ch, d) ->
      if ch.chan_width > 16 then unsup "a host word over 16 bits";
      let k, st = next_pos st (sp "host%d" ch.chan_id) in
      let hw = S.var (sp "%shost[%d]#%d" st.ins ch.chan_id k) 16 in
      (* the word is there from cycle h on; the pop's run ends at h or
         later (the IR's non-blocking choice covers a blocking pop's
         window: docs/studies/certify.md) *)
      let h = tvar (sp "%shpush[%d]#%d" st.ins ch.chan_id k) in
      let st = emit { st with tr = tmax st.tr h } (Ipop ch.chan_id) in
      [ (iassign st d (S.extract hw (ch.chan_width - 1) 0), `Next) ]
  | I.Send (l, items) -> List.concat_map (fun (st, o) -> match o with `Next -> [ (st, `Next) ] | `El el -> isteps st el) (transfer ~send:true l items st)
  | I.Receive (l, None, items) -> List.concat_map (fun (st, o) -> match o with `Next -> [ (st, `Next) ] | `El el -> isteps st el) (transfer ~send:false l items st)
  | I.Machine _ -> unsup "a machine inside a state"
  | _ -> unsup "IR step (hold, wait, drive, timed, ...)"

(* the paths from a cut: the transaction's entry (to its machine's
   start), or machine state s *)
let ir_paths (tr : I.transaction) (from : [ `Entry | `State of int ]) (st0 : ist) : (ist * ifin) list =
  match tr.body with
  | [ I.Machine { start; states; on = [] } ] -> (
      match from with
      | `Entry -> [ (st0, Iat start) ]
      | `State s ->
          let body = match List.assoc_opt s states with Some b -> b | None -> unsup "state %d" s in
          List.map (fun (st, o) -> (st, match o with `Goto s -> Iat s | `Next -> Idone | `Fail k -> Ifail k)) (isteps st0 body))
  | _ -> unsup "a transaction that is not one machine without ~on"

(* ---------------- ISA side ---------------- *)

type shape =
  | Idle
  | Busy of { left : S.t; lr : S.t; fin : S.t } (* the last item queued: the cycle it left the buffer, its last read, its end (the next change due) *)
  | Arm of { x : S.t; n : int } (* a repeating RX word, its next start: the first edge at or after x *)

type xport = { cfg : S.t IM.t; shape : shape }

type xev =
  | Xslot of { line : string; oe : S.t; tx : S.t; rx : string option; t : S.t }
  | Xarm of string * S.t
  | Xpush of int * S.t
  | Xpop of int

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
  line_of_port : int -> I.line;
  pv : I.line -> S.t * S.t; (* the line's bit time and read point (IR terms) *)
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
        let st = { st with xevs = Xpop cid :: st.xevs } in
        block env st op t0 h (fun st t -> go ~mem:(fun _ -> hw) st t)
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
             (Tport_contract.ready); starts at the later of the queue's
             end and W + accept (Tport_contract.start) *)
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
            let st = { st with xpc = tle x fall :: range fall :: st.xpc; xevs = Xarm (line, x) :: st.xevs } in
            let st = List.fold_left (fun st (v, t) -> { st with xevs = Xslot { line; oe = S.fls; tx = S.fls; rx = Some (S.show v); t } :: st.xevs }) st reads in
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

let run_instance ?(quiet = false) solver (cert : Cert.t) (tcert : tcert) (inst : I.instance) =
  let t_start = Unix.gettimeofday () in
  let txs = inst.process.transactions in
  if List.length txs <> 1 then unsup "one transaction per process";
  let tr = List.hd txs in
  let entry = match cert.entries with [ (0, a) ] -> a | _ -> unsup "one entry" in
  let states = List.filter_map (fun ((t, m, s), a) -> if t = 0 && m = 0 then Some (s, a) else None) cert.states in
  let cuts = List.sort_uniq compare (entry :: List.map snd states) in
  let lines = ref [] in
  Jscompile.Target.process_nodes inst.process (function I.Send (l, _) | I.Receive (l, _, _) -> lines := (line_key l, l) :: !lines | _ -> ());
  let chans = ref [] in
  Jscompile.Target.process_nodes inst.process (function I.Pop (c, _) | I.Push (c, _) -> chans := (c.chan_id, c.chan_width) :: !chans | _ -> ());
  let chan_width c = match List.assoc_opt c !chans with Some w -> w | None -> 16 in
  let line_of_port p = match List.assoc_opt p cert.ports with Some k -> (match List.assoc_opt k !lines with Some l -> l | None -> unsup "port %d: no line" p) | None -> unsup "port %d not in the certificate" p in
  let g = R.slot_gap tcert.slots in
  if g < R.worst_separation then unsup "a thread with %d slots (gap %d < the issue rule's worst separation: the cut origin's facts matter)" tcert.slots g;
  (* the line's bit time and read point, from the IR's params (the cut's
     symbols: params never change) *)
  let pv ns (l : I.line) =
    let st0 = { vars = IM.empty; evs = []; pc = []; pos = SM.empty; tr = tc 0; grid = None; live = []; ins = ns } in
    period (fun x -> fst (ieval st0 x)) l
  in
  let env ns = { ops = cert.ops; cert; tc = tcert; g; cuts; line_of_port; pv = pv ns; chan_width } in
  let state_of_addr a = List.filter_map (fun (s, a') -> if a' = a then Some s else None) states in
  let addr_of_state s = List.assoc_opt s states in
  let msgs = ref [] and queries = ref 0 and pairs = ref 0 and nseg = ref 0 and nx = ref 0 and ni = ref 0 in
  let fail m = msgs := m :: !msgs in
  (* liveness at each state: vars read before written on an IR path from it *)
  let live = Hashtbl.create 4 in
  List.iter
    (fun (s, _) ->
      let st0 = { vars = IM.empty; evs = []; pc = []; pos = SM.empty; tr = tc 0; grid = None; live = []; ins = "L." } in
      let ps = try ir_paths tr (`State s) st0 with Unsup _ -> [] in
      Hashtbl.replace live s (List.sort_uniq compare (List.concat_map (fun ((st : ist), _) -> st.live) ps)))
    states;
  let homes = cert.homes in
  let is_param id = List.exists (fun (p : I.expr) -> match p.e with I.Reg (I.Param, _, id') -> id = id' | _ -> false) [] in
  ignore is_param;
  let params =
    let ids = ref [] in
    let rec ex (x : I.expr) = match x.e with I.Reg (I.Param, _, id) -> ids := id :: !ids | I.Op (_, l) | I.Concat l -> List.iter ex l | I.Mux (s, l) | I.Shift (s, l) -> List.iter ex (s :: l) | I.Select (a, _, _) -> ex a | _ -> () in
    let rec tm = function I.Cycles_of (x, m) -> ex x; Option.iter tm m | _ -> () in
    List.iter (fun (_, (l : I.line)) -> match l.timing with Period { bit; sample; _ } -> tm bit; Option.iter tm sample | _ -> ()) !lines;
    Jscompile.Target.process_nodes inst.process (fun n -> List.iter ex (Jscompile.Target.node_exprs n));
    List.sort_uniq compare !ids
  in
  let modes_at a = List.filter (fun m -> m.maddr = a) tcert.modes in
  let mport = match tcert.modes with m :: _ -> m.mport | [] -> unsup "no tmode lines in the certificate" in
  if List.exists (fun m -> m.mport <> mport) tcert.modes then unsup "one port per instance";
  let line = line_of_port mport in
  let lk = line_key line in
  (* the start of a segment from mode m *)
  let start (m : mode) ns =
    let ti = tvar (ns ^ "tI") and trv = tvar (ns ^ "tr") in
    let p, rp = pv ns line in
    let hv (id, k) = S.var (ns ^ param_name id k) 16 in
    let regs = Array.init 8 (fun i -> S.var (sp "%sj.r%d" ns i) 16) in
    let page = ref IM.empty in
    List.iter (fun (w, h) -> match h with Cert.Reg r -> regs.(r) <- hv w | Cert.Page off -> page := IM.add off (hv w) !page) homes;
    let fl = { St.z = S.var (ns ^ "j.Z") 1; c = S.var (ns ^ "j.C") 1; n = S.var (ns ^ "j.N") 1; p = S.var (ns ^ "j.P") 1 } in
    let th : St.st =
      { regs = Array.to_list regs; fl; tt = S.var (ns ^ "j.tt") 16; lr = S.var (ns ^ "j.lr") 12; on = List.init 4 (fun _ -> { St.armed = S.fls; src = S.zero 7; vec = S.zero 12 });
        running = S.tru; done_ = S.fls; failed = S.fls; err = S.zero 8; stash_v = S.fls; stash_d = S.zero 16 }
    in
    let cfg = match List.assoc_opt mport tcert.cfgs with
      | Some mw when m.kind <> Kentry -> IM.of_seq (List.to_seq [ (0, S.of_int ~width:16 mw); (1, S.extract rp 15 0); (2, S.extract (S.sub p rp) 15 0) ])
      | _ -> IM.empty
    in
    let assume = ref [ range ti; range trv ] in
    let shape, grid =
      match m.kind with
      | Kentry -> assume := S.eq trv ti :: !assume; (Idle, None)
      | Kidle -> assume := tle trv ti :: !assume; (Idle, None)
      | Kbusy ->
          let l = tvar (ns ^ "left") and r = tvar (ns ^ "lr") and f = tvar (ns ^ "fin") in
          assume := [ range l; range r; range f; tle (tadd l 1) f; tle (tadd r 1) f; tle trv f ] @ !assume;
          (Busy { left = l; lr = r; fin = f }, Some { gline = lk; c = f; scan = tc 0; sendg = true })
      | Karmf | Karmc ->
          let x = tvar (ns ^ "x") in
          assume := [ range x; tle trv x ] @ (match m.bound with Some k -> [ tle ti (tadd x k) ] | None -> []) @ !assume;
          let n = match List.find_map (fun o -> match o with B.Out { p; n = N n; f; _ } when p = mport && f.rep -> Some n | _ -> None) (Array.to_list cert.ops) with Some n -> n | None -> unsup "armed mode without an RX word" in
          (Arm { x; n }, if m.kind = Karmc then Some { gline = lk; c = tc 0; scan = tadd x (-1); sendg = false } else None)
    in
    (* the IR's period terms are below 2^16 (16-bit params) *)
    let xst =
      { th; pc = m.maddr; page = !page; ports = IM.singleton mport { cfg; shape }; org = ti; ibase = 0; ilast = [ (0, R.plain) ]; now = ti; xevs = []; xpc = []; xpos = SM.empty; faults = []; nops = 0; ns; units = []; defs = [] }
    in
    let ist = { vars = IM.empty; evs = []; pc = []; pos = SM.empty; tr = trv; grid; live = []; ins = ns } in
    (xst, ist, S.ands !assume)
  in
  (* the target mode's relation at a segment's end *)
  let end_rel sub (xs : xst) (is : ist) a =
    let ms = modes_at a in
    let pt = port xs mport in
    let p, rp = pv xs.ns line in
    let kind = match (pt.shape, is.grid) with Idle, None -> Some Kidle | Busy _, Some { sendg = true; _ } -> Some Kbusy | Arm _, None -> Some Karmf | Arm _, Some { sendg = false; _ } -> Some Karmc | _ -> None in
    match List.find_opt (fun m -> Some m.kind = kind) ms with
    | None ->
        Error (sp "the end at %d fits none of its modes (%s; ISA port %s, IR grid %s)" a (String.concat "," (List.map (fun m -> show_kind m.kind) ms))
          (match pt.shape with Idle -> "idle" | Busy _ -> "busy" | Arm _ -> "armed") (match is.grid with None -> "fresh" | Some g -> if g.sendg then "send" else "receive"))
    | Some m ->
        let cfg_ok =
          match List.assoc_opt mport tcert.cfgs with
          | Some mw ->
              let get r = match IM.find_opt r pt.cfg with Some v -> v | None -> S.var "unconfigured" 16 in
              [ ("the port's mode", S.eq (get 0) (S.of_int ~width:16 mw)); ("the port's a = the line's read point", S.eq (z32 (get 1)) rp); ("the port's b = the bit time - a", S.eq (z32 (get 2)) (S.sub p rp)) ]
          | None -> []
        in
        let shape_ok =
          match (pt.shape, is.grid, m.kind) with
          | Busy { left; lr; fin }, Some g, Kbusy -> [ ("left + 1 <= end", tle (tadd left 1) fin); ("last read + 1 <= end", tle (tadd lr 1) fin); ("the IR grid's next change = the port's queue end", S.eq (sub g.c) fin); ("the IR run's earliest end <= the queue end", tle (sub is.tr) fin) ]
          | Idle, None, Kidle -> [ ("the IR run's earliest end <= the thread's", tle (sub is.tr) xs.now) ]
          | Arm { x; _ }, g, (Karmf | Karmc) ->
              (match g with Some g -> [ ("the IR's scan = the port's re-arm", S.eq (tadd (sub g.scan) 1) x) ] | None -> [])
              @ [ ("the IR run's earliest end <= the re-arm", tle (sub is.tr) x) ]
              @ (match m.bound with Some k -> [ (sp "the thread at most %d after the re-arm (tmode bound)" k, tle xs.now (tadd x k)) ] | None -> [])
          | _ -> [ ("shape", S.fls) ]
        in
        let lv = match state_of_addr a with s :: _ -> Option.value ~default:[] (Hashtbl.find_opt live s) | [] -> [] in
        let var_ok =
          List.filter_map
            (fun ((id, k), h) ->
              if List.mem id lv || List.mem id params then
                let xv = match h with Cert.Reg r -> List.nth xs.th.regs r | Cert.Page off -> page_word xs off in
                let iv = match IM.find_opt id is.vars with Some v -> Some v | None -> None in
                match iv with
                | None when List.mem id params -> Some (sp "param v%d.%d in its home" id k, S.eq xv (S.var (xs.ns ^ param_name id k) 16))
                | None -> Some (sp "var v%d.%d in its home (unchanged)" id k, S.eq xv (S.var (xs.ns ^ param_name id k) 16))
                | Some v ->
                    let wk = min 16 (v.S.width - (16 * k)) in
                    Some (sp "var v%d.%d in its home" id k, S.eq (S.extract xv (wk - 1) 0) (S.extract v ((16 * k) + wk - 1) (16 * k)))
              else None)
            homes
        in
        Ok (cfg_ok @ shape_ok @ var_ok)
  in
  let segment (m : mode) =
    incr nseg;
    let ns = sp "s%d." !nseg in
    let xs0, is0, assume = start m ns in
    let e = env ns in
    let xps = try xrun e xs0 with Unsup u -> fail (sp "@%d %s: ISA: unsupported: %s" m.maddr (show_kind m.kind) u); [] in
    let from = if m.kind = Kentry then `Entry else match state_of_addr m.maddr with s :: _ -> `State s | [] -> unsup "cut %d: no state" m.maddr in
    let ips = try ir_paths tr from is0 with Unsup u -> fail (sp "@%d %s: IR: unsupported: %s" m.maddr (show_kind m.kind) u); [] in
    nx := !nx + List.length xps;
    ni := !ni + List.length ips;
    List.iter
      (fun ((xs : xst), xf) ->
        (match xf with
        | Xstuck why ->
            incr queries;
            (match S.Solver.check solver (S.ands (assume :: xs.xpc)) with S.Solver.Sat _ -> fail (sp "@%d %s: the ISA blocks for ever: %s" m.maddr (show_kind m.kind) why) | _ -> ())
        | _ -> ());
        List.iter
          (fun ((is : ist), ifn) ->
            incr pairs;
            let why = ref [] in
            let obl = ref [] in
            let add name c = obl := (name, c) :: !obl in
            let shape msg = why := msg :: !why in
            (* the IR's start variables := the ISA's cycles *)
            let xevs = List.rev xs.xevs and ievs = List.rev is.evs in
            let xsl l = List.filter_map (function Xslot r when r.line = l -> Some r.t | _ -> None) xevs in
            let lines_used = List.sort_uniq compare (List.filter_map (function Xslot r -> Some r.line | Xarm (l, _) -> Some l | _ -> None) xevs @ List.filter_map (function Islot r -> Some r.line | Iarm r -> Some r.line | Istart r -> Some r.line | _ -> None) ievs) in
            let subst = Hashtbl.create 8 in
            List.iter
              (fun l ->
                let xa = Array.of_list (xsl l) in
                let i = ref 0 in
                List.iter
                  (function
                    | Istart r when r.line = l -> if !i < Array.length xa then Hashtbl.replace subst r.s xa.(!i)
                    | Islot r when r.line = l -> incr i
                    | _ -> ())
                  ievs)
              lines_used;
            (* the port's units = the IR line's: a lemma, then used as a rewrite *)
            let pl, rpl = pv ns line in
            List.iter (fun (ua, ubt, _) -> add "the port's a = the line's read point" (S.eq ua rpl); add "the port's a + b = the line's bit time" (S.eq ubt pl)) (List.sort_uniq compare xs.units);
            let usub = Hashtbl.create 4 in
            List.iter (fun ((ua : S.t), (ubt : S.t), _) -> (match ua.node with S.Var n -> Hashtbl.replace usub n rpl | _ -> ()); match ubt.node with S.Var n -> Hashtbl.replace usub n pl | _ -> ()) xs.units;
            let usub t = S.subst (fun n -> Hashtbl.find_opt usub n) t in
            let sub t = S.subst (fun n -> Hashtbl.find_opt subst n) t in
            List.iter
              (fun l ->
                let xa = xsl l and ia = List.filter_map (function Islot r when r.line = l -> Some r.t | _ -> None) ievs in
                if List.length xa <> List.length ia then shape (sp "line %s: %d slots (ISA) vs %d (IR)" l (List.length xa) (List.length ia))
                else ();
                let xa = List.filter_map (function Xslot r when r.line = l -> Some (r.oe, r.tx, r.rx, r.t) | _ -> None) xevs
                and ia = List.filter_map (function Islot r when r.line = l -> Some (r.oe, r.tx, r.rx, r.t) | _ -> None) ievs in
                if List.length xa = List.length ia then
                  List.iteri
                    (fun j ((xo, xt, xr, xtm), (io, it, ir, itm)) ->
                      if xr <> ir then shape (sp "line %s slot %d: ISA reads %s, IR %s" l j (Option.value ~default:"nothing" xr) (Option.value ~default:"nothing" ir));
                      add (sp "line %s slot %d: driven alike" l j) (S.band (S.eq xo io) (S.implies xo (S.eq xt it)));
                      add (sp "line %s slot %d: at the same cycle" l j) (S.eq xtm (sub itm)))
                    (List.combine xa ia);
                (* windows *)
                List.iter (function Istart r when r.line = l -> (match Hashtbl.find_opt subst r.s with Some t -> add (sp "line %s: a send starts in its window (>= the queue's end and the word's arrival)" l) (tle (sub r.lo) t) | None -> ()) | _ -> ()) ievs;
                let xarms = List.filter_map (function Xarm (l', x) when l' = l -> Some x | _ -> None) xevs and iarms = List.filter_map (function Iarm r when r.line = l -> Some r.x | _ -> None) ievs in
                if List.length xarms <> List.length iarms then shape (sp "line %s: %d receive starts (ISA) vs %d (IR)" l (List.length xarms) (List.length iarms))
                else
                  List.iteri
                    (fun j (x, ix) ->
                      match ix with
                      | `Exact y -> add (sp "line %s receive %d: the port hunts from the IR's scan (the last read + 1)" l j) (S.eq x (sub y))
                      | `Free lo -> add (sp "line %s receive %d: the port hunts from inside the IR's window" l j) (tle (sub lo) x))
                    (List.combine xarms iarms))
              lines_used;
            (* host words *)
            let chans = List.sort_uniq compare (List.filter_map (function Xpush (c, _) | Xpop c -> Some c | _ -> None) xevs @ List.filter_map (function Ipush (c, _) | Ipop c -> Some c | _ -> None) ievs) in
            List.iter
              (fun c ->
                let xp = List.filter_map (function Xpush (c', v) when c' = c -> Some v | _ -> None) xevs and ip = List.filter_map (function Ipush (c', v) when c' = c -> Some v | _ -> None) ievs in
                let np l = List.length (List.filter (function Xpop c' -> c' = c | _ -> false) l) and nq l = List.length (List.filter (function Ipop c' -> c' = c | _ -> false) l) in
                if np xevs <> nq ievs then shape (sp "channel %d: %d pops (ISA) vs %d (IR)" c (np xevs) (nq ievs));
                if List.length xp <> List.length ip then shape (sp "channel %d: %d pushes (ISA) vs %d (IR)" c (List.length xp) (List.length ip))
                else List.iteri (fun j (x, y) -> let w = y.S.width in add (sp "channel %d push %d: the same word" c j) (S.eq (S.extract x (w - 1) 0) y)) (List.combine xp ip))
              chans;
            List.iter (fun (m, c) -> add m (S.bnot c)) xs.faults;
            (* ends *)
            (match (xf, ifn) with
            | Xat a, Iat s -> (
                match addr_of_state s with
                | Some a' when a' = a -> (match end_rel sub xs is a with Ok l -> List.iter (fun (n, c) -> add ("at the end: " ^ n) c) l | Error m -> shape m)
                | _ -> shape (sp "ends differ: ISA at %d, IR at state %d (%s)" a s (match addr_of_state s with Some a' -> string_of_int a' | None -> "no address")))
            | Xdone, Idone -> ()
            | Xfail e, Ifail e' when e = e' -> ()
            | Xstuck _, _ -> shape "the ISA blocks"
            | _ -> shape "ends differ");
            if trace then Printf.eprintf "pair: %d isa evs, %d ir evs\n%!" (List.length xs.xevs) (List.length is.evs);
            let lemma n = String.length n >= 10 && String.sub n 0 10 = "the port's" in
            let ob = List.map (fun (n, c) -> if lemma n then (n, c) else (n, usub c)) (List.rev !obl) in
            if trace then List.iter (fun (n, c) -> if S.to_bool c <> Some true then Printf.eprintf "   obl %s: %d nodes\n%!" n (List.length (S.children c))) ob;
            (* one query per obligation, on the cone of influence of the
               path condition (conjuncts sharing variables with it,
               transitively); a model found on a slice is re-checked on the
               whole path condition, so a slice never refutes alone *)
            let rec flat c acc = match c.S.node with S.And (x, y) when c.S.width = 1 -> flat x (flat y acc) | _ -> if S.to_bool c = Some true then acc else c :: acc in
            let conj = List.fold_right flat ([ assume ] @ xs.xpc @ is.pc @ xs.defs) [] in
            let conj = List.map (fun c -> (c, List.map fst (S.vars c))) conj in
            let slice c =
              let seen = Hashtbl.create 64 in
              List.iter (fun (v, _) -> Hashtbl.replace seen v ()) (S.vars c);
              let rec fix keep rest =
                let k, r = List.partition (fun (_, vs) -> List.exists (Hashtbl.mem seen) vs) rest in
                if k = [] then keep else (List.iter (fun (_, vs) -> List.iter (fun v -> Hashtbl.replace seen v ()) vs) k; fix (k @ keep) r)
              in
              S.ands (List.map fst (fix [] conj))
            in
            let pcs_abs = S.ands ([ assume ] @ xs.xpc @ is.pc) in
            let pcs = S.band pcs_abs (S.ands xs.defs) in
            let joint p = S.band p (S.bnot (S.ands (List.map snd ob))) in
            let qs =
              if !why <> [] then [ pcs ]
              else if Sys.getenv_opt "CV_SPLIT" <> None then List.filter_map (fun (_, c) -> if S.to_bool c = Some true then None else Some (S.band (slice c) (S.bnot c))) ob
              else if xs.defs = [] then [ joint pcs ]
              else [ joint pcs_abs ]
            in
            let rec first = function
              | [] -> S.Solver.Unsat
              | q :: r ->
                  if S.to_bool q = Some false then first r
                  else (
                    incr queries;
                    let t0 = Unix.gettimeofday () in
                    let ans = S.Solver.check solver q in
                    if trace then Printf.eprintf "query %d from %d %s: %.2fs\n%!" !queries m.maddr (show_kind m.kind) (Unix.gettimeofday () -. t0);
                    match ans with
                    | S.Solver.Unsat -> first r
                    | S.Solver.Sat _ when q != pcs -> (
                        (* confirm on the whole path condition *)
                        match S.Solver.check solver (S.band pcs (S.bnot (S.ands (List.map snd ob)))) with S.Solver.Unsat -> first r | a -> a)
                    | a -> a)
            in
            (
              let ans = first qs in
              match ans with
              | S.Solver.Unsat -> ()
              | S.Solver.Unknown x -> fail ("solver: " ^ x)
              | S.Solver.Sat model ->
                  let env = S.env_of model in
                  let bad = if !why <> [] then List.rev !why else List.filter_map (fun (n, c) -> match S.to_int (S.eval env c) with Some 0 -> Some n | _ -> None) ob in
                  let show_t t = match S.to_int (S.eval env t) with Some v -> string_of_int v | None -> S.show (S.eval env t) in
                  let xs_ = String.concat "; " (List.filter_map (function Xslot r -> Some (sp "%s@%s%s" (match r.rx with Some _ -> "rd" | None -> "tx=" ^ show_t r.tx) (show_t r.t) "") | Xarm (_, x) -> Some ("hunt@" ^ show_t x) | Xpush (c, v) -> Some (sp "push%d %s" c (show_t v)) | Xpop c -> Some (sp "pop%d" c)) xevs) in
                  let is_ = String.concat "; " (List.filter_map (function Islot r -> Some (sp "%s@%s" (match r.rx with Some _ -> "rd" | None -> "tx=" ^ show_t r.tx) (show_t (sub r.t))) | Iarm r -> Some (match r.x with `Exact y -> "hunt@" ^ show_t (sub y) | `Free lo -> "hunt>=" ^ show_t (sub lo)) | Istart r -> Some ("start>=" ^ show_t (sub r.lo)) | Ipush (c, v) -> Some (sp "push%d %s" c (show_t v)) | Ipop c -> Some (sp "pop%d" c)) ievs) in
                  let inputs = String.concat " " (List.filter_map (fun (k, v) -> if String.length k > 2 && (String.contains k '#' || String.contains k 'v' && String.contains k '.' ) then Some (sp "%s=%s" k (match S.to_int (S.const_bits v) with Some n -> string_of_int n | None -> v)) else None) model) in
                  fail
                    (sp "REFUTED from %d (%s), ISA path to %s, IR path to %s:\n   broken: %s\n   ISA: %s\n   IR:  %s\n   inputs: %s" m.maddr (show_kind m.kind)
                       (match xf with Xat a -> string_of_int a | Xdone -> "done" | Xfail e -> "fail " ^ string_of_int e | Xstuck _ -> "stuck")
                       (match ifn with Iat s -> "state " ^ string_of_int s | Idone -> "done" | Ifail e -> "fail " ^ string_of_int e)
                       (String.concat "; " (List.filteri (fun i _ -> i < 4) bad)) xs_ is_ (String.sub inputs 0 (min 600 (String.length inputs))))))
          ips)
      xps
  in
  List.iter (fun m -> try segment m with Unsup u -> fail (sp "@%d %s: unsupported: %s" m.maddr (show_kind m.kind) u)) tcert.modes;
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
  try run_instance solver cert tcert inst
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
