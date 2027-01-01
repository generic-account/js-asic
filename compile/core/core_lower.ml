(* The core (dsl/core/core.ml) into ISA A (hw/src/bisa.ml): one fixed op
   pattern per statement, no pattern recognition across statements. Based
   on the study's prototype (docs/studies/dsl-core-src/lower.ml). What is
   left is ordinary compiler work: expressions into ops with two temps
   (r0, r1; a deeper one spills a page word per depth: [pair]), the most
   used vars in r2..r7 (the rest, and every param and
   result, in the data page), labels, and dropping a JMP to the next op.

   The output is what the image builder (compile/barrel_image.ml) takes
   from the old lowering: a Barrel_lower.result whose code names chip
   ports (one per pin, Bisa.port_of_pin), local channel indexes, local
   condition entries (pseudo-ports 24 + k, sources 84 / 116 / 120 + k) and
   local soft flags, with its Barrel_layout (homes of the host-visible
   regs by the OLD process's IR reg ids, the channels by its IR channel
   ids, the condition entries, nets, clock-outs, boot idle levels, pin
   needs). Each op also carries [meta] for the schedule check
   (core_time.ml): what a port op does on its port's timeline.

   Patterns (statement -> ops):
   - Set r e: e into r's register (or r0, then ST); a Flag reg also
     PCFGI 24, SFLG (immediate masks: a constant, or a branch on e).
   - Store t i e: STX (a written table is page-relative: the image places it).
   - Crc r s e n: CRC (n > 8, lsb: two steps, low byte then high).
     A pair (r, Some h): CRC wide on an even register k = r, k + 1 = h
     (the allocation gives the pair such registers when it can); else
     the pair moves through r0 : r1 (the operand then in a register).
   - If / Goto: B / BxxI / JMP.
   - Config p c: PCFGI mode, a, b (PCFG from a register for a run-time
     rate), the extended registers (clock out, rnet, code table). With
     the line coder (package R5, tport section 7): a code other than nrz
     is x15 = Linecoder.port_word of its packed version (one bank per
     image: [bank], Linecoder.pack ~rows:8 of every core process's codes,
     the image's bank records; refused, naming the lines, past 8 rows);
     a = the cell's read point, b the rest of the cell; a coded line's
     Released idle has idle_lvl 1 (the pull-up: the coder's fresh level);
     a load-time Config (Core.Load) also gives the image's boot its idle
     bits, any other one ends with a DRV of its idle level (config, below).
   - Put p item t: [SETT t; AT p]; OUT (a Word, a Seg with a length) or
     DRV (a Seg of length 0); a Seg past 4095 cycles: a chain of OUTs of
     the level; a run-time length: its range (range) within 1..4095, a
     BEQI to the DRV when it may be 0.
   - Get p r n: IN (msb aligned if the coder is MSB first).
   - Abort (Port p): PABORT p (+ PSTAT r0, p: the flags, if the program
     reads them); Abort (Cond c): PCFGI 24, CLR, the fired bit.
   - Wait: [ADDT now+d | SETT r]; WAIT src0, src1, L (+ JMP); more than
     two sources: an EVT poll loop.
   - On: [OFF the rest]; ON k, src, L. On []: OFF all.
   - Push / Pop: PUSH / POP. Stamp: TIME. End: DONE / FAIL. *)
open Jscore
open Core
module B = Js_asic.Bisa
module Tp = Js_asic.Tport
module L = Jscompile.Barrel_lower
module Lay = Jscompile.Barrel_layout
module C = Jscompile.Barrel_code

(* the schedule check's view of a port's timing *)
type pinfo = {
  p : int;
  p_top : int; (* cycles a bit at top speed *)
  sample : int;
  ours_clock : bool;
  pause : bool;
  stretch : int option; (* a pause's bound (Window.paused); None: any *)
  free : bool; (* the thread's own clock times it: no obligations *)
  rt : int option * int option; (* phase a / b run-time (Rate, Clock_out): the PCFG's register less this constant (the lowering's); the schedule check takes the phase's low bound from the branches that tested it (core_time: the program requires its range), p_top = cpb * (a + b), sample = a *)
  cpb : int; (* cells a bit at the fewest *)
  es : int; (* the edges an RX word starts at (start_on): 1 rise, 2 fall *)
  ut : bool; (* an until end (the gated rule: an item queued behind its repeating read does not end it) *)
  rsy : bool; (* resync reads (Port_spec rsy): a read cell at least a + 1 after the one before, a after the start (cc's rule, W11), not on the grid *)
  p2 : (int * int * int) option;
    (* a Rate's second pair (tport 7): an alt Word's bit time and sample
       (with on_one the lower bounds of both pairs: its pair is the bus's
       BRS), and the least b of the two (the bit a switch ends) *)
}

type meta =
  | Mnone
  | Mcfg of int * pinfo (* the first PCFG of a Config: the port's new timing *)
  | Mword of { n : int; nhi : int (* n's range: a run-time n *); read : bool; rep : bool; last : bool; alt : bool (* at the second rate pair *) }
  | Mseg of int (* cycles; 0 = held until the next item (DRV) *)
  | Msegr of int * int (* a run-time length's range (range, below), 1..4095 *)
  | Mwait_ext (* a WAIT / POP whose event comes from outside (a pin, a cond entry, a channel) *)

type ins = I of B.op * meta | L of string | J of (int -> B.op) * string * meta (* a jump to a label *)

exception Unsupported of string

let unsup fmt = Printf.ksprintf (fun s -> raise (Unsupported s)) fmt

(* what the compiler needs from the placement and the old process *)
type place = {
  port : pin -> int; (* chip port (Bisa.port_of_pin) *)
  reg_id : string -> int option; (* the old process's IR reg id of a host-visible name *)
  chan_id : string -> int option; (* the old process's IR channel id *)
  min_period : string -> int option; (* hint: a Clock_in clock pin's shortest period (the peer's promise; the core does not say) *)
}

type env = {
  pl : place;
  home : (int, [ `R of int | `M of int ]) Hashtbl.t; (* reg id -> register or page word *)
  coders : (int, coder) Hashtbl.t; (* pin id -> its coder at this point (program order: msb, hunt) *)
  mutable out : ins list;
  mutable fresh : int;
  mutable polys : (int * int) list; (* the CRC table (width, poly), local index order *)
  checked : (int, unit) Hashtbl.t; (* pins whose flags the program reads or sets: Abort also clears them *)
  mutable cache : (int * int) option; (* (page word, register): the register holds that word (until a label or a write) *)
  centry : (int, int) Hashtbl.t; (* core cond k -> local entry (its last piece) *)
  chans : (int, int) Hashtbl.t; (* core chan id -> the code's channel index *)
  tables : (int, [ `Const of int | `Page of int ]) Hashtbl.t; (* table id -> table region offset, or page-relative offset *)
  flags : (int, int) Hashtbl.t; (* Flag reg id -> local soft flag *)
  nets : (int, int) Hashtbl.t; (* chip port -> net index (a plain copy entry of the pin) *)
  mutable lconds : Lay.cond list; (* reversed *)
  mutable netl : int list; (* reversed: net k -> local entry *)
  mutable follow : int option; (* the local entry the Seg Follows follow (Lay.follow: chip entry 3) *)
  mutable pneeds : (int * (int * int list)) list;
  mutable boot : (int * (int * (int * int) list)) list;
  mutable co : (int * int) list;
  max_on : int;
  coder_pkg : bool; (* the package's ports have the line coder (R5) *)
  packed : Linecoder.t -> Linecoder.t option; (* a code's packed version (its base in the image's bank) *)
  coded : (int, unit) Hashtbl.t; (* pins with a coded Config (a Config to nrz then writes x15 0) *)
  mutable puts : stmt list; (* the process's Puts (what a pin's coder must do) *)
  load : (int * coder) list; (* pin id -> its load-time coder (Core.Load) *)
  mutable at_load : bool; (* lowering an entry block's Load.prefix *)
  drv_free : (int, unit) Hashtbl.t; (* pins whose later Configs need no DRV (below) *)
  mutable driven : int list; (* pin ids the transaction being lowered puts driven items on *)
  mutable spill_base : int; (* the page words of expression spills (pair) start here *)
  mutable spill_d : int;
  mutable spill_max : int;
  heads : (string, pin) Hashtbl.t; (* blocks that begin with Abort (`Port p): a WAIT's jump there aborts first (below) *)
}

let emit e ?(m = Mnone) o =
  (match e.cache with Some (_, r) when List.mem r (B.effects o).w -> e.cache <- None | _ -> ());
  (match o with B.St { rd; off } | B.Ld { rd; off } -> e.cache <- Some (off, rd) | _ -> ());
  e.out <- I (o, m) :: e.out

let label e l = e.cache <- None; e.out <- L l :: e.out
let jump e ?(m = Mnone) f l = e.out <- J (f, l, m) :: e.out

let gensym e s =
  e.fresh <- e.fresh + 1;
  Printf.sprintf "%s.%d" s e.fresh

let port e (p : pin) = e.pl.port p
let home e (r : reg) = match Hashtbl.find_opt e.home r.r_id with Some h -> h | None -> unsup "reg %s has no home" r.r_name
let centry e (c : cond) = match Hashtbl.find_opt e.centry c.k with Some j -> j | None -> unsup "cond %d not declared" c.k
let chan e (c : chan) = match Hashtbl.find_opt e.chans c.c_id with Some i -> i | None -> unsup "channel %s not declared" c.c_name

let src e = function
  | Fired c -> B.src_fired (centry e c)
  | Level c -> B.src_level (centry e c)
  | Taken p -> B.src_port (port e p) 0
  | Result p -> B.src_port (port e p) 1
  | Flag p -> B.src_port (port e p) 2
  | Data ch -> B.src_chan (chan e ch) 0
  | Room ch -> B.src_chan (chan e ch) 1

(* ---- condition entries (local; the image numbers them chip-wide) ---- *)

let add_entry e (c : Lay.cond) =
  e.lconds <- c :: e.lconds;
  List.length e.lconds - 1

let lut_copy = 0xAAAA (* L = a *)

(* the net of a chip port: a plain copy entry of its pin (entries 0-3) *)
let net e q =
  match Hashtbl.find_opt e.nets q with
  | Some k -> k
  | None ->
      (* an entry that is already a plain copy of the pin serves (marked low) *)
      let plain (c : Lay.cond) = c.a = Cpin q && c.b = Czero && c.lut = lut_copy && (not c.held) && not c.count_to in
      let n = List.length e.lconds in
      let j =
        match List.find_index plain (List.rev e.lconds) with
        | Some j ->
            e.lconds <- List.mapi (fun i (c : Lay.cond) -> if n - 1 - i = j then { c with low = true } else c) e.lconds;
            j
        | None -> add_entry e { Lay.a = Cpin q; b = Czero; lut = lut_copy; held = false; thr = 0; ts = 0; low = true; owned = false; count_to = false }
      in
      let k = List.length e.netl in
      e.netl <- j :: e.netl;
      Hashtbl.replace e.nets q k;
      k

(* the net of a condition entry [j] (an until's): marked low, so the
   image places it among the four nets *)
let net_entry e j =
  match List.find_index (( = ) j) (List.rev e.netl) with
  | Some k -> k
  | None ->
      let n = List.length e.lconds in
      e.lconds <- List.mapi (fun i (c : Lay.cond) -> if n - 1 - i = j then { c with low = true } else c) e.lconds;
      let k = List.length e.netl in
      e.netl <- j :: e.netl;
      k

let cond_entry e (c : cond) = match Hashtbl.find_opt e.centry c.k with Some j -> j | None -> unsup "cond %d: not declared" c.k

(* the core's conds, in k order; [owned]: the code clears or waits on their fired bit *)
let declare_conds e (pr : process) ~owned =
  let by_k = Hashtbl.create 8 in
  List.iter (fun (c : cond) -> Hashtbl.replace by_k c.k c) pr.conds;
  let rec ent (c : cond) =
    match Hashtbl.find_opt e.centry c.k with
    | Some j -> j
    | None ->
        let s = function
          | Spin p -> Lay.Cpin (port e p)
          | Sentry j -> (match Hashtbl.find_opt by_k j with Some c' -> Lay.Cent (ent c') | None -> unsup "cond %d reads entry %d (not declared)" c.k j)
          | Sflag r -> (match Hashtbl.find_opt e.flags r.r_id with Some j -> Lay.Cflag j | None -> unsup "cond %d reads %s (not a Flag)" c.k r.r_name)
        in
        let a = s c.a and b = match c.b with Some b -> s b | None -> Lay.Czero in
        let own = owned c.k in
        let base = { Lay.a; b; lut = c.lut; held = false; thr = 0; ts = 0; low = false; owned = own; count_to = false } in
        (* the entry's fields: Cond_spec.of_mode, the one mapping (a Held
           time not a multiple of its tick rounds up there, the reference's
           rounding too); an entry with a counter is one of the low four *)
        let mode, thr, ts, _exact = Cond_spec.of_mode c.mode in
        let j =
          match Cond_spec.pair c.mode with
          | Some (b, ts, a, _) ->
              (* a cascade pair (Cond_spec.pair): L then H, adjacent counter
                 entries, H the cond's; never shared (the image keeps them
                 adjacent) *)
              ignore (add_entry e { base with held = true; thr = b; ts; low = true; owned = true });
              add_entry e { base with held = true; thr = a; ts = 3; low = true; owned = true }
          | None ->
          if mode = Js_asic.Cond.m_plain then add_entry e base
          else if mode = Js_asic.Cond.m_held then add_entry e { base with held = true; thr; ts; low = true }
          else if mode = Js_asic.Cond.m_count_to then add_entry e { base with count_to = true; thr; ts; low = true }
          else unsup "cond %d: Count mode (the image's cond records are plain, held or count-to)" c.k
        in
        Hashtbl.replace e.centry c.k j;
        j
  in
  List.iter (fun c -> ignore (ent c)) (List.sort (fun (a : cond) b -> compare a.k b.k) pr.conds)

(* ---- expressions ---- *)

let rec reads r = function
  | K _ | Pin _ | Ev _ -> false
  | R x -> x.r_id = r.r_id
  | Op (_, a, b) -> reads r a || reads r b
  | Ext (a, _, _) | Par a | Rev (a, _) | Idx (_, a) -> reads r a

let alu_of = function
  | Add -> B.ADD | Sub -> SUB | And -> AND | Or -> OR | Xor -> XOR | Andn -> ANDN | Shl -> SHL | Shr -> SHR
  | Eq | Ne | Ltu | Geu -> CMP

let cc_of = function Eq -> B.Z | Ne -> NZ | Ltu -> C | Geu -> NC | _ -> NZ
let neg_cc = function B.Z -> B.NZ | NZ -> Z | C -> NC | NC -> C | N -> P | P -> N | NP -> P | Always -> Always
let cc_code = function B.Always -> 0 | Z -> 1 | NZ -> 2 | C -> 3 | NC -> 4 | N -> 5 | P -> 6 | NP -> 7

let table_off e (t : table) = match Hashtbl.find_opt e.tables t.t_id with Some x -> x | None -> unsup "table %s not declared" t.t_name
let k16 n = n land 0xFFFF

(* the values an expression can take (lo, hi) within 0..0xFFFF, from its
   constants and its registers' widths (Core.reg r_width): what bounds a
   run-time length for the schedule check and the port's timer *)
let rec range (x : expr) =
  let full = (0, 0xFFFF) in
  let ok (lo, hi) = if lo >= 0 && hi <= 0xFFFF && lo <= hi then (lo, hi) else full in
  let pow2m1 v = let rec go m = if m >= v then m else go ((m lsl 1) lor 1) in go 0 in
  match x with
  | K n -> let n = k16 n in (n, n)
  | R r -> (0, (1 lsl r.r_width) - 1)
  | Ext (a, lsb, len) -> let lo, hi = range a in if hi lsr lsb < 1 lsl len then (lo lsr lsb, hi lsr lsb) else (0, (1 lsl len) - 1)
  | Op (And, a, b) -> let _, ha = range a and _, hb = range b in (0, min ha hb)
  | Op (Or, a, b) | Op (Xor, a, b) ->
      let la, ha = range a and lb, hb = range b in
      ((match x with Op (Or, _, _) -> max la lb | _ -> 0), pow2m1 (max ha hb))
  | Op (Add, a, b) -> let la, ha = range a and lb, hb = range b in ok (la + lb, ha + hb)
  | Op (Sub, a, b) -> let la, ha = range a and lb, hb = range b in ok (la - hb, ha - lb)
  | Op (Shr, a, K n) -> let lo, hi = range a in (lo lsr n, hi lsr n)
  | Op (Shl, a, K n) -> let lo, hi = range a in ok (lo lsl n, hi lsl n)
  | Op ((Eq | Ne | Ltu | Geu), _, _) | Par _ | Pin _ | Ev _ -> (0, 1)
  | Rev (_, n) -> (0, (1 lsl n) - 1)
  | Idx ({ t_init = Some a; _ }, _) when Array.length a > 0 -> (Array.fold_left (fun m v -> min m (k16 v)) 0xFFFF a, Array.fold_left (fun m v -> max m (k16 v)) 0 a)
  | _ -> full

(* a register holding x's value: a var in a register as is, else x worked out into [tmp] *)
let rec opnd e tmp (x : expr) =
  match x with
  | R r -> (
      match home e r with
      | `R k -> k
      | `M off when e.cache = Some (off, tmp) -> tmp
      | `M off -> emit e (B.Ld { rd = tmp; off }); tmp)
  | _ -> into e tmp x; tmp

and into e d (x : expr) =
  match x with
  | K n -> emit e (B.Ldi { rd = d; imm = k16 n })
  | R r -> (
      match home e r with
      | `R k -> if k <> d then emit e (B.Alu { f = MOV; rd = d; ra = k; b = R k; aux = 0 })
      | `M off when e.cache = Some (off, d) -> ()
      | `M off -> emit e (B.Ld { rd = d; off }))
  | Pin p -> emit e (B.Rdp { rd = d; p = port e p })
  | Ev ev -> emit e (B.Evt { rd = d; src = src e ev })
  | Par a -> let ra = opnd e d a in emit e (B.Alu { f = PAR; rd = d; ra; b = R ra; aux = 0 })
  | Rev (a, n) -> let ra = opnd e d a in emit e (B.Alu { f = BREV; rd = d; ra; b = I (n - 1); aux = n - 1 })
  | Ext (a, lsb, len) ->
      let ra = opnd e d a in
      if lsb + len >= 16 then emit e (B.Alu { f = SHR; rd = d; ra; b = I lsb; aux = 0 })
      else
        let aux = lsb lor ((len - 1) lsl 4) in
        emit e (B.Alu { f = EXT; rd = d; ra; b = I aux; aux })
  | Idx (t, i) -> (
      let ri = opnd e d i in
      match table_off e t with
      | `Const o -> emit e (B.Ldx { rd = d; ra = ri; off = Lay.table_base + o })
      | `Page o -> emit e (B.Ldx { rd = d; ra = ri; off = Lay.page_rel + o }))
  | Op (((Eq | Ne | Ltu | Geu) as f), a, b) ->
      cmp e d a b;
      emit e (B.Alu { f = SET; rd = d; ra = 0; b = I (cc_code (cc_of f)); aux = cc_code (cc_of f) })
  | Op (f, a, K n) ->
      let ra = opnd e d a in
      emit e (B.Alu { f = alu_of f; rd = d; ra; b = I (k16 n); aux = 0 })
  | Op (f, a, b) ->
      let ra, rb = pair e d a b in
      emit e (B.Alu { f = alu_of f; rd = d; ra; b = R rb; aux = 0 })

(* the registers holding a and b, worked out into d and the other temp
   (Sethi-Ullman: the side needing more temps first). Both sides needing
   two or more: the first is spilled to a page word of its own (one per
   nesting depth, after the tables: [spill]) while the second takes both
   temps, then loaded back into the other temp *)
and pair e d a b =
  let other = if d = 0 then 1 else 0 in
  let na = need e a and nb = need e b in
  let first, second, swap = if na >= nb then (a, b, false) else (b, a, true) in
  let r1, r2 =
    if min na nb <= 1 then
      let r1 = opnd e d first in
      (r1, opnd e (if r1 = d then other else d) second)
    else (
      let r1 = opnd e d first in
      let w = e.spill_base + e.spill_d in
      e.spill_d <- e.spill_d + 1;
      e.spill_max <- max e.spill_max e.spill_d;
      emit e (B.St { rd = r1; off = w });
      let r2 = opnd e d second in
      let back = if r2 = other then d else other in
      emit e (B.Ld { rd = back; off = w });
      e.spill_d <- e.spill_d - 1;
      (back, r2))
  in
  if swap then (r2, r1) else (r1, r2)

(* temps an expression needs (Sethi-Ullman; a var in a register: 0, one
   in the page: 1, its load) *)
and need e = function
  | K _ | Pin _ | Ev _ -> 1
  | R r -> ( match home e r with `R _ -> 0 | `M _ -> 1)
  | Ext (a, _, _) | Par a | Rev (a, _) | Idx (_, a) -> max 1 (need e a)
  | Op (_, a, K _) -> max 1 (need e a)
  | Op (_, a, b) -> let x = need e a and y = need e b in if x = y then max 1 (x + 1) else max 1 (max x y)

and cmp e d a b =
  match b with
  | K n -> let ra = opnd e d a in emit e (B.Alu { f = CMP; rd = 0; ra; b = I (k16 n); aux = 0 })
  | _ ->
      let ra, rb = pair e d a b in
      emit e (B.Alu { f = CMP; rd = 0; ra; b = R rb; aux = 0 })

(* x reads a var whose home is register k *)
let rec reads_reg e k = function
  | K _ | Pin _ | Ev _ -> false
  | R x -> home e x = `R k
  | Op (_, a, b) -> reads_reg e k a || reads_reg e k b
  | Ext (a, _, _) | Par a | Rev (a, _) | Idx (_, a) -> reads_reg e k a

(* [into e k x] reads register k only before it first writes it (so x may
   read a var that shares k: registers are shared by vars that do not
   interfere, and r's own old value) *)
let rec safe e k x =
  (not (reads_reg e k x))
  ||
  match x with
  | R _ -> true
  | Op ((Eq | Ne | Ltu | Geu), a, b) -> safe e k a && not (reads_reg e k b)
  | Op (_, a, K _) | Ext (a, _, _) | Par a | Rev (a, _) | Idx (_, a) -> safe e k a
  | Op (_, a, b) -> if need e a >= need e b then safe e k a && not (reads_reg e k b) else safe e k b && not (reads_reg e k a)
  | K _ | Pin _ | Ev _ -> true

(* a branch to [l] when c is false / true *)
let branch e ~when_true (c : expr) l =
  match c with
  | Op (((Eq | Ne) as f), a, K n) when n >= 0 && n < 256 ->
      let ra = opnd e 0 a in
      let kind = match (f, when_true) with Eq, true | Ne, false -> B.Beq | _ -> Bne in
      jump e (fun t -> B.Bi { kind; ra; imm = n; target = t }) l
  | Op (Ltu, a, K n) when n >= 0 && n < 256 && when_true ->
      let ra = opnd e 0 a in
      jump e (fun t -> B.Bi { kind = Bltu; ra; imm = n; target = t }) l
  | Op (((Eq | Ne | Ltu | Geu) as f), a, b) ->
      cmp e 0 a b;
      let cc = cc_of f in
      jump e (fun t -> B.B { cc = (if when_true then cc else neg_cc cc); target = t }) l
  | _ ->
      let r = opnd e 0 c in
      jump e (fun t -> B.Bi { kind = (if when_true then Bne else Beq); ra = r; imm = 0; target = t }) l

(* ---- ports ---- *)

let bit b c = if c then 1 lsl b else 0

let edge_bits = function Some Rise -> bit Tp.m_erise true | Some Fall -> bit Tp.m_efall true | Some Both -> bit Tp.m_erise true lor bit Tp.m_efall true | None -> 0

let tinfo_of e k (pn : pin) (c : coder) =
  (* a run-time phase: unknown here (0); the schedule check learns its
     low bound at its PCFG ([rt]) or refuses the port's timing. Was: 8
     cycles (the [cv] default), or a trusted registry hint (W7a: modbus,
     lin): now the program checks its param's range (Lib.require, the
     owner's decision A, W5d) *)
  let cv = function K n -> n | _ -> 0 in
  let rt adj = function K _ -> None | _ -> Some adj in
  (* a coded line's bit: at least the code's fewest cells a bit (a cell is a + b) *)
  let cpb = if c.code = Linecoder.nrz then 1 else match Linecoder.cells_per_bit c.code with lo, _ -> max 1 lo | exception _ -> 1 in
  let es = match c.start_on with Some Rise -> 1 | Some Fall -> 2 | Some Both -> 3 | None -> 0 in
  let base = { p = k; p_top = 0; sample = 0; ours_clock = false; pause = false; stretch = None; free = false; rt = (None, None); cpb = 1; es; ut = c.until <> None; rsy = c.resync <> None; p2 = None } in
  match c.timing with
  | Rate { a; b; alt = None } -> { base with p_top = cpb * (cv a + cv b); sample = cv a; rt = (rt 0 a, rt 0 b); cpb }
  | Rate { a = K a; b = K b; alt = Some { a2 = K a2; b2 = K b2; on_one } } ->
      (* two pairs: a Word without alt at (a, b), with alt at (a2, b2)
         (on_one: either, the bus's BRS decides: the lower bounds, the
         check's rule that the shortest bit is the worst for the thread);
         the switch (the b after the last read before an item of the other
         pair, and its queue obligation) is core_time's [put1] *)
      let p2 = if on_one then (cpb * min (a + b) (a2 + b2), min a a2) else (cpb * (a2 + b2), a2) in
      { base with p_top = cpb * (a + b); sample = a; cpb; p2 = Some (fst p2, snd p2, min b b2) }
  | Rate { alt = Some _; _ } -> unsup "a second rate pair on %s with run-time phases (constants only)" pn.p_name
  | Clock_in { clock; _ } ->
      (* the other side's clock: its shortest period a registry hint (a
         promise of the peer's, no program can check it) *)
      let mp = match e.pl.min_period clock.p_name with Some m -> m | None -> 10 in
      ignore pn;
      (* a clock pin this transaction drives itself (its own port's items:
         an I2C controller's SCL): its edges come only from the thread's own
         later Puts, so an item cannot be late for them nor a result
         overrun: the schedule check keeps no timeline for this port *)
      let ours = List.mem clock.p_id e.driven in
      { base with p_top = mp; sample = mp / 2; ours_clock = ours; pause = ours; free = ours }
  | Clock_out { a; b; stretch; od_clock; _ } -> { base with p_top = cv a + cv b; sample = cv a; ours_clock = true; pause = true; stretch; rt = (rt 0 a, rt (if od_clock then 3 else 0) b) }
  (* a stamp port has no items: its results are the pin's edges (outside
     time), so the schedule check keeps no timeline for it *)
  | Edges _ -> { base with p_top = 1; free = true }

let need_pin e k m x =
  let m0, x0 = Option.value ~default:(0, []) (List.assoc_opt k e.pneeds) in
  e.pneeds <- (k, (m0 lor m, List.sort_uniq compare (x0 @ x))) :: List.remove_assoc k e.pneeds

let is_nrz (c : Linecoder.t) = c = Linecoder.nrz

(* the code's registers of the line code. With the coder (package R5,
   tport section 7): x15 = Linecoder.port_word of the code packed in the
   image's bank (nrz: x15 0, written only on a pin that is coded
   elsewhere). Without: nrz only. *)
let code_regs e (pn : pin) (c : coder) =
  if e.coder_pkg then
    if is_nrz c.code then (0, if Hashtbl.mem e.coded pn.p_id then [ (Tp.x_coder, 0) ] else [])
    else
      match e.packed c.code with
      | Some pc -> (0, [ (Tp.x_coder, Linecoder.port_word pc) ])
      | None -> unsup "code %s on %s: not in the image's bank" c.code.Linecoder.name pn.p_name
  else if is_nrz c.code then (0, [])
  else unsup "code %s: needs the coder bank (package R5)" c.code.Linecoder.name

(* The load-time rule (core.ml, Core.Load): a load-time Config's idle bits
   (idle level, drive, od; a clock out's register) are the image's boot
   (Bhost: thread 0 runs them before the threads start, docs/flow.md
   section 2), so the pin sits at idle from load; its PCFGs still run (the
   first start's pre-run, or at run time: they hold the rates, from
   params). Any other Config puts the pin at its idle level in the next
   cycle: tport's mode write does not move the pin (it moves at the next
   item's end), so after its PCFGs the compiler adds a DRV of the idle
   level (0 low, 1 high, 2 released). Config waits for the port idle
   (PCFG blocks while busy), so the DRV cuts no queued item and drops no
   result (a PABORT would drop both); it is a 1-cycle held segment with
   last, the next item starts from idle behind it. Its level is on the pad
   at now + 3 (Window.start), the reference's at now + 1. The DRV is left
   out for a pin whose every Config has its load-time Config's (idle, od)
   and that has no Seg (a Seg's level holds after it): such a pin is
   always at that idle level between items already. *)
(* a follow's entry (a Seg Follow's, a coder's idle follow): chip net 3
   is entry k's LUT output (bchip.ml), so the cond must be Plain
   (Core.net_ok) and its entry chip entry 3 (Lay.follow: the image numbers
   it so; net_entry marks it low). One entry per process: tport has one
   follow net *)
let follow_entry e (pn : pin) (c : cond) =
  if not (Core.net_ok c) then unsup "Follow on %s: cond %d is not Plain (Core.net_ok: the chip's net is the entry's LUT output)" pn.p_name c.k;
  let j = cond_entry e c in
  ignore (net_entry e j);
  match e.follow with Some j' when j' <> j -> unsup "Follow of two conds (cond %d and another): the chip has one follow net (3)" c.k | _ -> e.follow <- Some j

let config e (pn : pin) (c : coder) =
  let k = port e pn in
  (* an idle that follows (core.ml; tport ifol, mode bit 3): driven, net 3 *)
  (match c.follow with
  | Some f ->
      if c.idle = Released then unsup "an idle that follows on %s with idle Released (Low or High: it drives)" pn.p_name;
      if c.lanes <> [] then unsup "an idle that follows with lanes on %s" pn.p_name;
      follow_entry e pn f
  | None -> ());
  let is_load = e.at_load && List.assoc_opt pn.p_id e.load = Some c in
  Hashtbl.replace e.coders pn.p_id c;
  (* lanes: tport's lead port (port 0, uio 0) with its lanes uio 1..3
     (bchip: the lead's lane outputs drive them; their own ports idle) *)
  if c.lanes <> [] && (k <> 0 || List.map (port e) c.lanes <> [ 1; 2; 3 ]) then
    unsup "lanes on %s: the lead port's group (uio 0, lanes uio 1..3; here ports %d, %s)" pn.p_name k (String.concat " " (List.map (fun q -> string_of_int (port e q)) c.lanes));
  if c.lanes <> [] && c.until <> None then unsup "lanes with until on %s: tport's lanes are not with until" pn.p_name;
  let cm, cx = code_regs e pn c in
  (* until (tport x9): the port's until net is the cond's entry *)
  (match c.until with Some u when not (Core.net_ok u) -> unsup "until on %s: cond %d is not Plain (Core.net_ok: the chip's net is the entry's LUT output)" pn.p_name u.k | _ -> ());
  let cx = match c.until with Some u -> (Tp.x_until, 1 lor ((net_entry e (cond_entry e u) land 3) lsl 1)) :: cx | None -> cx in
  (* a coded line's Released idle is High (the pull-up, core.ml): idle_lvl
     1 undriven, the coder's fresh level (Core_interp's rule too) *)
  let rel_high = e.coder_pkg && not (is_nrz c.code) in
  let idle = match c.idle with Low -> bit Tp.m_idle_drv true | High -> bit Tp.m_idle_drv true lor bit Tp.m_idle_lvl true | Released -> if rel_high then bit Tp.m_idle_lvl true else 0 in
  let edges = match (c.start_on, c.resync) with Some a, Some b when a <> b -> unsup "start_on and resync on different edges" | Some a, _ | None, Some a -> edge_bits (Some a) | None, None -> 0 in
  let tm =
    match c.timing with
    | Clock_in { clock; sample; _ } -> bit Tp.m_ck true lor ((net e (port e clock) land 3) lsl Tp.m_csel) lor edge_bits (Some sample)
    | Edges ed -> bit Tp.m_stamp true lor edge_bits (Some ed)
    | Rate _ | Clock_out _ -> 0
  in
  let mode =
    idle lor bit Tp.m_od c.od lor cm lor tm lor bit Tp.m_ifol (c.follow <> None) lor bit Tp.m_altr (match c.timing with Rate { alt = Some { on_one; _ }; _ } -> on_one | _ -> false) lor bit Tp.m_es (c.start_on <> None) lor bit Tp.m_rsy (c.resync <> None) lor bit Tp.m_hs c.hunt lor bit Tp.m_lanes (c.lanes <> [])
    lor (if c.start_on <> None || c.resync <> None then edges else 0)
    (* edges (start_on, resync) with read_from: from the read pin too (nsel,
       csel its net); the port's own pin may be an output the chip does
       not sense (a uo pad) *)
    lor (match c.read_from with
        | Some q when (c.start_on <> None || c.resync <> None) && (match c.timing with Clock_in _ -> false | _ -> true) ->
            bit Tp.m_nsel true lor ((net e (port e q) land 3) lsl Tp.m_csel)
        | _ -> 0)
  in
  (* a Rate phase past the 12-bit timer: the port's tick (x8: 16 or 256
     cycles a count; core.ml: exact multiples only, others refused) *)
  let tick =
    match c.timing with
    | Rate { alt = Some { a2 = K x2; b2 = K y2; _ }; a = K x; b = K y; _ } ->
        if max (max x y) (max x2 y2) > 4095 then unsup "a Rate with a second pair past 4095 cycles (no tick: the pairs share it)";
        None
    | Rate { alt = Some _; _ } -> unsup "a second rate pair with run-time phases"
    | Rate { a = K x; b = K y; _ } when max x y > 4095 ->
        let fits u = x mod u = 0 && y mod u = 0 && x / u <= 4095 && y / u <= 4095 in
        if fits 16 then Some (1, 16) else if fits 256 then Some (2, 256)
        else unsup "a Rate of %d / %d cycles (a phase past 4095 is a multiple of 16 up to 65520, or of 256)" x y
    | Rate { a; b; _ } when (match (a, b) with K _, K _ -> false | _ -> true) -> None (* from registers: up to 4095 *)
    | _ -> None
  in
  let ext =
    (match tick with Some (k, _) -> [ (Tp.x_tick, k) ] | None -> [])
    @ (match c.timing with Clock_out { cpol; cpha; od_clock; _ } -> [ (Tp.x_ck, 1 lor bit 1 cpol lor bit 2 cpha lor bit 3 od_clock) ] | _ -> [])
    @ (match c.read_from with Some q -> [ (Tp.x_rnet, 1 lor ((net e (port e q) land 3) lsl 1)) ] | None -> [])
    @ (match c.timing with Rate { alt = Some { a2 = K x2; b2 = K y2; _ }; _ } -> [ (Tp.x_a2, x2); (Tp.x_b2, y2) ] | _ -> [])
    @ cx
  in
  (match c.timing with
  | Clock_out { clock; _ } -> if not (List.mem (port e clock, k) e.co) then e.co <- e.co @ [ (port e clock, k) ]
  | _ -> ());
  need_pin e k mode (List.map fst ext);
  if is_load && not (List.mem_assoc k e.boot) then begin
    (* the idle before cycle 0: the port's first mode's idle bits; a clock out's
       register, unless an open-drain clock resting low (released at reset) *)
    let od_low (x, v) = x = Tp.x_ck && v land 8 <> 0 && v land 2 = 0 in
    e.boot <- e.boot @ [ (k, (mode land (bit Tp.m_idle_lvl true lor bit Tp.m_idle_drv true lor bit Tp.m_od true lor bit Tp.m_ifol true), List.filter (fun ((x, _) as xv) -> x = Tp.x_ck && not (od_low xv)) ext)) ]
  end;
  let m = Mcfg (k, tinfo_of e k pn c) in
  let pcfgi ?(m = Mnone) reg sub v =
    if reg = 3 && sub >= 4 then (emit e (B.Ldi { rd = 0; imm = v }); emit e ~m (B.Pcfg { p = k; reg; sub; b = R 0 }))
    else emit e ~m (B.Pcfg { p = k; reg; sub; b = I v })
  in
  pcfgi ~m 0 0 mode;
  let ab reg = function K n -> pcfgi reg 0 n | x -> let r = opnd e 0 x in emit e (B.Pcfg { p = k; reg; sub = 0; b = R r }) in
  (match c.timing with
  | Rate { a = K x; b = K y; _ } when tick <> None -> let u = snd (Option.get tick) in pcfgi 1 0 (x / u); pcfgi 2 0 (y / u)
  | Rate { a; b; _ } -> ab 1 a; ab 2 b
  | Clock_in { hold; _ } -> pcfgi 1 0 hold; pcfgi 2 0 1
  | Clock_out { a; b; od_clock; _ } ->
      (* an open-drain clock's high phase counts from the release, the
         semantics' from the clock read high: 3 cycles later (the pad and
         the synchroniser) *)
      ab 1 a; ab 2 (if od_clock then (match b with K n -> K (n + 3) | b -> Op (Add, b, K 3)) else b)
  | Edges _ -> ());
  List.iter (fun (x, v) -> pcfgi 3 x v) ext;
  if not (is_load || Hashtbl.mem e.drv_free pn.p_id) then
    emit e ~m:(Mseg 0) (B.Drv { p = k; level = (match c.idle with Low -> 0 | High -> 1 | Released -> 2) })

let coder_of e (pn : pin) = Hashtbl.find_opt e.coders pn.p_id
let lanes_of e pn = match coder_of e pn with Some c -> c.lanes <> [] | None -> false
let msb_of e pn = match coder_of e pn with Some c -> c.msb | None -> false

let put e (pn : pin) (it : item) (at : reg option) =
  let k = port e pn in
  (match at with
  | Some t ->
      let r = opnd e 1 (R t) in
      emit e (B.Sett { ra = r });
      emit e (B.At { p = k })
  | None -> ());
  match it with
  | Word { v; n; drive; read; check; rep; last; raw; alt } ->
      if raw && not e.coder_pkg then unsup "Word raw: needs the coder (package R5)";
      (match coder_of e pn with
      | Some { timing = Rate { alt = Some _; _ }; _ } -> ()
      | _ -> if alt then unsup "an alt Word on %s: its coder has no second rate pair" pn.p_name);
      (* a shadow word (core.ml; tport 7 feature shadow): the port must have it *)
      if check = `Mon && not drive then (
        if rep || (match coder_of e pn with Some c -> c.hunt | None -> false) then unsup "a shadow word on %s with rep or a hunt" pn.p_name;
        need_pin e k 0 [ Jscompile.Barrel_image.need_shadow ]);
      let hunting = match coder_of e pn with Some c -> c.hunt | None -> false in
      (* a hunt on a coded line (the coder): tport compares cells, the
         pattern's bits flipped as the code reads them (Linecoder.hunt_flip) *)
      let v =
        match (coder_of e pn, v, n) with
        | Some c, K p, K w when e.coder_pkg && c.hunt && read && (not drive) && not (is_nrz c.code) -> (
            match Linecoder.hunt_flip c.code with
            | Some true -> K (p lxor ((1 lsl w) - 1))
            | Some false -> v
            | None -> unsup "a hunt on code %s (not one cell a bit)" c.code.Linecoder.name)
        | _ -> v
      in
      (* a hunting read word's pattern is in the word's bit order (core.ml:
         first on the wire per msb); tport hs compares it newest read at
         bit 0, i.e. wd = the wire order reversed (Bisa_sem.out_word
         ~msb:(not msb)). OUT puts out_word ~msb of its register on the
         bus: LSB first the register is the pattern reversed; MSB first
         too (OUT reverses it back to the pattern, the newest at bit 0) *)
      let v =
        if hunting && read && not drive then
          match (v, n) with
          | K p, K w -> K (List.fold_left (fun acc j -> if (p lsr j) land 1 = 1 then acc lor (1 lsl (w - 1 - j)) else acc) 0 (List.init w Fun.id))
          | _ -> unsup "a hunting word with a run-time pattern or length"
        else v
      in
      let r = match v with K 0 when (not drive) && not hunting -> 0 | _ -> opnd e 0 v in
      let f = { B.no_flags with tx = drive; keep = read; last; rep; mon = check = `Mon; arb = check = `Arb; raw; alt } in
      (* a lanes word counts cells (4 bits); OUT sends its register's low
         n cells' bits, the lanes the top nibbles: TX lanes words have no
         ISA form (an RX word sends nothing) *)
      let n =
        if not (lanes_of e pn) then n
        else if drive then unsup "a lanes TX word on %s: OUT puts the register's low n bits, the lanes send the top nibbles" pn.p_name
        else match n with K b when b mod 4 = 0 -> K (b / 4) | _ -> unsup "a lanes word on %s of %s bits (a multiple of 4, constant)" pn.p_name (match n with K b -> string_of_int b | _ -> "run-time")
      in
      (* a run-time n: the schedule check takes its range (1..16) *)
      (* a run-time n worked out into temp 1; one needing both temps
         would overwrite the word in temp 0 (found by cc on i2s audio_tx's
         low word): the word spilled while n is worked out *)
      let rn x =
        if r = 0 && need e x > 1 then (
          let w = e.spill_base + e.spill_d in
          e.spill_d <- e.spill_d + 1;
          e.spill_max <- max e.spill_max e.spill_d;
          emit e (B.St { rd = 0; off = w });
          let k = opnd e 1 x in
          let k = if k = 0 then (emit e (B.Alu { f = MOV; rd = 1; ra = 0; b = R 0; aux = 0 }); 1) else k in
          emit e (B.Ld { rd = 0; off = w });
          e.spill_d <- e.spill_d - 1;
          k)
        else opnd e 1 x
      in
      let cnt, nb, nhi = match n with K n -> (B.N n, n, n) | x -> let lo, hi = range x in (B.Nr (rn x), max 1 lo, max 1 (min 16 hi)) in
      emit e ~m:(Mword { n = nb; nhi; read; rep; last; alt }) (B.Out { p = k; r; n = cnt; f; msb = msb_of e pn })
  | Seg { level; len } -> (
      (* F15, Follow: the segment's level is chip net 3's, a cycle later
         (tport f_follow: mon on a segment, driven); chip net k is entry
         k's LUT output (bchip.ml), so the cond must be Plain
         (Core.net_ok) and its entry chip entry 3 (Lay.follow: the image
         numbers it so; net_entry marks it low). One entry per process:
         tport has one follow net *)
      let follow = match level with `Follow c -> Some c | _ -> None in
      Option.iter (follow_entry e pn) follow;
      (* DRV 3: released, the level high (aux bit 0: barrel's seg_f), a coded line's Released (below) *)
      let rel_high = e.coder_pkg && match coder_of e pn with Some c -> not (is_nrz c.code) | None -> false in
      (* a coded line's Released is High (core.ml; Core_interp's rule too):
         the segment's level, undriven, so a word after it starts from it *)
      let f = { B.no_flags with seg = true; keep = level = `High || (level = `Released && rel_high); tx = level <> `Released; mon = follow <> None } in
      (* the port's segment count is 12 bits (0 is 4096, Port_spec.phase) *)
      let seg ~m r = emit e ~m (B.Out { p = k; r; n = N 1; f; msb = false }) in
      (* len 0, held: DRV of the level; a Follow's, a 1-cycle following
         segment with last (its level holds after it: tport), as
         Core_interp has it (the schedule check's Mseg 0: a 1-cycle last
         item) *)
      let drv () =
        match level with
        | `Follow _ -> emit e ~m:(Mseg 0) (B.Out { p = k; r = opnd e 0 (K 1); n = N 1; f = { f with last = true }; msb = false })
        | _ -> emit e ~m:(Mseg 0) (B.Drv { p = k; level = (match level with `Low -> 0 | `High -> 1 | _ -> if rel_high then 3 else 2) })
      in
      match len with
      | K 0 -> drv ()
      | K c when c <= 4095 -> seg ~m:(Mseg c) (opnd e 0 len)
      | K c ->
          (* past the count: a chain of segments of the level, each at most
             4095, as even as can be (the item after each is queued behind
             it, so the line holds the level throughout: exact, the schedule
             check holds every link to its queue time) *)
          let n = (c + 4094) / 4095 in
          List.iteri (fun j () -> let piece = (c / n) + if j < c mod n then 1 else 0 in seg ~m:(Mseg piece) (opnd e 0 (K piece))) (List.init n (fun _ -> ()))
      | _ ->
          (* a run-time length: exact for 1..4095 (its range, from its
             registers' widths and constants); 0 is the held segment (DRV),
             as the semantics has it *)
          let lo, hi = range len in
          if hi > 4095 then unsup "a run-time Seg length of range %d..%d: past 4095 cycles (the port's 12-bit count; bound it by its register's width, an Ext or an And)" lo hi;
          let r = opnd e 0 len in
          if lo > 0 then seg ~m:(Msegr (lo, hi)) r
          else (
            let lz = gensym e "seg0" and lend = gensym e "segd" in
            jump e (fun t -> B.Bi { kind = Beq; ra = r; imm = 0; target = t }) lz;
            seg ~m:(Msegr (1, hi)) r;
            jump e (fun t -> B.Jmp { target = t }) lend;
            label e lz;
            drv ();
            label e lend))

(* ---- events ---- *)

let external_ev = function Fired _ | Level _ | Data _ | Room _ -> true | Taken _ | Result _ | Flag _ -> false

(* Abort (`Port p): PABORT, and the PSTAT that clears its flags where the program reads them *)
let abort_port e (p : pin) =
  emit e (B.Pabort { p = port e p });
  if Hashtbl.mem e.checked p.p_id then emit e (B.Pstat { r = 0; p = port e p })

(* a deadline past what T holds (2^15): chunks of at most [chunk], counted in r1 *)
let chunk = 30000

let rec wait e evs dl =
  match dl with
  | Some (Within d, l) when d > chunk ->
      let k = (d + chunk - 1) / chunk in
      let c = (d + k - 1) / k in
      (* exact: the first chunk takes the remainder (k - 1 chunks of c after it; was k of c, up to k - 1 cycles long) *)
      let c0 = d - ((k - 1) * c) in
      let top = gensym e "lw" and tl = gensym e "lwt" and again = gensym e "lwa" and go = gensym e "lwgo" in
      emit e (B.Ldi { rd = 1; imm = k });
      emit e (B.Addt { b = I c0; base = 1 });
      label e top;
      wait1 e evs (Some (`Set, Some tl));
      jump e (fun t -> B.Jmp { target = t }) go;
      label e tl;
      jump e (fun t -> B.Dbnz { ra = 1; target = t }) again;
      jump e (fun t -> B.Jmp { target = t }) (Option.value l ~default:go);
      label e again;
      emit e (B.Addt { b = I c; base = 0 });
      jump e (fun t -> B.Jmp { target = t }) top;
      label e go
  | Some (t, l) -> wait1 e evs (Some (`T t, l))
  | None -> wait1 e evs None

and wait1 e evs dl =
  let mm = if List.exists (fun (ev, _) -> external_ev ev) evs then Mwait_ext else Mnone in
  let srcs = List.map (fun (ev, l) -> (src e ev, l)) evs in
  let srcs =
    match dl with
    | Some (t, l) ->
        (match t with
        | `T (At_t r) -> let x = opnd e 1 (R r) in emit e (B.Sett { ra = x })
        | `T (Within d) -> emit e (B.Addt { b = I d; base = 1 })
        | `Set -> ());
        srcs @ [ (B.src_t, l) ]
    | None -> srcs
  in
  match srcs with
  | [] -> ()
  | [ (s, None) ] -> emit e ~m:mm (B.Wait { src0 = s; src1 = B.src_none; target = 0 })
  | [ (s, Some l) ] -> emit e ~m:mm (B.Wait { src0 = s; src1 = B.src_none; target = 0 }); to_label e l
  | [ (s0, None); (s1, Some l) ] -> jump e ~m:mm (fun t -> B.Wait { src0 = s0; src1 = s1; target = t }) l
  | [ (s0, Some l0); (s1, l1) ] ->
      let go = gensym e "go" in
      jump e ~m:mm (fun t -> B.Wait { src0 = s0; src1 = s1; target = t }) (Option.value l1 ~default:go);
      to_label e l0;
      label e go
  | [ (s0, None); (s1, None) ] ->
      let go = gensym e "go" in
      jump e ~m:mm (fun t -> B.Wait { src0 = s0; src1 = s1; target = t }) go;
      label e go
  | _ ->
      (* more than two sources: poll them (EVT) in order; the first that holds goes on *)
      let top = gensym e "poll" and go = gensym e "go" in
      label e top;
      List.iter
        (fun (s, l) ->
          emit e (B.Evt { rd = 0; src = s });
          jump e ~m:mm (fun t -> B.Bi { kind = Bne; ra = 0; imm = 0; target = t }) (match l with Some l -> l | None -> go))
        srcs;
      jump e (fun t -> B.Jmp { target = t }) top;
      label e go

(* the jump from a WAIT's fall-through to [l]: a block that begins with
   Abort (`Port p) has its PABORT here, before the JMP to the rest of the
   block (its label ~a): the Abort right after the WAIT, so its STOP lands
   in Window.abort (wake + pipe; a JMP between costs another wake) *)
and to_label e l =
  match Hashtbl.find_opt e.heads l with
  | Some p -> abort_port e p; jump e (fun t -> B.Jmp { target = t }) (l ^ "~a")
  | None -> jump e (fun t -> B.Jmp { target = t }) l

(* ---- statements ---- *)

let crc_poly e (c : crc) =
  let key = (c.width, c.poly) in
  match List.find_index (( = ) key) e.polys with
  | Some i -> i
  | None ->
      e.polys <- e.polys @ [ key ];
      let i = List.length e.polys - 1 in
      if i >= 4 then unsup "more than 4 CRC polynomials";
      i

let ends_flow l = match List.rev l with (Goto _ | End _) :: _ -> true | _ -> false

let sflg e j v = emit e (B.Pcfg { p = B.cond_port 0; reg = B.ca_sflg; sub = 0; b = I (if v then 1 lsl j else 1 lsl (8 + j)) })

(* a register narrower than 16 bits holds its value's low bits (core.ml:
   a write keeps r_width bits): an AND after a write that may be wider
   (found by verif/cert/cc: a Pop of a host word into an 8-bit reg) *)
let rec fits w (x : expr) =
  match x with
  | K c -> c >= 0 && c < 1 lsl w
  | R r -> r.r_width <= w
  | Ext (_, _, len) -> len <= w
  | Par _ | Op ((Eq | Ne | Ltu | Geu), _, _) | Pin _ | Ev _ -> true
  | Op (And, a, b) -> fits w a || fits w b
  | Op ((Andn | Shr), a, _) -> fits w a
  | _ -> false

let narrow e (r : reg) k ?x () =
  if r.r_width < 16 && not (match x with Some x -> fits r.r_width x | None -> false) then
    emit e (B.Alu { f = AND; rd = k; ra = k; b = I ((1 lsl r.r_width) - 1); aux = 0 })

let rec stmt e (s : stmt) =
  match s with
  | Set (r, x) -> (
      (match home e r with
      | `R k when safe e k x -> into e k x; narrow e r k ~x ()
      | `R k -> into e 0 x; narrow e r 0 ~x (); emit e (B.Alu { f = MOV; rd = k; ra = 0; b = R 0; aux = 0 })
      | `M off -> into e 0 x; narrow e r 0 ~x (); emit e (B.St { rd = 0; off }));
      match Hashtbl.find_opt e.flags r.r_id with
      | None -> ()
      | Some j -> (
          (* the soft flag mirrors the reg's bit 0: immediate masks (the image renumbers them) *)
          match x with
          | K c -> sflg e j (c land 1 = 1)
          | _ ->
              let lc = gensym e "clr" and lend = gensym e "sf" in
              let v = opnd e 0 (R r) in
              emit e (B.Alu { f = AND; rd = 0; ra = v; b = I 1; aux = 0 });
              jump e (fun t -> B.Bi { kind = Beq; ra = 0; imm = 0; target = t }) lc;
              sflg e j true;
              jump e (fun t -> B.Jmp { target = t }) lend;
              label e lc;
              sflg e j false;
              label e lend))
  | Store (t, i, v) -> (
      let rv = opnd e 0 v in
      let ri = opnd e 1 i in
      match table_off e t with
      | `Page o -> emit e (B.Stx { rd = rv; ra = ri; off = Lay.page_rel + o })
      | `Const _ -> unsup "Store into constant table %s" t.t_name)
  | Crc (st, hi_r, c, x, n) -> (
      let poly = crc_poly e c in
      if n > 8 && not c.lsb then unsup "Crc over %d bits MSB first" n;
      let wide = hi_r <> None in
      let steps = if n <= 8 then [ (false, n) ] else [ (false, 8); (true, n - 8) ] in
      let ops rb d = List.iter (fun (hi, n) -> emit e (B.Crc { rd = d; rb; n; lsb = c.lsb; hi; poly; wide })) steps in
      (* the crc's bits: a register narrower than them holds their low bits (narrow) *)
      let xw = K ((1 lsl min 16 c.width) - 1) and xh = K ((1 lsl max 0 (c.width - 16)) - 1) in
      let nh d = match hi_r with Some h -> narrow e h d ~x:xh () | None -> () in
      match (home e st, Option.map (home e) hi_r) with
      | `R k, None -> ops (opnd e 1 x) k; narrow e st k ~x:xw ()
      | `M off, None ->
          let rb = opnd e 1 x in
          emit e (B.Ld { rd = 0; off }); ops rb 0; narrow e st 0 ~x:xw (); emit e (B.St { rd = 0; off })
      | `R k, Some (`R k1) when k land 1 = 0 && k1 = k + 1 -> ops (opnd e 0 x) k; narrow e st k ~x:xw (); nh k1
      | lo, Some hi ->
          let rb = match x with R r -> (match home e r with `R k -> k | `M _ -> unsup "a wide Crc off a register pair: its operand %s in the page" r.r_name) | _ -> unsup "a wide Crc off a register pair: its operand not a register" in
          let ld d = function `R k -> emit e (B.Alu { f = MOV; rd = d; ra = k; b = R k; aux = 0 }) | `M off -> emit e (B.Ld { rd = d; off }) in
          let put d = function `R k -> emit e (B.Alu { f = MOV; rd = k; ra = d; b = R d; aux = 0 }) | `M off -> emit e (B.St { rd = d; off }) in
          ld 0 lo; ld 1 hi; ops rb 0; narrow e st 0 ~x:xw (); nh 1; put 0 lo; put 1 hi)
  | If (c, [ Goto l ], b) -> branch e ~when_true:true c l; List.iter (stmt e) b
  | If (c, a, [ Goto l ]) -> branch e ~when_true:false c l; List.iter (stmt e) a
  | If (c, a, b) ->
      let le = gensym e "else" and lend = gensym e "fi" in
      branch e ~when_true:false c (if b = [] then lend else le);
      List.iter (stmt e) a;
      if b <> [] then (
        if not (ends_flow a) then jump e (fun t -> B.Jmp { target = t }) lend;
        label e le;
        List.iter (stmt e) b);
      label e lend
  | Goto l -> jump e (fun t -> B.Jmp { target = t }) l
  | Config (p, c) -> config e p c
  | Put (p, it, at) -> put e p it at
  | Get (p, r, n) when lanes_of e p ->
      (* a lanes result: raw (the nibbles shift into the low bits), its low n bits *)
      let k = port e p in
      let d = match home e r with `R d -> d | `M _ -> 0 in
      emit e (B.In { r = d; p = k; n = N (max 1 (n / 4)); al = Raw });
      if n < 16 then emit e (B.Alu { f = EXT; rd = d; ra = d; b = I ((n - 1) lsl 4); aux = (n - 1) lsl 4 });
      (match home e r with `M off -> emit e (B.St { rd = 0; off }) | `R _ -> ())
  | Get (p, r, n) -> (
      let k = port e p in
      let al = if msb_of e p then B.Msb else B.Lsb in
      let x = K ((1 lsl n) - 1) in
      match home e r with
      | `R d -> emit e (B.In { r = d; p = k; n = N n; al }); narrow e r d ~x ()
      | `M off -> emit e (B.In { r = 0; p = k; n = N n; al }); narrow e r 0 ~x (); emit e (B.St { rd = 0; off }))
  | Abort (`Port p) -> abort_port e p
  | Abort (`Cond c) -> emit e (B.Pcfg { p = B.cond_port 0; reg = B.ca_clr; sub = 0; b = I (1 lsl centry e c) })
  | Wait (evs, dl) -> wait e evs dl
  | On [] -> emit e (B.Off { mask = (1 lsl e.max_on) - 1 })
  | On hs ->
      let n = List.length hs in
      if n > Js_asic.Barrel.on_entries then unsup "On with %d entries (the package has %d)" n Js_asic.Barrel.on_entries;
      (* On replaces the armed set: the entries it does not name are disarmed *)
      if e.max_on > n then emit e (B.Off { mask = ((1 lsl e.max_on) - 1) land lnot ((1 lsl n) - 1) });
      List.iteri (fun i (ev, l) -> jump e (fun t -> B.On { entry = i; src = src e ev; target = t }) l) hs
  | Push (ch, x) -> let r = opnd e 0 x in emit e (B.Push { ch = chan e ch; rd = r })
  | Pop (ch, r) -> (
      match home e r with
      | `R d -> emit e ~m:Mwait_ext (B.Pop { rd = d; ch = chan e ch }); narrow e r d ()
      | `M off -> emit e ~m:Mwait_ext (B.Pop { rd = 0; ch = chan e ch }); narrow e r 0 (); emit e (B.St { rd = 0; off }))
  | Stamp r -> (
      match home e r with
      | `R d -> emit e (B.Time { rd = d }); narrow e r d ()
      | `M off -> emit e (B.Time { rd = 0 }); narrow e r 0 (); emit e (B.St { rd = 0; off }))
  | End None -> emit e B.Done
  | End (Some x) -> emit e (B.Fail { e = x })

(* a statement's name and its port / reg, for refusals *)
let stmt_kind = function
  | Set (r, _) -> "Set " ^ r.r_name
  | Store (t, _, _) -> "Store " ^ t.t_name
  | Crc (r, _, _, _, _) -> "Crc " ^ r.r_name
  | If _ -> "If"
  | Goto l -> "Goto " ^ l
  | Config (p, _) -> "Config " ^ p.p_name
  | Put (p, Word _, _) -> "Put " ^ p.p_name ^ " Word"
  | Put (p, Seg _, _) -> "Put " ^ p.p_name ^ " Seg"
  | Get (p, r, _) -> "Get " ^ p.p_name ^ " " ^ r.r_name
  | Abort (`Port p) -> "Abort " ^ p.p_name
  | Abort (`Cond c) -> Printf.sprintf "Abort cond %d" c.k
  | Wait _ -> "Wait"
  | On l -> Printf.sprintf "On (%d)" (List.length l)
  | Push (c, _) -> "Push " ^ c.c_name
  | Pop (c, _) -> "Pop " ^ c.c_name
  | Stamp r -> "Stamp " ^ r.r_name
  | End _ -> "End"

(* the block (label) and offset of a pc *)
let where (pg_labels : (string * int) list) pc =
  match List.fold_left (fun best (l, a) -> if a <= pc && (match best with Some (_, b) -> a >= b | None -> true) then Some (l, a) else best) None pg_labels with
  | Some (l, a) -> Printf.sprintf "%s+%d" l (pc - a)
  | None -> "?"

(* ---- a process ---- *)

let rec uses acc = function
  | Set (r, x) -> ex (bump acc r) x
  | Store (_, i, v) -> ex (ex acc i) v
  | Crc (r, h, _, x, _) -> ex (bump (bump (match h with Some q -> bump (bump acc q) q | None -> acc) r) r) x
  | If (c, a, b) -> List.fold_left uses (List.fold_left uses (ex acc c) a) b
  | Put (_, Word { v; n; _ }, t) -> ex (ex (match t with Some r -> bump acc r | None -> acc) v) n
  | Put (_, Seg { len; _ }, t) -> ex (match t with Some r -> bump acc r | None -> acc) len
  | Get (_, r, _) | Pop (_, r) | Stamp r -> bump acc r
  | Push (_, x) -> ex acc x
  | Wait (_, Some (At_t r, _)) -> bump acc r
  | Config (_, { timing = Rate { a; b; _ }; _ }) -> ex (ex acc a) b
  | _ -> acc

and bump acc r = (r, 1) :: acc

and ex acc = function
  | R r -> bump acc r
  | K _ | Pin _ | Ev _ -> acc
  | Op (_, a, b) -> ex (ex acc a) b
  | Ext (a, _, _) | Par a | Rev (a, _) | Idx (_, a) -> ex acc a

let rec iter_stmts f l = List.iter (fun s -> f s; match s with If (_, a, b) -> iter_stmts f a; iter_stmts f b | _ -> ()) l
let all_stmts (pr : process) f = List.iter (fun t -> List.iter (fun b -> iter_stmts f b.body) t.blocks) pr.transactions

(* ---- liveness (register allocation) ----
   Backward over the statements, blocks joined by Goto and the fall
   through; End goes to every transaction's entry (vars persist between
   transactions). An On handler can be entered at any op while it is
   armed (the chip cuts in between ops): at each statement that blocks or
   writes a var, the live-in of every handler that may be armed there (a
   forward pass: On replaces the armed set, a handler is entered with what
   was armed where it fired) is live too, and at an On its handlers'; the
   other statements change no register, and liveness carries the rest
   back to the vars' writes. Two vars interfere
   when both are live at a point (or one is written where the other is
   live after): the coloring below gives them different registers. *)
module IS = Set.Make (Int)
module SS = Set.Make (String)

let rec ex_ids acc = function
  | R r -> IS.add r.r_id acc
  | K _ | Pin _ | Ev _ -> acc
  | Op (_, a, b) -> ex_ids (ex_ids acc a) b
  | Ext (a, _, _) | Par a | Rev (a, _) | Idx (_, a) -> ex_ids acc a

(* a fixpoint over the blocks: [step get key s v] the value after s from
   v before it (joining into labels with [join]); [init] the transactions'
   entries' value *)
let armed_sets (pr : process) =
  let at = Hashtbl.create 64 and inb = Hashtbl.create 32 in
  let get l = try Hashtbl.find inb l with Not_found -> SS.empty in
  let changed = ref false in
  let join l v = let o = get l in let n = SS.union o v in if not (SS.equal o n) then (changed := true; Hashtbl.replace inb l n) in
  let entries = List.filter_map (fun (t : transaction) -> match t.blocks with b :: _ -> Some b.name | [] -> None) pr.transactions in
  let rec sts key v l = List.fold_left (fun (v, i) s -> (st (key ^ "/" ^ string_of_int i) v s, i + 1)) (v, 0) l |> fst
  and st key v s =
    Hashtbl.replace at key (SS.union v (try Hashtbl.find at key with Not_found -> SS.empty));
    match s with
    | On hs ->
        let n = SS.of_list (List.map snd hs) in
        (* a handler starts with what was armed where it fired, less itself *)
        SS.iter (fun l -> join l (SS.remove l n)) n;
        n
    | If (_, a, b) -> SS.union (sts (key ^ "t") v a) (sts (key ^ "f") v b)
    | Goto l -> join l v; SS.empty
    | Wait (evs, dl) ->
        let cont = List.exists (fun (_, l) -> l = None) evs || (match dl with Some (_, None) -> true | None -> evs = [] | _ -> false) in
        List.iter (fun (_, l) -> Option.iter (fun l -> join l v) l) evs;
        (match dl with Some (_, Some l) -> join l v | _ -> ());
        if cont then v else SS.empty
    | End _ -> List.iter (fun l -> join l v) entries; SS.empty
    | _ -> v
  in
  let pass () =
    changed := false;
    List.iter
      (fun (t : transaction) ->
        let rec go = function
          | [] -> ()
          | (b : block) :: rest ->
              let v = sts b.name (get b.name) b.body in
              (match rest with n :: _ -> join n.name v | [] -> List.iter (fun l -> join l v) entries);
              go rest
        in
        go t.blocks)
      pr.transactions;
    (* a handler armed where it fires *)
    Hashtbl.iter (fun _ v -> SS.iter (fun l -> join l (SS.remove l v)) v) at;
    !changed
  in
  let n = ref 0 in
  while pass () && !n < 200 do incr n done;
  fun key -> try Hashtbl.find at key with Not_found -> SS.empty

let interference (pr : process) =
  let armed = armed_sets pr in
  let live_in = Hashtbl.create 32 in
  let li l = try Hashtbl.find live_in l with Not_found -> IS.empty in
  let entries () = List.fold_left (fun a (t : transaction) -> match t.blocks with b :: _ -> IS.union a (li b.name) | [] -> a) IS.empty pr.transactions in
  let points = ref [] in
  let record = ref false in
  let point l = if !record then points := l :: !points in
  (* live before [s], given live after it *)
  let rec st key out (s : stmt) =
    (* the handlers that can cut in here and find a register changed: at a
       blocking statement or one that writes a var (the others leave every
       register as it was); at On, the ones it arms *)
    let hs = match s with
      | On l -> SS.of_list (List.map snd l)
      | Set _ | Crc _ | Get _ | Pop _ | Stamp _ | Put _ | Wait _ | Push _ | Config _ -> armed key
      | Store _ | If _ | Goto _ | Abort _ | End _ -> SS.empty
    in
    let h = SS.fold (fun l a -> IS.union a (li l)) hs IS.empty in
    let out = IS.union h out in
    let def r x = point (IS.add r.r_id out); IS.union x (IS.remove r.r_id out) in
    let b =
      match s with
      | Set (r, x) -> def r (ex_ids IS.empty x)
      | Store (_, i, v) -> ex_ids (ex_ids out i) v
      | Crc (r, h, _, x, _) ->
          let ids = IS.add r.r_id (match h with Some q -> IS.add q.r_id out | None -> out) in
          point ids; ex_ids ids x
      | If (c, a, b) -> ex_ids (IS.union (sts (key ^ "t") out a) (sts (key ^ "f") out b)) c
      | Goto l -> li l
      | Config (_, { timing = Rate { a; b; _ }; _ }) -> ex_ids (ex_ids out a) b
      | Config _ | Abort _ | On _ -> out
      | Put (_, it, at) ->
          let o = match it with Word { v; n; _ } -> ex_ids (ex_ids out v) n | Seg { len; _ } -> ex_ids out len in
          (match at with Some r -> IS.add r.r_id o | None -> o)
      | Get (_, r, _) | Pop (_, r) | Stamp r -> def r IS.empty
      | Wait ([], None) -> out
      | Wait (evs, dl) ->
          let tgt = function Some l -> li l | None -> out in
          let x = List.fold_left (fun a (_, l) -> IS.union a (tgt l)) IS.empty evs in
          (match dl with Some (t, l) -> IS.union (IS.union x (tgt l)) (match t with At_t r -> IS.singleton r.r_id | Within _ -> IS.empty) | None -> x)
      | Push (_, x) -> ex_ids out x
      | End _ -> entries ()
    in
    let b = IS.union h b in
    point b;
    b
  and sts key out l =
    let n = List.length l in
    fst (List.fold_right (fun s (o, i) -> (st (key ^ "/" ^ string_of_int i) o s, i - 1)) l (out, n - 1))
  in
  let pass () =
    let changed = ref false in
    List.iter
      (fun (t : transaction) ->
        let rec go = function
          | [] -> ()
          | (b : block) :: rest ->
              let fall = match rest with n :: _ -> li n.name | [] -> entries () in
              let x = sts b.name fall b.body in
              if not (IS.equal x (li b.name)) then (changed := true; Hashtbl.replace live_in b.name x);
              go rest
        in
        go t.blocks)
      pr.transactions;
    !changed
  in
  let n = ref 0 in
  while pass () && !n < 200 do incr n done;
  record := true;
  ignore (pass ());
  (match Sys.getenv_opt "RA_LIVE" with
  | Some v ->
      let id = List.find_map (fun r -> if r.r_name = v then Some r.r_id else None) pr.regs in
      Hashtbl.iter (fun l x -> if Option.fold ~none:false ~some:(fun i -> IS.mem i x) id then Printf.eprintf "live in %s\n" l) live_in;
      List.iter (fun (t : transaction) -> List.iter (fun (b : block) -> Printf.eprintf "armed %s: %s\n" b.name (String.concat "," (SS.elements (armed (b.name ^ "/0")))))  t.blocks) pr.transactions
  | None -> ());
  let edges = Hashtbl.create 64 in
  List.iter (fun p -> IS.iter (fun a -> IS.iter (fun b -> if a <> b then Hashtbl.replace edges (a, b) ()) p) p) !points;
  fun a b -> Hashtbl.mem edges (a, b)

type program = {
  ops : B.op array;
  meta : meta array;
  entries : (string * int) list; (* transaction -> pc *)
  homes : (string * string) list; (* reg -> r<k> / [off] *)
  result : L.result;
  (* the correspondence the certificate states (core_cert.ml) *)
  labels : (string * int) list; (* the blocks' and transactions' labels -> pc *)
  pins : (string * int) list; (* pin -> chip port *)
  chan_ix : (string * int) list; (* channel -> the code's index *)
  cents : (int * int) list; (* core cond k -> local entry *)
  flag_ix : (string * int) list; (* Flag reg -> local soft flag *)
  table_at : (string * [ `Const of int | `Page of int ]) list;
  stretch : (int * int option) list; (* a Clock_out port -> its stretch (None: any) *)
  pbounds : (int * (int * int)) list; (* a param narrower than 16 bits: its home (a page word 1000 + off, or a register) -> 0 .. 2^width - 1, the host's contract (Core.Host; cc's pw.) *)
}

(* the package's ports have the line coder (tport section 7) *)
let coder_pkg () = List.exists (fun p -> (Js_asic.Bchip.port_feat p).Tp.coder) (List.init Js_asic.Bchip.ports Fun.id)

(* the codes a process configures (not nrz), with the pins: what the image's bank must hold *)
let codes (pr : process) =
  let l = ref [] in
  List.iter (fun t -> List.iter (fun b -> iter_stmts (function Config (p, c) when not (is_nrz c.code) -> l := (p.p_name, c.code) :: !l | _ -> ()) b.body) t.blocks) pr.transactions;
  List.rev !l

(* the image's bank: Linecoder.pack ~rows of every code; the packed code
   of each (by the code); Error naming the lines when they need more rows.
   None without the coder (the package has no bank) *)
let bank ?(rows = Js_asic.Tport.default.rows) (lines : (string * Linecoder.t) list) =
  if not (coder_pkg ()) then Ok ([], 0, fun _ -> None) else
  let cs = List.sort_uniq compare (List.map snd lines) in
  match Linecoder.pack ~rows cs with
  | tab, endf, packed ->
      let tbl = List.combine cs packed in
      Ok (Linecoder.bank_words ~rows (tab, endf), Array.length tab, fun c -> List.assoc_opt c tbl)
  | exception Failure m ->
      Error (Printf.sprintf "%s; the lines: %s" m (String.concat ", " (List.map (fun (p, (c : Linecoder.t)) -> Printf.sprintf "%s %s (%d rows)" p c.name (Linecoder.states c)) lines)))

(* ---- shared code (the word budget) ----
   Repeated op sequences of the lowered code, inside a run with no label:
   - a tail (a sequence that ends in a JMP, DONE or FAIL): one copy stays
     (a label before it), the others become a JMP to it;
   - a straight sequence (ops only, no jump): a subroutine at the end of the
     code (its ops, RET), each copy a CALL. There is one CALL level (LR):
     no body holds a CALL, and bodies are not shared again.
   Greedy, the largest saving first, while one saves 2 words or more.
   Sharing adds a JMP or a CALL and a RET to a path: the compiler uses it
   only when the image needs the words, and keeps it only if the schedule
   check still passes at the same slots (core_barrel.ml). *)
type key = Kop of B.op * meta | Kj of B.op * string * meta

let share_code ~(hot : string -> bool) (l : ins list) =
  let fresh = ref 0 in
  let subs = ref [] in
  let key = function I (o, m) -> Some (Kop (o, m)) | J (f, x, m) -> Some (Kj (f 0, x, m)) | L _ -> None in
  let is_end = function I ((B.Done | B.Fail _), _) -> true | J (f, _, _) -> (match f 0 with B.Jmp _ -> true | _ -> false) | _ -> false in
  let plain = function I ((B.Call _ | B.Ret), _) -> false | I _ -> true | _ -> false in
  let rec step l =
    let a = Array.of_list l in
    let n = Array.length a in
    (* the items of a hot block (a loop's: the register allocation's
       weight) stay as they are *)
    let warm = Array.make n false in
    let cur = ref false in
    Array.iteri (fun i x -> (match x with L x when String.length x > 0 && not (String.contains x '.') -> cur := hot x | _ -> ()); warm.(i) <- !cur) a;
    (* runs: maximal stretches with no label *)
    let best = ref None in
    (* among equal savings the smallest start wins (then the shorter, a
       tail before a body): the order of [occ]'s Hashtbl is not the
       program's (ISA1: lin_node's words moved with the op type's hash) *)
    let consider kind i len saving =
      let rank (k, i, len, _) = (i, len, match k with `T -> 0 | `S -> 1) in
      match !best with
      | Some ((_, _, _, s) as b) when s > saving || (s = saving && rank b <= rank (kind, i, len, saving)) -> ()
      | _ -> best := Some (kind, i, len, saving)
    in
    let occ = Hashtbl.create 1024 in
    let add k i = Hashtbl.replace occ k (i :: (try Hashtbl.find occ k with Not_found -> [])) in
    for i = 0 to n - 1 do
      (* the sequences that start at i: subroutine bodies while every item
         is a plain op, a tail at the first JMP / DONE / FAIL *)
      let rec grow j acc allplain =
        if j < n && j - i < 32 then
          match key a.(j) with
          | None -> ()
          | Some k ->
              let acc = k :: acc in
              if is_end a.(j) then (if j > i then add (`T, acc) i)
              else
                let allplain = allplain && plain a.(j) in
                if allplain && j > i then add (`S, acc) i;
                match a.(j) with I (B.Ret, _) -> () | _ -> grow (j + 1) acc allplain
      in
      grow i [] true
    done;
    Hashtbl.iter
      (fun (kind, ks) starts ->
        let len = List.length ks in
        (* non-overlapping occurrences, in order *)
        let starts = List.sort compare starts in
        let rec pick last = function s :: r when s >= last -> s :: pick (s + len) r | _ :: r -> pick last r | [] -> [] in
        let ss = pick 0 starts in
        let cold = List.filter (fun i -> not warm.(i)) ss in
        let c = List.length cold in
        match kind with
        | `T ->
            (* one copy stays (a hot one if there is one), the cold others jump to it *)
            let kept = match List.filter (fun i -> warm.(i)) ss with i :: _ -> i | [] -> List.hd ss in
            let r = List.length (List.filter (fun i -> i <> kept) cold) in
            if r >= 1 then consider `T kept len (r * (len - 1))
        | `S ->
            if c >= 2 && List.for_all (fun k -> match k with Kop ((B.Call _ | B.Ret), _) | Kj _ -> false | Kop _ -> true) ks then
              consider `S (List.hd cold) len ((c * len) - (c + len + 1)))
      occ;
    match !best with
    | Some (kind, i, len, saving) when saving >= 2 ->
        let pat = Array.to_list (Array.sub a i len) |> List.map key in
        let same j = j + len <= n && List.for_all2 (fun k x -> k = key x) pat (Array.to_list (Array.sub a j len)) in
        incr fresh;
        let lab = Printf.sprintf "%s.%d" (match kind with `T -> "tail" | `S -> "sub") !fresh in
        let out = ref [] and j = ref 0 in
        while !j < n do
          if !j = i && kind = `T then (out := List.rev_append (L lab :: Array.to_list (Array.sub a !j len)) !out; j := !j + len)
          else if same !j && not warm.(!j) then (
            out := J ((fun t -> match kind with `T -> B.Jmp { target = t } | `S -> B.Call { target = t }), lab, Mnone) :: !out;
            j := !j + len)
          else (out := a.(!j) :: !out; incr j)
        done;
        (match kind with `S -> subs := (lab, Array.to_list (Array.sub a i len)) :: !subs | `T -> ());
        step (List.rev !out)
    | _ -> l
  in
  let body = step l in
  body @ List.concat_map (fun (lab, ops) -> (L lab :: ops) @ [ I (B.Ret, Mnone) ]) (List.rev !subs)

(* Identical code (the word budget's first step, with [share]): two
   labels whose code is the same op for op, their jumps' targets and their
   fall throughs equivalent, are one (partition refinement, as a DFA's
   states are minimised: start from the ops' shapes, split by the
   targets' classes until stable). Each class keeps its first copy; the
   others become a JMP to it (thread / dead then drop what nothing
   reaches). Across transactions too (lin_node's two roles' shared
   blocks). *)
let merge_blocks (l : ins list) =
  let a = Array.of_list l in
  let n = Array.length a in
  (* segments: from a run of labels to the next label; [seg_of] a label's *)
  let seg_of = Hashtbl.create 64 and segs = ref [] in
  let i = ref 0 in
  while !i < n do
    match a.(!i) with
    | L _ ->
        let labs = ref [] in
        while !i < n && (match a.(!i) with L _ -> true | _ -> false) do (match a.(!i) with L x -> labs := x :: !labs | _ -> ()); incr i done;
        let st = !i in
        while !i < n && (match a.(!i) with L _ -> false | _ -> true) do incr i done;
        let k = List.length !segs in
        List.iter (fun x -> Hashtbl.replace seg_of x k) !labs;
        segs := (List.rev !labs, st, !i) :: !segs
    | _ -> incr i
  done;
  let segs = Array.of_list (List.rev !segs) in
  let m = Array.length segs in
  let ops k = let _, st, en = segs.(k) in Array.to_list (Array.sub a st (en - st)) in
  let falls k =
    match List.rev (ops k) with
    | I ((B.Done | B.Fail _ | B.Ret | B.Jmp _ | B.B { cc = Always; _ }), _) :: _ -> false
    | J (f, _, _) :: _ -> (match f 0 with B.Jmp _ | B.B { cc = Always; _ } -> false | _ -> true)
    | _ -> true
  in
  (* a JMP at a segment's end is its next, as a fall through is (the
     same code where one copy is laid out before its target) *)
  let body k = match List.rev (ops k) with J (f, x, _) :: r when (match f 0 with B.Jmp _ -> true | _ -> false) -> (List.rev r, Some x) | _ -> (ops k, None) in
  let shape k = let b, j = body k in (List.map (function I (o, mt) -> `I (o, mt) | J (f, _, mt) -> `J (f 0, mt) | L _ -> `L) b, j <> None || (falls k && k + 1 < m)) in
  let cl cls x = match Hashtbl.find_opt seg_of x with Some s -> cls.(s) | None -> -1 - Hashtbl.hash x in
  let tgts cls k =
    let b, j = body k in
    (List.filter_map (function J (_, x, _) -> Some (cl cls x) | _ -> None) b,
     match j with Some x -> cl cls x | None -> if falls k && k + 1 < m then cls.(k + 1) else -1)
  in
  let number keyf =
    let h = Hashtbl.create 64 in
    Array.init m (fun k -> let key = keyf k in match Hashtbl.find_opt h key with Some c -> c | None -> let c = Hashtbl.length h in Hashtbl.replace h key c; c)
  in
  let entry k = let labs, _, _ = segs.(k) in List.exists (fun x -> String.length x > 3 && String.sub x 0 3 = "tr:") labs in
  (* an entry keeps its own code (a JMP there would cost its first op) *)
  let cls = ref (number (fun k -> (shape k, if entry k then k else -1))) in
  let rec fix () =
    let c = !cls in
    let c' = number (fun k -> (c.(k), tgts c k)) in
    let count x = Array.fold_left (fun s v -> max s (v + 1)) 0 x in
    cls := c';
    if count c' <> count c then fix ()
  in
  fix ();
  let rep = Hashtbl.create 64 in
  Array.iteri (fun k c -> if not (Hashtbl.mem rep c) then Hashtbl.replace rep c k) !cls;
  let first k = let labs, _, _ = segs.(k) in List.hd labs in
  let out = ref [] in
  Array.iteri
    (fun k (labs, st, en) ->
      let r = Hashtbl.find rep !cls.(k) in
      List.iter (fun x -> out := L x :: !out) labs;
      if r = k || st = en then for j = st to en - 1 do out := a.(j) :: !out done
      else out := J ((fun t -> B.Jmp { target = t }), first r, Mnone) :: !out)
    segs;
  (* what comes before the first label *)
  let pre = let rec go j acc = if j < n && (match a.(j) with L _ -> false | _ -> true) then go (j + 1) (a.(j) :: acc) else List.rev acc in go 0 [] in
  pre @ List.rev !out

(* Labels are a transaction's (core.ml: Goto, a Wait's or an On's label
   names a block of the running transaction; Core_interp looks them up
   there), the image's code labels one namespace: a block name two
   transactions define is renamed in each to [tr/name] (the analyses below
   and the code see one block a name), and a label naming no block of its
   own transaction is refused. (lin_node: run_schedule's and serve's
   shared "f:" blocks resolved to serve's copy; the commander ran the
   responder's response code.) *)
let scope (pr : process) =
  let defs = Hashtbl.create 32 in
  List.iter (fun t -> List.iter (fun (b : block) -> Hashtbl.replace defs b.name (t.tr_name :: (try Hashtbl.find defs b.name with Not_found -> []))) t.blocks) pr.transactions;
  List.iter (fun t ->
      let seen = Hashtbl.create 16 in
      List.iter (fun (b : block) -> if Hashtbl.mem seen b.name then unsup "%s: block %s defined twice" t.tr_name b.name; Hashtbl.replace seen b.name ()) t.blocks)
    pr.transactions;
  let twice l = match Hashtbl.find_opt defs l with Some (_ :: _ :: _) -> true | _ -> false in
  let tr_scope (t : transaction) =
    let own l = List.exists (fun (b : block) -> b.name = l) t.blocks in
    let lab l = if not (own l) then unsup "%s: label %s names no block of the transaction" t.tr_name l else if twice l then t.tr_name ^ "/" ^ l else l in
    let olab = Option.map lab in
    let rec s = function
      | Goto l -> Goto (lab l)
      | If (c, a, b) -> If (c, List.map s a, List.map s b)
      | Wait (evs, dl) -> Wait (List.map (fun (ev, l) -> (ev, olab l)) evs, Option.map (fun (t, l) -> (t, olab l)) dl)
      | On hs -> On (List.map (fun (ev, l) -> (ev, lab l)) hs)
      | x -> x
    in
    { t with blocks = List.map (fun (b : block) -> { name = (if twice b.name then t.tr_name ^ "/" ^ b.name else b.name); body = List.map s b.body }) t.blocks }
  in
  { pr with transactions = List.map tr_scope pr.transactions }

let lower ?(nregs = 6) ?(packed = fun _ -> None) ?(share = false) (pl : place) (pr : process) =
  let pr = scope pr in
  (* register allocation: vars (and flags) by weighted use (a block on a
     cycle of one or two blocks, a loop's body, counts 16 times), the most
     used in r2..r7 *)
  let counts = Hashtbl.create 16 in
  let hot_blocks = ref [] in
  List.iter
    (fun t ->
      (* the block graph: Gotos and the fall through *)
      let rec gotos = function Goto l -> [ l ] | If (_, x, y) -> List.concat_map gotos x @ List.concat_map gotos y | _ -> [] in
      let succ = Hashtbl.create 16 in
      List.iteri
        (fun i b ->
          let fall = if ends_flow b.body then [] else match List.nth_opt t.blocks (i + 1) with Some n -> [ n.name ] | None -> [] in
          Hashtbl.replace succ b.name (fall @ List.concat_map gotos b.body))
        t.blocks;
      let succ_of n = try Hashtbl.find succ n with Not_found -> [] in
      let hot (b : block) = List.exists (fun c -> c = b.name || List.mem b.name (succ_of c)) (succ_of b.name) in
      List.iter
        (fun b ->
          if hot b then hot_blocks := b.name :: !hot_blocks;
          let w = if hot b then 16 else 1 in
          List.iter (fun (r, n) -> Hashtbl.replace counts r.r_id ((try Hashtbl.find counts r.r_id with Not_found -> 0) + (w * n))) (List.fold_left uses [] b.body))
        t.blocks)
    pr.transactions;
  let cnt r = try Hashtbl.find counts r.r_id with Not_found -> 0 in
  (* a var the old process has by name is the host's (I.read): its home is the page *)
  let vars = List.filter (fun r -> (r.r_kind = `Var || r.r_kind = `Flag) && cnt r > 0 && pl.reg_id (fst (Host.word r.r_name)) = None) pr.regs in
  let sorted = List.stable_sort (fun a b -> compare (cnt b) (cnt a)) vars in
  let max_on =
    let m = ref 0 in
    all_stmts pr (function On l -> m := max !m (List.length l) | _ -> ());
    !m
  in
  let e =
    { pl; home = Hashtbl.create 16; coders = Hashtbl.create 8; out = []; fresh = 0; polys = []; checked = Hashtbl.create 4; cache = None; centry = Hashtbl.create 8;
      chans = Hashtbl.create 8; tables = Hashtbl.create 4; flags = Hashtbl.create 4; nets = Hashtbl.create 4; lconds = []; netl = []; follow = None; pneeds = []; boot = []; co = []; max_on;
      coder_pkg = coder_pkg (); packed; coded = Hashtbl.create 4; puts = [];
      load = List.map (fun ((p : pin), c) -> (p.p_id, c)) (Core.Load.configs pr); at_load = false; drv_free = Hashtbl.create 4; driven = [];
      spill_base = 0; spill_d = 0; spill_max = 0; heads = Hashtbl.create 8 }
  in
  all_stmts pr (function Put _ as s -> e.puts <- s :: e.puts | _ -> ());
  all_stmts pr (function Config (p, c) when not (is_nrz c.code) -> Hashtbl.replace e.coded p.p_id () | _ -> ());
  (* the pins whose later Configs need no DRV (config, above) *)
  List.iter
    (fun (pid, (lc : coder)) ->
      let ok = ref true in
      all_stmts pr (function
        | Config (p, c) when p.p_id = pid && (c.idle <> lc.idle || c.od <> lc.od) -> ok := false
        | Put (p, Seg _, _) when p.p_id = pid -> ok := false
        | _ -> ());
      if !ok then Hashtbl.replace e.drv_free pid ())
    e.load;
  (* pins whose flags the program reads or sets *)
  let rec ev_pins = function Flag p -> [ p ] | _ -> [] and exp_pins = function
    | Ev ev -> ev_pins ev
    | Op (_, a, b) -> exp_pins a @ exp_pins b
    | Ext (a, _, _) | Par a | Rev (a, _) | Idx (_, a) -> exp_pins a
    | _ -> []
  in
  let owned = Hashtbl.create 8 in
  let ev_conds = function Fired c -> [ c.k ] | _ -> [] in
  all_stmts pr (fun s ->
      let ps =
        match s with
        | Put (p, Word { check = `Arb | `Mon; _ }, _) -> [ p ]
        | If (c, _, _) | Set (_, c) -> exp_pins c
        | Wait (evs, _) -> List.concat_map (fun (ev, _) -> ev_pins ev) evs
        | On l -> List.concat_map (fun (ev, _) -> ev_pins ev) l
        | _ -> []
      in
      List.iter (fun (p : pin) -> Hashtbl.replace e.checked p.p_id ()) ps;
      let ks = match s with Abort (`Cond c) -> [ c.k ] | Wait (evs, _) -> List.concat_map (fun (ev, _) -> ev_conds ev) evs | On l -> List.concat_map (fun (ev, _) -> ev_conds ev) l | _ -> [] in
      List.iter (fun k -> Hashtbl.replace owned k ()) ks);
  (* homes *)
  let page = ref 0 in
  let promoted = ref 0 in
  (* the most used first, each in the lowest of r2..r7 that no var it
     interferes with has; none free: the page *)
  let conflict = interference pr in
  let given = ref [] in
  (* a wide Crc's pair (lo, hi): both at once, lo on an even register *)
  let pairs = ref [] in
  all_stmts pr (function Crc (lo, Some hi, _, _, _) -> if not (List.mem_assoc lo.r_id !pairs) then pairs := (lo.r_id, hi) :: !pairs | _ -> ());
  let taken_by (r : reg) = List.filter_map (fun (q, k) -> if conflict r.r_id q then Some k else None) !given in
  let pair_of (r : reg) =
    match List.assoc_opt r.r_id !pairs with
    | Some hi -> Some (r, hi)
    | None -> Option.map (fun (lo, _) -> (List.find (fun q -> q.r_id = lo) pr.regs, r)) (List.find_opt (fun (_, h) -> h.r_id = r.r_id) !pairs)
  in
  List.iter
    (fun r ->
      if Hashtbl.mem e.home r.r_id then ()
      else
      match pair_of r with
      | Some (lo, hi) when List.memq lo vars && List.memq hi vars -> (
          let tl = taken_by lo and th = taken_by hi in
          match List.find_opt (fun k -> k land 1 = 0 && not (List.mem k tl) && not (List.mem (k + 1) th)) (List.init (nregs - 1) (fun i -> 2 + i)) with
          | Some k ->
              Hashtbl.replace e.home lo.r_id (`R k); Hashtbl.replace e.home hi.r_id (`R (k + 1));
              given := (lo.r_id, k) :: (hi.r_id, k + 1) :: !given; promoted := !promoted + 2
          | None -> ())
      | _ ->
      let taken = taken_by r in
      if Sys.getenv_opt "RA_DEBUG" <> None then
        Printf.eprintf "%s (%d): conflicts %s\n" r.r_name (cnt r) (String.concat " " (List.filter_map (fun q -> if conflict r.r_id q.r_id then Some q.r_name else None) pr.regs));
      match List.find_opt (fun k -> not (List.mem k taken)) (List.init nregs (fun i -> 2 + i)) with
      | Some k -> Hashtbl.replace e.home r.r_id (`R k); given := (r.r_id, k) :: !given; incr promoted
      | None -> Hashtbl.replace e.home r.r_id (`M !page); incr page)
    sorted;
  List.iter (fun r -> if not (Hashtbl.mem e.home r.r_id) then (Hashtbl.replace e.home r.r_id (`M !page); incr page)) pr.regs;
  List.iteri (fun j r -> Hashtbl.replace e.flags r.r_id j) (List.filter (fun r -> r.r_kind = `Flag) pr.regs);
  (* channels: the code's index i -> the old process's IR channel id *)
  let chans = List.sort (fun a b -> compare a.c_id b.c_id) pr.chans in
  List.iteri (fun i c -> Hashtbl.replace e.chans c.c_id i) chans;
  let lay_chans = List.map (fun c -> match pl.chan_id c.c_name with Some id -> id | None -> unsup "channel %s: not in the old process" c.c_name) chans in
  (* tables: written ones in the page (page-relative), the others in the table region *)
  let written = Hashtbl.create 4 in
  all_stmts pr (function Store (t, _, _) -> Hashtbl.replace written t.t_id () | _ -> ());
  let tdata = ref [] and twords = ref 0 in
  List.iter
    (fun t ->
      if Hashtbl.mem written t.t_id then (
        (match t.t_init with Some a when Array.exists (( <> ) 0) a -> unsup "table %s: written, with a nonzero initial value (the page starts zeroed)" t.t_name | _ -> ());
        Hashtbl.replace e.tables t.t_id (`Page !page);
        page := !page + t.t_len)
      else (
        Hashtbl.replace e.tables t.t_id (`Const !twords);
        let init = match t.t_init with Some a -> Array.to_list a | None -> List.init t.t_len (fun _ -> 0) in
        tdata := (!twords, List.map k16 init) :: !tdata;
        twords := !twords + t.t_len))
    pr.tables;
  declare_conds e pr ~owned:(Hashtbl.mem owned);
  e.spill_base <- !page;
  (let n = List.length e.lconds and lows = List.length (List.filter (fun (c : Lay.cond) -> c.low) e.lconds) in
   let names () = String.concat ", " (List.map (fun (c : cond) -> Printf.sprintf "cond %d (%s)" c.k (match c.mode with Plain -> "plain" | Held t -> Printf.sprintf "held %d" t | Count -> "count" | Count_to n -> Printf.sprintf "count to %d" n)) pr.conds) in
   if n > Js_asic.Cond.chip.entries then unsup "condition entries %d > %d (the nets' copies included): %s" n Js_asic.Cond.chip.entries (names ());
   if lows > Js_asic.Cond.chip.cnt_entries then unsup "condition entries with a counter or a net %d > %d: %s" lows Js_asic.Cond.chip.cnt_entries (names ()));
  (* the code *)
  List.iter (fun t -> List.iteri (fun i (b : block) -> match b.body with Abort (`Port p) :: _ when i > 0 -> Hashtbl.replace e.heads b.name p | _ -> ()) t.blocks) pr.transactions;
  let entries = ref [] in
  List.iter
    (fun t ->
      entries := t.tr_name :: !entries;
      e.driven <- [];
      List.iter
        (fun b ->
          iter_stmts
            (function
              | Put (p, Word { drive = true; _ }, _) | Put (p, Seg { level = `Low | `High; _ }, _) -> e.driven <- p.p_id :: e.driven
              | _ -> ())
            b.body)
        t.blocks;
      label e ("tr:" ^ t.tr_name);
      List.iteri
        (fun i b ->
          label e b.name;
          let b = match b.body with Abort (`Port p) :: rest when Hashtbl.mem e.heads b.name -> abort_port e p; label e (b.name ^ "~a"); { b with body = rest } | _ -> b in
          let pre = if i = 0 then List.length (Core.Load.prefix b) else 0 in
          List.iteri
            (fun j s ->
              e.at_load <- j < pre;
              (try stmt e s with Unsupported m -> unsup "%s.%s statement %d (%s): %s" t.tr_name b.name (j + 1) (stmt_kind s) m);
              e.at_load <- false)
            b.body;
          if i = List.length t.blocks - 1 && not (ends_flow b.body) then emit e B.Done)
        t.blocks)
    pr.transactions;
  page := !page + e.spill_max;
  (* drop a JMP to a label right after it; then resolve *)
  let rec peep = function
    | (J (f, t, _) as j) :: rest -> (
        let rec next_labels = function L x :: r -> x :: next_labels r | _ -> [] in
        match f 0 with B.Jmp _ when List.mem t (next_labels rest) -> peep rest | _ -> j :: peep rest)
    | x :: rest -> x :: peep rest
    | [] -> []
  in
  (* jump threading: a jump to a label whose first op is a JMP goes to that
     JMP's target (the nested Ifs' JMP chains); then code after an
     unconditional JMP, DONE or FAIL up to the next label is dropped (it
     cannot run) *)
  let is_jmp f = match f 0 with B.Jmp _ -> true | _ -> false in
  let thread l =
    let a = Array.of_list l in
    let at = Hashtbl.create 64 in
    Array.iteri (fun i x -> match x with L x -> Hashtbl.replace at x i | _ -> ()) a;
    let rec first i = if i >= Array.length a then None else match a.(i) with L _ -> first (i + 1) | x -> Some x in
    let rec final seen x =
      match Option.bind (Hashtbl.find_opt at x) first with
      | Some (J (f, y, _)) when is_jmp f && not (List.mem y seen) -> final (y :: seen) y
      | _ -> x
    in
    List.map (function J (f, x, m) -> J (f, final [ x ] x, m) | i -> i) l
  in
  let rec dead = function
    | (I ((B.Done | B.Fail _), _) as x) :: rest -> x :: dead (skip rest)
    | (J (f, _, _) as x) :: rest when is_jmp f -> x :: dead (skip rest)
    | x :: rest -> x :: dead rest
    | [] -> []
  and skip = function L _ :: _ as l -> l | _ :: rest -> skip rest | [] -> [] in
  let l = peep (dead (thread (peep (List.rev e.out)))) in
  let l = if share then peep (dead (thread (share_code ~hot:(fun x -> List.mem x !hot_blocks) (peep (dead (thread (merge_blocks l))))))) else l in
  let labels = Hashtbl.create 64 and lab_ids = Hashtbl.create 64 in
  let pc = ref 0 in
  List.iter (function L x -> Hashtbl.replace labels x !pc; if not (Hashtbl.mem lab_ids x) then Hashtbl.replace lab_ids x (Hashtbl.length lab_ids + 1) | _ -> incr pc) l;
  let tgt x = match Hashtbl.find_opt labels x with Some a -> a | None -> unsup "label %s" x in
  let lid x = match Hashtbl.find_opt lab_ids x with Some a -> a | None -> unsup "label %s" x in
  let ops = List.filter_map (function I (o, _) -> Some o | J (f, x, _) -> Some (f (tgt x)) | L _ -> None) l in
  let meta = List.filter_map (function I (_, m) | J (_, _, m) -> Some m | L _ -> None) l in
  List.iter (fun o -> match B.encode_a o with _ -> () | exception Invalid_argument m -> unsup "%s does not encode: %s" (B.show o) m) ops;
  (* the same code with label targets, as Barrel_code has it *)
  let code = List.map (function I (o, _) -> C.Op o | J (f, x, _) -> C.Op (f (lid x)) | L x -> C.Lab (lid x)) l in
  let homes =
    List.filter_map
      (fun r ->
        let base, k = Host.word r.r_name in
        match pl.reg_id base with
        | None -> None
        | Some id -> Some ((id, k), match Hashtbl.find e.home r.r_id with `R k -> Lay.Reg k | `M o -> Lay.Page o))
      pr.regs
  in
  let lconds = List.rev e.lconds in
  let layout =
    { Lay.empty with
      homes;
      chans = lay_chans;
      depths = List.map2 (fun id c -> (id, c.depth)) lay_chans chans;
      ports = List.map (fun (p, _) -> ([ pl.port p ], [], None)) pr.pins;
      tables = List.rev !tdata;
      nets = List.rev e.netl;
      follow = e.follow;
      conds = lconds;
      flags = Hashtbl.length e.flags;
      co = e.co;
      boot = List.map (fun (p, (m, x)) -> (p, m, x)) e.boot;
      pneeds = List.sort compare (List.map (fun (p, (m, x)) -> (p, m, x)) e.pneeds) }
  in
  let result =
    { L.code; unopt = code; persist = 0; origin = []; attr = []; timed_ops = []; entries = List.rev_map (fun n -> (n, lid ("tr:" ^ n))) !entries; xfers = [];
      ports = List.length pr.pins; nets = List.length e.netl; clocks = List.length e.co; watches = List.length lconds;
      lows = List.length (List.filter (fun (c : Lay.cond) -> c.low) lconds); sflags = Hashtbl.length e.flags; ons = max_on; page = !page; tables = !twords;
      polys = e.polys; promoted = !promoted; issues = []; layout }
  in
  let homes_s = List.map (fun r -> (r.r_name, match Hashtbl.find e.home r.r_id with `R k -> Printf.sprintf "r%d" k | `M o -> Printf.sprintf "[%d]" o)) pr.regs in
  let blocks = List.concat_map (fun t -> ("tr:" ^ t.tr_name) :: List.map (fun b -> b.name) t.blocks) pr.transactions in
  let stretch = ref [] in
  all_stmts pr (function Config (p, { timing = Clock_out { stretch = st; _ }; _ }) -> let k = pl.port p in if not (List.mem_assoc k !stretch) then stretch := (k, st) :: !stretch | _ -> ());
  { ops = Array.of_list ops; meta = Array.of_list meta; entries = List.rev_map (fun n -> (n, tgt ("tr:" ^ n))) !entries; homes = homes_s; result;
    labels = List.filter_map (fun x -> Option.map (fun a -> (x, a)) (Hashtbl.find_opt labels x)) blocks;
    pins = List.map (fun ((p : pin), _) -> (p.p_name, pl.port p)) pr.pins;
    chan_ix = List.map (fun c -> (c.c_name, Hashtbl.find e.chans c.c_id)) chans;
    cents = List.sort compare (Hashtbl.fold (fun k j a -> (k, j) :: a) e.centry []);
    flag_ix = List.filter_map (fun r -> Option.map (fun j -> (r.r_name, j)) (Hashtbl.find_opt e.flags r.r_id)) pr.regs;
    table_at = List.map (fun (t : table) -> (t.t_name, Hashtbl.find e.tables t.t_id)) pr.tables;
    stretch = List.rev !stretch;
    pbounds =
      List.filter_map
        (fun r -> if r.r_kind = `Param && r.r_width < 16 then Some ((match Hashtbl.find e.home r.r_id with `R k -> k | `M o -> 1000 + o), (0, (1 lsl r.r_width) - 1)) else None)
        pr.regs }

let count_stmts (pr : process) =
  let n = ref 0 in
  all_stmts pr (fun _ -> incr n);
  !n
