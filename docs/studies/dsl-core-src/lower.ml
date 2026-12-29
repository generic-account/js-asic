(* The core (core.ml) into ISA A (hw/src/bisa.ml): one fixed op pattern
   per statement, no pattern recognition across statements. What is left
   is ordinary compiler work: expression trees into ops with two temps
   (r0, r1), the most used vars in r2..r7 (the rest in the data page),
   labels, and dropping a JMP to the next block. Each op carries [meta]
   for the schedule check (ctime.ml): what a port op does on its port's
   timeline. *)
open Core
module B = Js_asic.Bisa
module Tp = Js_asic.Tport

type pinfo = { p : int; p_top : int; (* cycles a bit at top speed *) sample : int; ours_clock : bool; pause : bool }

type meta =
  | Mnone
  | Mcfg of int * pinfo (* the first PCFG of a Config: the port's new timing *)
  | Mword of { n : int; read : bool; rep : bool; last : bool }
  | Mseg of int (* cycles; 0 = held until the next item (DRV) *)
  | Mwait_ext (* a WAIT / CIN whose event comes from outside (a pin, a cond entry, a channel) *)

type ins = I of B.op * meta | L of string | J of (int -> B.op) * string * meta (* a jump to a label *)

exception Unsupported of string

let unsup fmt = Printf.ksprintf (fun s -> raise (Unsupported s)) fmt

type env = {
  home : (int, [ `R of int | `M of int ]) Hashtbl.t; (* reg id -> register or page word *)
  ports : (int, int) Hashtbl.t; (* pin id -> chip port *)
  coders : (int, coder) Hashtbl.t; (* pin id -> its coder at this point (for msb, the read size) *)
  mutable out : ins list;
  mutable fresh : int;
  polys : (int * int * bool, int) Hashtbl.t; (* the chip CRC table *)
  mutable checked : int list; (* pins with a readback / arbitration item: Abort also clears their flags *)
  mutable cache : (int * int) option; (* (page word, register): the register holds that var (until a label or a write) *)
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

let port e (p : pin) = match Hashtbl.find_opt e.ports p.p_id with Some k -> k | None -> unsup "pin %s not placed" p.p_name
let home e (r : reg) = Hashtbl.find e.home r.r_id

let src e = function
  | Fired c -> B.src_fired c.k
  | Level c -> B.src_level c.k
  | Taken p -> B.src_port (port e p) 0
  | Result p -> B.src_port (port e p) 1
  | Flag p -> B.src_port (port e p) 2
  | Data ch -> B.src_chan ch.c_id 0
  | Room ch -> B.src_chan ch.c_id 1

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
let neg_cc = function B.Z -> B.NZ | NZ -> Z | C -> NC | NC -> C | N -> NP | NP -> N | P -> NP | Always -> Always

(* a register holding e's value: a var in a register as is, else e worked out into [tmp] *)
let rec opnd e tmp (x : expr) =
  match x with
  | R r -> (match home e r with `R k -> k | `M off when e.cache = Some (off, tmp) -> tmp | `M off -> emit e (B.Ld { rd = tmp; off }); tmp)
  | _ -> into e tmp x; tmp

and into e d (x : expr) =
  let other = if d = 0 then 1 else 0 in
  match x with
  | K n -> emit e (B.Ldi { rd = d; imm = n land 0xFFFF })
  | R r -> (match home e r with `R k -> if k <> d then emit e (B.Alu { f = MOV; rd = d; ra = k; b = R k; aux = 0 }) | `M off when e.cache = Some (off, d) -> () | `M off -> emit e (B.Ld { rd = d; off }))
  | Pin p -> emit e (B.Rdp { rd = d; p = port e p })
  | Ev ev -> emit e (B.Evt { rd = d; src = src e ev })
  | Par a -> let ra = opnd e d a in emit e (B.Alu { f = PAR; rd = d; ra; b = R ra; aux = 0 })
  | Rev (a, n) -> let ra = opnd e d a in emit e (B.Alu { f = BREV; rd = d; ra; b = I (n - 1); aux = n - 1 })
  | Ext (a, lsb, len) ->
      let ra = opnd e d a in
      if lsb + len >= 16 then emit e (B.Alu { f = SHR; rd = d; ra; b = I lsb; aux = 0 })
      else let aux = lsb lor ((len - 1) lsl 4) in emit e (B.Alu { f = EXT; rd = d; ra; b = I aux; aux })
  | Idx (t, i) -> let ri = opnd e d i in emit e (B.Ldx { rd = d; ra = ri; off = 512 + (t.t_id * 64) })
  | Op ((Eq | Ne | Ltu | Geu) as f, a, b) ->
      cmp e d a b;
      emit e (B.Alu { f = SET; rd = d; ra = 0; b = I (cc_code (cc_of f)); aux = cc_code (cc_of f) })
  | Op (f, a, K n) when n >= 0 && n < 0x10000 ->
      let ra = opnd e d a in
      emit e (B.Alu { f = alu_of f; rd = d; ra; b = I n; aux = 0 })
  | Op (f, a, b) when need a >= need b ->
      let ra = opnd e d a in
      if need b > 1 then unsup "an expression needing more than 2 temps";
      let rb = opnd e (if ra = d then other else d) b in
      emit e (B.Alu { f = alu_of f; rd = d; ra; b = R rb; aux = 0 })
  | Op (f, a, b) ->
      let rb = opnd e d b in
      if need a > 1 then unsup "an expression needing more than 2 temps";
      let ra = opnd e (if rb = d then other else d) a in
      emit e (B.Alu { f = alu_of f; rd = d; ra; b = R rb; aux = 0 })

(* temps an expression needs (Sethi-Ullman, a var in a register: 0) *)
and need = function
  | K _ | Pin _ | Ev _ -> 1
  | R _ -> 0
  | Ext (a, _, _) | Par a | Rev (a, _) | Idx (_, a) -> max 1 (need a)
  | Op (_, a, K _) -> max 1 (need a)
  | Op (_, a, b) -> let x = need a and y = need b in if x = y then max 1 (x + 1) else max 1 (max x y)

and cc_code = function B.Always -> 0 | Z -> 1 | NZ -> 2 | C -> 3 | NC -> 4 | N -> 5 | P -> 6 | NP -> 7

and cmp e d a b =
  match b with
  | K n -> let ra = opnd e d a in emit e (B.Alu { f = CMP; rd = 0; ra; b = I n; aux = 0 })
  | _ ->
      let other = if d = 0 then 1 else 0 in
      let ra = opnd e d a in
      let rb = opnd e (if ra = d then other else d) b in
      emit e (B.Alu { f = CMP; rd = 0; ra; b = R rb; aux = 0 })

(* a branch to [l] when c is false *)
let branch_false e (c : expr) l =
  match c with
  | Op (((Eq | Ne | Ltu) as f), a, K n) when n >= 0 && n < 256 ->
      let ra = opnd e 0 a in
      let kind = match f with Eq -> B.Bne | Ne -> Beq | _ -> Bltu in
      (match f with
      | Ltu -> (* false: a >= n *) emit e (B.Alu { f = CMP; rd = 0; ra; b = I n; aux = 0 }); jump e (fun t -> B.B { cc = NC; target = t }) l
      | _ -> jump e (fun t -> B.Bi { kind; ra; imm = n; target = t }) l)
  | Op (((Eq | Ne | Ltu | Geu) as f), a, b) -> cmp e 0 a b; jump e (fun t -> B.B { cc = neg_cc (cc_of f); target = t }) l
  | _ ->
      let r = opnd e 0 c in
      jump e (fun t -> B.Bi { kind = Beq; ra = r; imm = 0; target = t }) l

(* a branch to [l] when c is true *)
let branch_true e (c : expr) l =
  match c with
  | Op (((Eq | Ne | Ltu) as f), a, K n) when n >= 0 && n < 256 ->
      let ra = opnd e 0 a in
      let kind = match f with Eq -> B.Beq | Ne -> Bne | _ -> Bltu in
      jump e (fun t -> B.Bi { kind; ra; imm = n; target = t }) l
  | Op (((Eq | Ne | Ltu | Geu) as f), a, b) -> cmp e 0 a b; jump e (fun t -> B.B { cc = cc_of f; target = t }) l
  | _ ->
      let r = opnd e 0 c in
      jump e (fun t -> B.Bi { kind = Bne; ra = r; imm = 0; target = t }) l

(* ---- ports ---- *)

let tinfo_of k (c : coder) =
  let cv = function K n -> n | _ -> 16 (* a run-time rate: its least *) in
  match c.timing with
  | Rate { a; b } -> { p = k; p_top = cv a + cv b; sample = cv a; ours_clock = false; pause = false }
  | Clock_in { min_period; _ } -> { p = k; p_top = min_period; sample = min_period / 2; ours_clock = false; pause = false }
  | Clock_out { a; b; pause; _ } -> { p = k; p_top = a + b; sample = a; ours_clock = true; pause = pause <> None }

let bit b c = if c then 1 lsl b else 0

let config e (pn : pin) (c : coder) =
  let k = port e pn in
  Hashtbl.replace e.coders pn.p_id c;
  let mode =
    bit Tp.m_idle_lvl (c.idle <> Low) lor bit Tp.m_idle_drv (c.idle <> Released) lor bit Tp.m_od c.od
    lor bit Tp.m_manch (c.code = Manchester)
    lor (match c.timing with Clock_in { sample; _ } -> bit Tp.m_ck true lor bit Tp.m_erise (sample <> Fall) lor bit Tp.m_efall (sample <> Rise) | _ -> 0)
    lor (match c.start_on with Some ed -> bit Tp.m_es true lor bit Tp.m_erise (ed <> Fall) lor bit Tp.m_efall (ed <> Rise) | None -> 0)
    lor bit Tp.m_rsy (c.resync <> None) lor bit Tp.m_hs c.hunt
  in
  let m = Mcfg (k, tinfo_of k c) in
  let pcfgi ?(m = Mnone) reg sub v =
    if reg = 3 && sub >= 4 then (emit e (B.Ldi { rd = 0; imm = v }); emit e ~m (B.Pcfg { p = k; reg; sub; b = R 0 }))
    else emit e ~m (B.Pcfg { p = k; reg; sub; b = I v })
  in
  pcfgi ~m 0 0 mode;
  (match c.timing with
  | Rate { a; b } ->
      List.iter
        (fun (reg, x) ->
          match x with
          | K n -> pcfgi reg 0 n
          | x -> let r = opnd e 0 x in emit e (B.Pcfg { p = k; reg; sub = 0; b = R r }))
        [ (1, a); (2, b) ]
  | Clock_in { hold; _ } -> pcfgi 1 0 hold
  | Clock_out { a; b; cpol; cpha; od_clock; _ } ->
      pcfgi 1 0 a; pcfgi 2 0 b;
      pcfgi 3 Tp.x_ck (1 lor bit 1 cpol lor bit 2 cpha lor bit 3 od_clock));
  (match c.read_from with Some q -> pcfgi 3 Tp.x_rnet (1 lor ((port e q land 3) lsl 1)) | None -> ());
  (match c.code with
  | Table name ->
      let t = match name with "nrzi" -> Tp.Code.nrzi | "manchester" -> Tp.Code.manchester | _ -> unsup "code table %s" name in
      List.iter (fun (x, v) -> pcfgi 3 x v) (Tp.Code.regs t)
  | Nrz | Manchester -> ());
  (match c.stuff with Some _ -> unsup "coder.stuff: not on this package (r4-usbfs F2)" | None -> ());
  match c.until with Some _ -> unsup "coder.until: not on this package (r4-usbfs F2)" | None -> ()

let msb_of e (pn : pin) = match Hashtbl.find_opt e.coders pn.p_id with Some c -> c.msb | None -> false

let put e (pn : pin) (it : item) (at : reg option) =
  let k = port e pn in
  (match at with
  | Some t -> let r = opnd e 1 (R t) in emit e (B.Sett { ra = r }); emit e (B.At { p = k })
  | None -> ());
  match it with
  | Word { v; n; drive; read; check; rep; last } ->
      let r = match v with K 0 when not drive -> 0 | _ -> opnd e 0 v in
      let f = { B.no_flags with tx = drive; keep = read; last; rep; mon = check = `Mon; arb = check = `Arb } in
      let cnt, nb = match n with K n -> (B.N n, n) | x -> (B.Nr (opnd e 1 x), 1 (* the schedule check takes the shortest *)) in
      emit e ~m:(Mword { n = nb; read; rep; last }) (B.Out { p = k; r; n = cnt; f; msb = msb_of e pn })
  | Seg { level; len = K 0 } -> emit e ~m:(Mseg 0) (B.Drv { p = k; level = (match level with Low -> 0 | High -> 1 | Released -> 2) })
  | Seg { level; len } ->
      let c = match len with K n -> n | _ -> 1 in
      let r = opnd e 0 len in
      let f = { B.no_flags with seg = true; keep = level <> Low; tx = level <> Released } in
      emit e ~m:(Mseg c) (B.Out { p = k; r; n = N 1; f; msb = false })

(* ---- events ---- *)

let external_ev = function Fired _ | Level _ | Data _ | Room _ -> true | Taken _ | Result _ | Flag _ -> false

let set_deadline e = function
  | At_t r -> let x = opnd e 1 (R r) in emit e (B.Sett { ra = x })
  | Within d -> emit e (B.Addt { b = I d; base = 1 })

let wait e evs dl =
  let m evs = if List.exists (fun (ev, _) -> external_ev ev) evs then Mwait_ext else Mnone in
  let srcs = List.map (fun (ev, l) -> (src e ev, l)) evs in
  let srcs = match dl with Some (t, l) -> set_deadline e t; srcs @ [ (B.src_t, if l = "" then None else Some l) ] | None -> srcs in
  let mm = m evs in
  match srcs with
  | [ (s, None) ] -> emit e ~m:mm (B.Wait { src0 = s; src1 = B.src_none; target = 0 })
  | [ (s, Some l) ] -> emit e ~m:mm (B.Wait { src0 = s; src1 = B.src_none; target = 0 }); jump e (fun t -> B.Jmp { target = t }) l
  | [ (s0, None); (s1, Some l) ] -> jump e ~m:mm (fun t -> B.Wait { src0 = s0; src1 = s1; target = t }) l
  | [ (s0, Some l0); (s1, Some l1) ] ->
      jump e ~m:mm (fun t -> B.Wait { src0 = s0; src1 = s1; target = t }) l1;
      jump e (fun t -> B.Jmp { target = t }) l0
  | _ ->
      (* more than two sources: poll them (EVT) in order; at most one goes on *)
      let top = gensym e "poll" and go = gensym e "go" in
      label e top;
      List.iter
        (fun (s, l) ->
          emit e (B.Evt { rd = 0; src = s });
          jump e ~m:mm (fun t -> B.Bi { kind = Bne; ra = 0; imm = 0; target = t }) (match l with Some l -> l | None -> go))
        srcs;
      jump e (fun t -> B.Jmp { target = t }) top;
      label e go

(* ---- statements ---- *)

let crc_poly e (c : crc) =
  let key = (c.width, c.poly, c.lsb) in
  match Hashtbl.find_opt e.polys key with
  | Some i -> i
  | None ->
      let i = Hashtbl.length e.polys in
      if i >= 4 then unsup "more than 4 CRC polynomials";
      Hashtbl.add e.polys key i;
      i

let ends_flow l = match List.rev l with (Goto _ | End _) :: _ -> true | _ -> false

let rec stmt e (s : stmt) =
  match s with
  | Set ({ r_kind = `Soft j; _ }, x) ->
      (* SFLG: set mask | clear mask << 8, from the value's bit 0 *)
      let v = opnd e 0 x in
      emit e (B.Alu { f = AND; rd = 0; ra = v; b = I 1; aux = 0 });
      emit e (B.Alu { f = SHL; rd = 1; ra = 0; b = I j; aux = 0 });
      emit e (B.Alu { f = XOR; rd = 0; ra = 0; b = I 1; aux = 0 });
      emit e (B.Alu { f = SHL; rd = 0; ra = 0; b = I (8 + j); aux = 0 });
      emit e (B.Alu { f = OR; rd = 0; ra = 0; b = R 1; aux = 0 });
      emit e (B.Pcfg { p = B.cond_port 0; reg = B.ca_sflg; sub = 0; b = R 0 })
  | Set (r, x) -> (
      match home e r with
      | `R k when (match x with Op (_, _, b) -> not (reads r b) | _ -> true) -> into e k x
      | `R k -> into e 0 x; emit e (B.Alu { f = MOV; rd = k; ra = 0; b = R 0; aux = 0 })
      | `M off -> into e 0 x; emit e (B.St { rd = 0; off }))
  | Store (t, i, v) ->
      let rv = opnd e 0 v in
      let ri = opnd e 1 i in
      emit e (B.Stx { rd = rv; ra = ri; off = 512 + (t.t_id * 64) })
  | Crc (st, c, x, n) -> (
      let poly = crc_poly e c in
      let rb = opnd e 1 x in
      match home e st with
      | `R k -> emit e (B.Crc { rd = k; rb; n; lsb = c.lsb; hi = false; poly; wide = false })
      | `M off -> emit e (B.Ld { rd = 0; off }); emit e (B.Crc { rd = 0; rb; n; lsb = c.lsb; hi = false; poly; wide = false }); emit e (B.St { rd = 0; off }))
  | If (c, [ Goto l ], b) -> branch_true e c l; List.iter (stmt e) b
  | If (c, a, [ Goto l ]) -> branch_false e c l; List.iter (stmt e) a
  | If (c, a, b) ->
      let le = gensym e "else" and lend = gensym e "fi" in
      branch_false e c (if b = [] then lend else le);
      List.iter (stmt e) a;
      if b <> [] then (
        if not (ends_flow a) then jump e (fun t -> B.Jmp { target = t }) lend;
        label e le;
        List.iter (stmt e) b);
      label e lend
  | Goto l -> jump e (fun t -> B.Jmp { target = t }) l
  | Config (p, c) -> config e p c
  | Put (p, it, at) -> put e p it at
  | Get (p, r, n) -> (
      let k = port e p in
      let al = if msb_of e p then B.Msb else B.Lsb in
      match home e r with
      | `R d -> emit e (B.In { r = d; p = k; n = N n; al })
      | `M off -> emit e (B.In { r = 0; p = k; n = N n; al }); emit e (B.St { rd = 0; off }))
  | Abort (`Port p) -> emit e (B.Pabort { p = port e p }); if List.mem p.p_id e.checked then emit e (B.Pstat { r = 0; p = port e p })
  | Abort (`Cond c) -> emit e (B.Pcfg { p = B.cond_port 0; reg = B.ca_clr; sub = 0; b = I (1 lsl c.k) })
  | Wait (evs, dl) -> wait e evs dl
  | On [] -> emit e (B.Off { mask = 0xF })
  | On hs -> List.iteri (fun i (ev, l) -> jump e (fun t -> B.On { entry = i; src = src e ev; target = t }) l) hs
  | Push (ch, x) -> let r = opnd e 0 x in emit e (B.Push { ch = ch.c_id; rd = r; pair = false })
  | Pop (ch, r) -> (
      match home e r with
      | `R d -> emit e ~m:Mwait_ext (B.Pop { rd = d; ch = ch.c_id; pair = false; nowait = false })
      | `M off -> emit e ~m:Mwait_ext (B.Pop { rd = 0; ch = ch.c_id; pair = false; nowait = false }); emit e (B.St { rd = 0; off }))
  | Stamp (r, what) -> (
      let o d = match what with `Rise c -> emit e ~m:Mwait_ext (B.Cin { r = d; k = c.k; cnt = false }) | `Now -> emit e (B.Time { rd = d }) in
      match home e r with
      | `R d -> o d
      | `M off -> o 0; emit e (B.St { rd = 0; off }))
  | End None -> emit e B.Done
  | End (Some x) -> emit e (B.Fail { e = x })

(* ---- a process ---- *)

let rec uses acc = function
  | Set (r, x) -> ex (bump acc r) x
  | Store (_, i, v) -> ex (ex acc i) v
  | Crc (r, _, x, _) -> ex (bump (bump acc r) r) x
  | If (c, a, b) -> List.fold_left uses (List.fold_left uses (ex acc c) a) b
  | Put (_, Word { v; n; _ }, t) -> ex (ex (match t with Some r -> bump acc r | None -> acc) v) n
  | Put (_, Seg { len; _ }, t) -> ex (match t with Some r -> bump acc r | None -> acc) len
  | Get (_, r, _) | Pop (_, r) | Stamp (r, _) -> bump acc r
  | Push (_, x) -> ex acc x
  | Wait (_, Some (At_t r, _)) -> bump acc r
  | Config (_, { timing = Rate { a; b }; _ }) -> ex (ex acc a) b
  | _ -> acc

and bump acc r = (r, 1) :: acc
and ex acc = function
  | R r -> bump acc r
  | K _ | Pin _ | Ev _ -> acc
  | Op (_, a, b) -> ex (ex acc a) b
  | Ext (a, _, _) | Par a | Rev (a, _) | Idx (_, a) -> ex acc a

type program = { ops : B.op array; meta : meta array; entries : (string * int) list; labels : (string, int) Hashtbl.t; homes : (string * string) list }

let lower ?(nregs = 6) (pr : process) =
  let counts = Hashtbl.create 16 in
  List.iter
    (fun t ->
      List.iter
        (fun b ->
          (* a block that loops on itself counts 16 times (the usual loop weight) *)
          let rec self = function Goto l -> l = b.name | If (_, x, y) -> List.exists self x || List.exists self y | _ -> false in
          let w = if List.exists self b.body then 16 else 1 in
          List.iter (fun (r, n) -> Hashtbl.replace counts r.r_id ((try Hashtbl.find counts r.r_id with Not_found -> 0) + (w * n))) (List.fold_left uses [] b.body))
        t.blocks)
    pr.transactions;
  let vars = List.filter (fun r -> r.r_kind = `Var) pr.regs in
  let sorted = List.stable_sort (fun a b -> compare (try Hashtbl.find counts b.r_id with Not_found -> 0) (try Hashtbl.find counts a.r_id with Not_found -> 0)) vars in
  let e = { home = Hashtbl.create 16; ports = Hashtbl.create 8; coders = Hashtbl.create 8; out = []; fresh = 0; polys = Hashtbl.create 4; checked = []; cache = None } in
  let rec chk = function
    | Put (p, Word { check = `Arb | `Mon; _ }, _) -> e.checked <- p.p_id :: e.checked
    | If (_, a, b) -> List.iter chk a; List.iter chk b
    | _ -> ()
  in
  List.iter (fun t -> List.iter (fun b -> List.iter chk b.body) t.blocks) pr.transactions;
  List.iteri (fun i r -> Hashtbl.replace e.home r.r_id (if i < nregs then `R (2 + i) else `M i)) sorted;
  List.iteri (fun i r -> if r.r_kind <> `Var then Hashtbl.replace e.home r.r_id (`M (100 + i))) pr.regs;
  List.iter (fun (p, _, k) -> Hashtbl.replace e.ports p.p_id k) pr.pins;
  let entries = ref [] in
  List.iter
    (fun t ->
      entries := t.tr_name :: !entries;
      label e ("tr:" ^ t.tr_name);
      (* a block that does not jump falls through to the next; the last ends the transaction *)
      List.iteri
        (fun i b ->
          label e b.name;
          List.iter (stmt e) b.body;
          if i = List.length t.blocks - 1 && not (ends_flow b.body) then emit e B.Done)
        t.blocks)
    pr.transactions;
  (* drop a JMP to the label right after it; then resolve *)
  let l = List.rev e.out in
  let rec peep = function
    | (J (_, t, _) as j) :: rest -> (
        let rec next_labels = function L x :: r -> x :: next_labels r | _ -> [] in
        match j with
        | J (f, _, _) when (match f 0 with B.Jmp _ -> true | _ -> false) && List.mem t (next_labels rest) -> peep rest
        | _ -> j :: peep rest)
    | x :: rest -> x :: peep rest
    | [] -> []
  in
  let l = peep l in
  let labels = Hashtbl.create 64 in
  let pc = ref 0 in
  List.iter (function L x -> Hashtbl.replace labels x !pc | _ -> incr pc) l;
  let tgt x = match Hashtbl.find_opt labels x with Some a -> a | None -> unsup "label %s" x in
  let ops = List.filter_map (function I (o, _) -> Some o | J (f, x, _) -> Some (f (tgt x)) | L _ -> None) l in
  let meta = List.filter_map (function I (_, m) | J (_, _, m) -> Some m | L _ -> None) l in
  List.iter (fun o -> ignore (B.encode_a o)) ops;
  let homes = List.map (fun r -> (r.r_name, match Hashtbl.find e.home r.r_id with `R k -> Printf.sprintf "r%d" k | `M o -> Printf.sprintf "[%d]" o)) pr.regs in
  { ops = Array.of_list ops; meta = Array.of_list meta; entries = List.rev_map (fun n -> (n, tgt ("tr:" ^ n))) !entries; labels; homes }
