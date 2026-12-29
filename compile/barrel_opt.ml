(* Machine-level clean-up of a lowered barrel program (Barrel_code.ins):
   global value tracking with copy propagation, then dead-op removal.

   - Values: a forward dataflow over the blocks gives, before each op, the
     value each register holds and each data-page word holds, as terms
     (constants, page words, ALU ops of terms, opaque results). An op's
     register read is renamed to the oldest register holding the same
     value; a load of a known word, a recomputed ALU result, an LDI of a
     constant some register holds or a MOV all leave their destination
     unread and so dead. A store of the value a word already holds goes, and
   so does a load or LDI of the value its register already holds.
   - Dead ops: backward liveness of r0..r7 and the four flags (each flag on
     its own: AND keeps C); a pure op (ALU, LDI, LD, LDX, CRC) whose
     register and flags are all dead goes.

   Conservative edges: a CALL forgets every value; a CALL's live-in is its
   callee's summary and what is live after it, a RET's live-out the ops
   after every CALL (one CALL level; [liveness]); DONE or FAIL leaves the
   persistent registers live; an ~on target's live-in is
   live after every op its ON may be armed after (the jump can cut any
   op; [armed_after]: ON arms, OFF and the fire disarm); entries, CALL and ~on
   targets start with nothing known.

   Last, a CMP with an 8-bit immediate and the Z / NZ / C branch after it
   become one compare-and-branch ([fuse_cmp_branch]).

   Only ops go, none are added, so every path costs at most what the
   timing trace (recorded while lowering) says. *)
module B = Js_asic.Bisa
module C = Barrel_code

(* ---------------- Effects, as bit sets ---------------- *)

(* bits 0..7: r0..r7; 8 Z, 9 C, 10 N, 11 P *)
let fz = 1 lsl 8
let fc = 1 lsl 9
let fn = 1 lsl 10
let fp = 1 lsl 11
let flags = fz lor fc lor fn lor fp
let all = 0xFF lor flags
let regs_of l = List.fold_left (fun s r -> s lor (1 lsl r)) 0 l

let cc_flag (cc : B.cc) = match cc with Always -> 0 | Z | NZ -> fz | C | NC -> fc | N -> fn | P | NP -> fp

type eff = { use : int; def : int (* definite writes *); may : int (* possible writes *); pure : bool }

(* r4-size: [hunts p]: port p may hunt (mode hs, tport section 2). An RX
   word (keep, no tx, no seg) reads its data register only as the hunt's
   pattern (Bisa.effects), so on a port that never hunts it reads none *)
let eff ?(hunts = fun (_ : int) -> true) ~crc_wide (o : B.op) =
  let e = B.effects ~crc_wide o in
  let e =
    match o with
    | Out { p; r; n = N _; f; _ } when f.keep && (not f.tx) && (not f.seg) && not (hunts p) -> { e with r = List.filter (fun x -> x <> r) e.r }
    | _ -> e
  in
  let r = regs_of e.r and w = regs_of e.w in
  let fread =
    match o with
    | B { cc; _ } -> cc_flag cc
    | Alu { f = ADDC | SUBC; _ } -> fc
    | Alu { f = CMPC; _ } -> fz lor fc
    | Alu { f = SEL; aux; _ } -> if aux land 1 = 1 then fc else fz
    | Alu { f = SET; aux; _ } -> cc_flag (B.cc_of (aux land 7))
    | _ -> 0
  in
  let fkill =
    match o with
    | Alu { f = ADD | ADDC | SUB | SUBC | CMP | CMPC | SHL | SHR; _ } -> fz lor fc lor fn
    | Alu { f = AND | OR | XOR | ANDN | MOV; _ } -> fz lor fn
    | _ -> 0
  in
  let fmay = if e.wf then flags else 0 in
  let pure = match o with Alu _ | Ldi _ | Ld _ | Ldx _ | Crc _ -> true | _ -> false in
  match o with
  | Call _ -> { use = all; def = 0; may = all; pure = false }
  | _ -> { use = r lor fread; def = w lor fkill; may = w lor fmay; pure }

(* ---------------- The program as an array ---------------- *)

type prog = {
  ops : B.op array;
  alive : bool array;
  lab_at : (int, int) Hashtbl.t; (* label -> index of the op at or after it *)
  labs : int list array; (* labels placed just before op i (i = n: at the end) *)
}

let of_ins (l : C.ins list) =
  let ops = Array.of_list (C.ops_of l) in
  let n = Array.length ops in
  let labs = Array.make (n + 1) [] in
  let lab_at = Hashtbl.create 64 in
  let k = ref 0 in
  List.iter
    (function
      | C.Lab x ->
          Hashtbl.replace lab_at x !k;
          labs.(!k) <- labs.(!k) @ [ x ]
      | C.Op _ -> incr k)
    l;
  { ops; alive = Array.make n true; lab_at; labs }

let to_ins p =
  let out = ref [] in
  Array.iteri
    (fun i o ->
      List.iter (fun x -> out := C.Lab x :: !out) p.labs.(i);
      if p.alive.(i) then out := C.Op o :: !out)
    p.ops;
  List.iter (fun x -> out := C.Lab x :: !out) p.labs.(Array.length p.ops);
  List.rev !out

let target_ix p l = match Hashtbl.find_opt p.lab_at l with Some i -> i | None -> failwith "Barrel_opt: label not placed"

(* successors of op i in the flow (not CALL targets, not ~on targets) *)
let succs p i =
  (* i + 1 = n: off the end *)
  let next = [ i + 1 ] in
  match p.ops.(i) with
  | Jmp { target } | B { cc = Always; target } -> [ target_ix p target ]
  | B { target; _ } | Bi { target; _ } | Dbnz { target; _ } -> next @ [ target_ix p target ]
  | Wait { src1; target; _ } when src1 <> B.src_none -> next @ [ target_ix p target ]
  | Ret | Done | Fail _ -> []
  | _ -> next

let exits (o : B.op) = match o with Ret | Done | Fail _ -> true | _ -> false

(* ---------------- Liveness and dead ops ---------------- *)

(* r4-size: which ON ops may be armed after each op (a forward flow,
   bit j: the j-th ON op). ON k arms its op's bit (and disarms the other
   ON ops of entry k: one vector per entry); OFF mask disarms the entries
   in the mask; a fire of entry k jumps to its target with k disarmed (and
   the rest as at the cut op); a thread start disarms all (Barrel: the
   armed bits clear on start), so an entry, op 0, starts with none armed.
   A CALL's callee starts with the call's state; the op after a CALL gets
   the call's state and every RET's (one CALL level). None when there are
   more ON ops than bits. *)
let armed_after p =
  let n = Array.length p.ops in
  let ons = ref [] in
  Array.iteri (fun i o -> if p.alive.(i) then match o with B.On { entry; target; _ } -> ons := (i, entry, target_ix p target) :: !ons | _ -> ()) p.ops;
  let ons = Array.of_list (List.rev !ons) in
  let m = Array.length ons in
  if m > 60 then None
  else
    let bit_of = Hashtbl.create 8 in
    Array.iteri (fun j (i, _, _) -> Hashtbl.replace bit_of i j) ons;
    let of_entry k = Array.fold_left (fun (s, j) (_, e, _) -> ((if e = k then s lor (1 lsl j) else s), j + 1)) (0, 0) ons |> fst in
    let before = Array.make (n + 1) 0 and after = Array.make n 0 in
    let rets = ref 0 in
    let tf i s =
      match p.ops.(i) with
      | B.On { entry; _ } -> s land lnot (of_entry entry) lor (1 lsl Hashtbl.find bit_of i)
      | Off { mask } ->
          let c = ref s in
          for k = 0 to 3 do if mask land (1 lsl k) <> 0 then c := !c land lnot (of_entry k) done;
          !c
      | _ -> s
    in
    let changed = ref true in
    let add j s = if j < n && before.(j) lor s <> before.(j) then (before.(j) <- before.(j) lor s; changed := true) in
    while !changed do
      changed := false;
      for i = 0 to n - 1 do
        if p.alive.(i) then (
          (* a fall-through over a dead op keeps the state *)
          let s = tf i before.(i) in
          if s <> after.(i) then (after.(i) <- s; changed := true);
          (match p.ops.(i) with
          | Call { target } ->
              add (target_ix p target) before.(i);
              add (i + 1) (s lor !rets)
          | Ret -> if !rets lor s <> !rets then (rets := !rets lor s; changed := true)
          | _ -> List.iter (fun j -> add j s) (succs p i));
          (* a fire at the next issue, of each armed ON op *)
          Array.iteri (fun j (_, k, t) -> if s land (1 lsl j) <> 0 then add t (s land lnot (of_entry k))) ons)
        else add (i + 1) before.(i)
      done
    done;
    Some (ons, after)

(* [persist]: what outlives a transaction (DONE, FAIL): the promoted
   registers; a RET returns to code that may read anything *)
let liveness ?(persist = all) ~crc_wide p =
  let n = Array.length p.ops in
  (* the ports whose mode may have hs: a PCFG mode from a register, or
     an immediate with hs (the boot's first configuration is one of them) *)
  let hunting = Hashtbl.create 8 in
  Array.iter (function B.Pcfg { p; reg = 0; b = R _; _ } -> Hashtbl.replace hunting p () | Pcfg { p; reg = 0; b = I imm; _ } when imm land 0x1000 <> 0 -> Hashtbl.replace hunting p () | _ -> ()) p.ops;
  let effs = Array.map (eff ~hunts:(Hashtbl.mem hunting) ~crc_wide) p.ops in
  let on_targets = ref [] in
  Array.iteri (fun i o -> if p.alive.(i) then match o with B.On { target; _ } -> on_targets := target_ix p target :: !on_targets | _ -> ()) p.ops;
  let armed = armed_after p in
  (* r4-size: calls. A RET returns to the op after any CALL (one level);
     a CALL's live-in is its callee's summary (what the callee reads
     before writing on its way to a RET or out of it: the live-in of its
     target with a RET leaving nothing live) and what is live after its
     return. Sound when no RET is reached but through a CALL (checked:
     from op 0, the ~on targets and the labels no op names (the entries),
     a CALL stepped over);
     else, and without a CALL, a CALL reads everything and a RET leaves
     everything live. *)
  let ret_to = List.filter_map (fun i -> if p.alive.(i) then match p.ops.(i) with B.Call _ -> Some (i + 1) | _ -> None else None) (List.init n Fun.id) in
  let ret_outside =
    let seen = Array.make (n + 1) false and bad = ref false in
    let rec walk i =
      if i < n && not seen.(i) then (
        seen.(i) <- true;
        if not p.alive.(i) then walk (i + 1)
        else
          match p.ops.(i) with
          | Ret -> bad := true
          | Call _ -> walk (i + 1)
          | _ -> List.iter walk (succs p i))
    in
    (* the roots: op 0, the ~on targets, the labels no op names (the
       entries; a label an op names is reached from that op) *)
    let named = Hashtbl.create 64 in
    Array.iter (fun o -> match C.target o with Some l -> Hashtbl.replace named l () | None -> ()) p.ops;
    walk 0;
    List.iter walk !on_targets;
    Hashtbl.iter (fun l j -> if not (Hashtbl.mem named l) then walk j) p.lab_at;
    !bad
  in
  let summaries = ret_to <> [] && not ret_outside in
  let solve ~summary ~call_in =
    let lin = Array.make (n + 1) 0 and lout = Array.make n 0 in
    let h = ref 0 in
    let changed = ref true in
    (* falling off the end: everything live *)
    lin.(n) <- all;
    let rec live_in_at j = if j >= n then all else if p.alive.(j) then lin.(j) else live_in_at (j + 1) in
    while !changed do
      changed := false;
      for i = n - 1 downto 0 do
        if p.alive.(i) then (
          let o = p.ops.(i) in
          let out =
            (match o with
            | Ret -> if summary then 0 else if not summaries then all else List.fold_left (fun s j -> s lor live_in_at j) 0 ret_to
            | Done | Fail _ -> persist
            | _ -> 0)
            lor List.fold_left (fun s j -> s lor live_in_at j) 0 (succs p i)
            lor
            (match armed with
            | None -> !h
            | Some (ons, after) ->
                let a = after.(i) in
                let r = ref 0 in
                Array.iteri (fun j (_, _, t) -> if a land (1 lsl j) <> 0 then r := !r lor live_in_at t) ons;
                !r)
          in
          let e = effs.(i) in
          let inn =
            match o with
            | Call { target } when summaries -> out lor call_in (target_ix p target) live_in_at
            | _ -> e.use lor (out land lnot e.def)
          in
          if out <> lout.(i) || inn <> lin.(i) then (
            lout.(i) <- out;
            lin.(i) <- inn;
            changed := true))
      done;
      let h' = if armed = None then List.fold_left (fun s j -> s lor live_in_at j) 0 !on_targets else 0 in
      if h' <> !h then (
        h := h';
        changed := true)
    done;
    (lin, lout)
  in
  let lout =
    if not summaries then snd (solve ~summary:false ~call_in:(fun _ _ -> all))
    else
      (* the summaries (a RET: nothing), then the program with them *)
      let lin_s, _ = solve ~summary:true ~call_in:(fun t live_in_at -> live_in_at t) in
      let rec sum j = if j >= n then all else if p.alive.(j) then lin_s.(j) else sum (j + 1) in
      snd (solve ~summary:false ~call_in:(fun t _ -> sum t))
  in
  (effs, lout)

let dce ?persist ~crc_wide p =
  let removed = ref 0 in
  let again = ref true in
  while !again do
    again := false;
    let effs, lout = liveness ?persist ~crc_wide p in
    Array.iteri
      (fun i _ ->
        if p.alive.(i) && effs.(i).pure && effs.(i).may land lout.(i) = 0 then (
          p.alive.(i) <- false;
          incr removed;
          again := true))
      p.ops
  done;
  !removed

(* ---------------- Values ---------------- *)

(* terms, hash-consed: an id per distinct term; atoms are the page words
   (current contents) and opaque results (of the latest run of an op) *)
type key = K of int | M of int | O of int * int | A of B.alu * int * int * int (* f, aux, a, b (b: term or ~-imm-1) *) | I3 of int * int * int (* INS: aux, old rd, ra *)

type terms = { ids : (key, int) Hashtbl.t; atoms : (int, int list) Hashtbl.t (* id -> atom ids *); size : (int, int) Hashtbl.t; mutable next : int }

let new_terms () = { ids = Hashtbl.create 256; atoms = Hashtbl.create 256; size = Hashtbl.create 256; next = 0 }

let atoms tm id = Option.value ~default:[] (Hashtbl.find_opt tm.atoms id)
let tsize tm id = Option.value ~default:1 (Hashtbl.find_opt tm.size id)

let intern tm k (sub : int list) =
  match Hashtbl.find_opt tm.ids k with
  | Some id -> id
  | None ->
      let id = tm.next in
      tm.next <- id + 1;
      Hashtbl.replace tm.ids k id;
      let ats = match k with M _ | O _ -> [ id ] | _ -> List.sort_uniq compare (List.concat_map (atoms tm) sub) in
      Hashtbl.replace tm.atoms id ats;
      Hashtbl.replace tm.size id (1 + List.fold_left (fun s x -> s + tsize tm x) 0 sub);
      id

let const tm c = intern tm (K (c land 0xFFFF)) []
let const_of tm id = Hashtbl.fold (fun k v acc -> match k with K c when v = id -> Some c | _ -> acc) tm.ids None

module IM = Map.Make (Int)

(* a state: per register (term, age), -1 unknown; page words: off -> term *)
type state = { r : int array; age : int array; mem : int IM.t }

let unknown () = { r = Array.make 8 (-1); age = Array.make 8 0; mem = IM.empty }
let copy s = { r = Array.copy s.r; age = Array.copy s.age; mem = s.mem }

let join a b =
  let r = Array.init 8 (fun i -> if a.r.(i) = b.r.(i) then a.r.(i) else -1) in
  let age = Array.init 8 (fun i -> min a.age.(i) b.age.(i)) in
  let mem = IM.merge (fun _ x y -> match (x, y) with Some x, Some y when x = y -> Some x | _ -> None) a.mem b.mem in
  { r; age; mem }

let same a b = a.r = b.r && IM.equal ( = ) a.mem b.mem

(* forget every value that has atom [at] *)
let kill_atom tm s at =
  Array.iteri (fun i t -> if t >= 0 && List.mem at (atoms tm t) then s.r.(i) <- -1) s.r;
  { s with mem = IM.filter (fun _ t -> not (List.mem at (atoms tm t))) s.mem }

let fold_alu (f : B.alu) aux a b =
  let m = 0xFFFF in
  match f with
  | ADD -> Some ((a + b) land m)
  | SUB -> Some ((a - b) land m)
  | AND -> Some (a land b)
  | OR -> Some (a lor b)
  | XOR -> Some (a lxor b)
  | SHL -> if b <= 16 then Some ((a lsl b) land m) else None
  | SHR -> if b <= 16 then Some (a lsr b) else None
  | EXT ->
      let pos = aux land 15 and len = (aux lsr 4) + 1 in
      Some ((a lsr pos) land ((1 lsl len) - 1))
  | _ -> None

let max_size = 24

(* the step of op i: the state after it; [rename]: reads to rewrite *)
let step tm ~crc_wide i (o : B.op) (s : state) clock =
  let s = copy s in
  let t r = s.r.(r) in
  let opaque k = intern tm (O (i, k)) [] in
  let set s rd v =
    s.r.(rd) <- v;
    s.age.(rd) <- clock;
    s
  in
  (* a new value for rd from op i: drop earlier runs' opaque values first *)
  let def_opaque s rd k =
    let v = opaque k in
    let s = kill_atom tm s v in
    set s rd v
  in
  let def_term s rd v = if v < 0 || tsize tm v > max_size || List.exists (fun a -> List.mem a (atoms tm v)) [ opaque 0; opaque 1 ] then def_opaque s rd 0 else set s rd v in
  match o with
  | Ldi { rd; imm } -> def_term s rd (const tm imm)
  | Alu { f = CMP | CMPC; _ } -> s
  | Alu { f = MOV; rd; ra; _ } ->
      if t ra >= 0 then set s rd (t ra)
      else
        (* r4-size: an unknown source (a CALL's result) gets a name, the
           copy's: both hold it, so later reads may take the source *)
        let s = def_opaque s rd 0 in
        if ra <> rd then set s ra s.r.(rd) else s
  | Alu { f = ADDC | SUBC | SEL | SET; rd; _ } -> def_opaque s rd 0
  | Alu { f = INS; rd; ra; aux; _ } when aux land 15 = 0 && t rd >= 0 && const_of tm (t rd) = Some 0 && t ra >= 0 ->
      (* r4-size: into a 0 at bit 0, an EXT of ra (all 16 bits: ra) *)
      if aux lsr 4 = 15 then set s rd (t ra)
      else (
        match const_of tm (t ra) with
        | Some c -> def_term s rd (const tm (Option.get (fold_alu EXT aux c 0)))
        | None -> def_term s rd (intern tm (A (EXT, aux, t ra, 0)) [ t ra ]))
  | Alu { f = INS; rd; ra; aux; _ } ->
      if t rd >= 0 && t ra >= 0 then def_term s rd (intern tm (I3 (aux, t rd, t ra)) [ t rd; t ra ]) else def_opaque s rd 0
  | Alu { f = (EXT | BREV | PAR) as f; rd; ra; aux; _ } ->
      if t ra < 0 then def_opaque s rd 0
      else (
        match (f, const_of tm (t ra)) with
        | EXT, Some c -> def_term s rd (const tm (Option.get (fold_alu EXT aux c 0)))
        | _ -> def_term s rd (intern tm (A (f, aux, t ra, 0)) [ t ra ]))
  | Alu { f; rd; ra; b; aux } -> (
      let tb = match b with R rb -> t rb | I imm -> const tm imm in
      if t ra < 0 || tb < 0 then def_opaque s rd 0
      else
        match (const_of tm (t ra), const_of tm tb) with
        | Some x, Some y when fold_alu f aux x y <> None -> def_term s rd (const tm (Option.get (fold_alu f aux x y)))
        | _ ->
            (* commutative ops: one order *)
            let a, b = match f with ADD | AND | OR | XOR when t ra > tb -> (tb, t ra) | _ -> (t ra, tb) in
            def_term s rd (intern tm (A (f, aux, a, b)) [ a; b ]))
  (* lx-data: a shared var's word (another thread stores it): never known *)
  | Ld { rd; off } when Barrel_layout.is_shared off -> def_opaque s rd 0
  | St _ when (match o with St { off; _ } -> Barrel_layout.is_shared off | _ -> false) -> s
  (* /lx-data *)
  | Ld { rd; off } -> (
      match IM.find_opt off s.mem with
      | Some v -> set s rd v
      | None ->
          let v = intern tm (M off) [] in
          let s = set s rd v in
          { s with mem = IM.add off v s.mem })
  | St { rd; off } ->
      if t rd >= 0 && IM.find_opt off s.mem = Some (t rd) then s (* the word already holds it *)
      else
        (* every value of the old word goes (rd's too, if it was one: it
           then gets a name of its own) *)
        let s = kill_atom tm s (intern tm (M off) []) in
        let s = if s.r.(rd) < 0 then def_opaque s rd 0 else s in
        { s with mem = IM.add off s.r.(rd) s.mem }
  | Call _ -> unknown ()
  (* a store to a computed address: any page word (and so any value) *)
  | Stx _ -> unknown ()
  | Crc { rd; poly; _ } ->
      let s = def_opaque s rd 0 in
      if crc_wide poly then def_opaque s (rd + 1) 1 else s
  | _ ->
      let e = B.effects ~crc_wide o in
      List.fold_left (fun s r -> def_opaque s r 0) s e.w

(* rewrite op's register reads (not its destination's own read) *)
let rename_reads (o : B.op) (f : int -> int) : B.op =
  match o with
  | Alu ({ f = INS; _ } as a) -> Alu { a with ra = f a.ra }
  | Alu ({ f = MOV | EXT | BREV | PAR; _ } as a) -> Alu { a with ra = f a.ra }
  | Alu ({ f = SET; _ } as a) -> Alu a
  | Alu ({ b = R rb; _ } as a) -> Alu { a with ra = f a.ra; b = R (f rb) }
  | Alu ({ b = I _; _ } as a) -> Alu { a with ra = f a.ra }
  | Crc c -> Crc { c with rb = f c.rb }
  | St s -> St { s with rd = f s.rd }
  | Ldx l -> Ldx { l with ra = f l.ra }
  | Stx s -> Stx { rd = f s.rd; ra = f s.ra; off = s.off }
  | Push p -> Push { p with rd = f p.rd }
  | Out x -> Out { x with r = f x.r; n = (match x.n with Nr c -> Nr (f c) | n -> n) }
  | In x -> In { x with n = (match x.n with Nr c -> Nr (f c) | n -> n) }
  | Pcfg ({ b = R r; _ } as x) -> Pcfg { x with b = R (f r) }
  | Sett { ra } -> Sett { ra = f ra }
  | Addt ({ b = R rb; _ } as a) -> Addt { a with b = R (f rb) }
  | Bi b -> Bi { b with ra = f b.ra }
  | o -> o

(* blocks: start indices; a block ends after a jump or before a label *)
let block_starts p =
  let n = Array.length p.ops in
  let st = Array.make (n + 1) false in
  st.(0) <- true;
  for i = 0 to n - 1 do
    if p.labs.(i) <> [] then st.(i) <- true;
    if B.jumps p.ops.(i) then st.(i + 1) <- true
  done;
  st

let values ~crc_wide ~entries p =
  let n = Array.length p.ops in
  if n = 0 then 0
  else
    let tm = new_terms () in
    let starts = block_starts p in
    (* free entries: transaction labels, CALL targets, ~on targets, op 0 *)
    let free = Array.make (n + 1) false in
    free.(0) <- true;
    List.iter (fun l -> free.(target_ix p l) <- true) entries;
    Array.iter (fun o -> match o with B.Call { target } | On { target; _ } -> free.(target_ix p target) <- true | _ -> ()) p.ops;
    (* the op after a CALL: reached from the call (all forgotten) *)
    let entry = Array.make (n + 1) None in
    let changed = ref true and passes = ref 0 in
    let prop j st =
      if j < n && not free.(j) then
        let nw = match entry.(j) with None -> st | Some e -> join e st in
        match entry.(j) with
        | Some e when same e nw -> ()
        | _ ->
            entry.(j) <- Some nw;
            changed := true
    in
    let flow f =
      (* run the blocks in order; [f i o s] at each live op; [s]: the state
         falling into op i (None: not reached in order) *)
      let s = ref None in
      for i = 0 to n - 1 do
        if starts.(i) then (
          (match !s with Some st -> prop i st | None -> ());
          s := if free.(i) then Some (unknown ()) else entry.(i));
        match !s with
        | None -> ()
        | Some st ->
            if p.alive.(i) then (
              let o = p.ops.(i) in
              f i o st;
              let st' = step tm ~crc_wide i o st i in
              let o_succ = match o with B.Call _ -> [ i + 1 ] | _ -> succs p i in
              List.iter (fun j -> if j <> i + 1 then prop j st') o_succ;
              s := if List.mem (i + 1) o_succ then Some st' else None)
      done
    in
    while !changed && !passes < 60 do
      changed := false;
      incr passes;
      flow (fun _ _ _ -> ())
    done;
    if !changed then 0
    else (
      (* rewrite: reads to the oldest holder; redundant stores *)
      let gone = ref 0 in
      flow (fun i o st ->
          let holder r =
            let v = st.r.(r) in
            if v < 0 then r
            else
              let best = ref r in
              for h = 0 to 7 do
                if st.r.(h) = v && (st.age.(h) < st.age.(!best) || (st.age.(h) = st.age.(!best) && h < !best)) then best := h
              done;
              !best
          in
          (match o with
          | St { rd; off } when st.r.(rd) >= 0 && IM.find_opt off st.mem = Some st.r.(rd) ->
              p.alive.(i) <- false;
              incr gone
          (* r4-size: a load or LDI of the value its register holds
             (neither writes a flag) *)
          | Ld { rd; off } when st.r.(rd) >= 0 && IM.find_opt off st.mem = Some st.r.(rd) ->
              p.alive.(i) <- false;
              incr gone
          | Ldi { rd; imm } when st.r.(rd) >= 0 && st.r.(rd) = const tm imm ->
              p.alive.(i) <- false;
              incr gone
          (* r4-size: INS into a known 0 at bit 0 is EXT (the same result
             and flags, Z N; the 0's LDI may then go) *)
          | Alu { f = INS; rd; ra; aux; _ } when aux land 15 = 0 && aux lsr 4 < 15 && st.r.(rd) >= 0 && const_of tm st.r.(rd) = Some 0 ->
              p.ops.(i) <- B.Alu { f = EXT; rd; ra; b = R 0; aux };
              incr gone
          | _ -> ());
          if p.alive.(i) then p.ops.(i) <- rename_reads p.ops.(i) holder);
      !gone)

(* r4-size: CMP ra, #imm8 then B Z / NZ / C (no label between): BEQI /
   BNEI / BLTUI ra, #imm8, when the branch leaves Z C N dead and the CMP
   leaves C N dead (an ~on fire between them sees Z: the branch's live-out
   has the armed targets' live-in, so Z dead there covers it) *)
let fuse_cmp_branch ?persist ~crc_wide p =
  let _, lout = liveness ?persist ~crc_wide p in
  let n = Array.length p.ops in
  let fused = ref 0 in
  for i = 0 to n - 1 do
    if p.alive.(i) then
      match p.ops.(i) with
      | Alu { f = CMP; ra; b = I imm; _ } when imm >= 0 && imm <= 255 -> (
          let rec next j = if j < n && not p.alive.(j) && p.labs.(j) = [] then next (j + 1) else j in
          let j = next (i + 1) in
          if j < n && p.alive.(j) && p.labs.(j) = [] then
            match p.ops.(j) with
            | B { cc = (Z | NZ | C) as cc; target } when lout.(j) land (fz lor fc lor fn) = 0 && lout.(i) land (fc lor fn) = 0 ->
                let kind : B.bi = match cc with Z -> Beq | NZ -> Bne | _ -> Bltu in
                p.alive.(i) <- false;
                p.ops.(j) <- B.Bi { kind; ra; imm; target };
                incr fused
            | _ -> ())
      | _ -> ()
  done;
  !fused

(* ---------------- The pass ---------------- *)

(* the code, and each rewritten op's original *)
let run ?persist ~crc_wide ~entries (l : C.ins list) =
  let p = of_ins l in
  let orig = Array.copy p.ops in
  let rec go k =
    let a = values ~crc_wide ~entries p in
    let b = dce ?persist ~crc_wide p in
    if k > 0 && a + b > 0 then go (k - 1)
  in
  go 4;
  if fuse_cmp_branch ?persist ~crc_wide p > 0 then go 1;
  let origin = ref [] in
  Array.iteri (fun i o -> if p.alive.(i) && o != orig.(i) then origin := (o, orig.(i)) :: !origin) p.ops;
  (to_ins p, !origin)
