(* Machine-level clean-up of a lowered barrel program (Barrel_code.ins):
   global value tracking with copy propagation, then dead-op removal.

   - Values: a forward dataflow over the blocks gives, before each op, the
     value each register holds and each data-page word holds, as terms
     (constants, page words, ALU ops of terms, opaque results). An op's
     register read is renamed to the oldest register holding the same
     value; a load of a known word, a recomputed ALU result, an LDI of a
     constant some register holds or a MOV all leave their destination
     unread and so dead. A store of the value a word already holds goes.
   - Dead ops: backward liveness of r0..r7 and the four flags (each flag on
     its own: AND keeps C); a pure op (ALU, LDI, LD, LDX, CRC) whose
     register and flags are all dead goes.

   Conservative edges: a CALL reads everything and forgets every value; a
   RET, DONE or FAIL leaves everything live; an ~on target's live-in is
   live after every op (the jump can cut any op); entries, CALL and ~on
   targets start with nothing known.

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

let eff ~crc_wide (o : B.op) =
  let e = B.effects ~crc_wide o in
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

(* [persist]: what outlives a transaction (DONE, FAIL): the promoted
   registers; a RET returns to code that may read anything *)
let liveness ?(persist = all) ~crc_wide p =
  let n = Array.length p.ops in
  let effs = Array.map (eff ~crc_wide) p.ops in
  let lin = Array.make (n + 1) 0 and lout = Array.make n 0 in
  let on_targets = ref [] in
  Array.iteri (fun i o -> if p.alive.(i) then match o with B.On { target; _ } -> on_targets := target_ix p target :: !on_targets | _ -> ()) p.ops;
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
          (match o with Ret -> all | Done | Fail _ -> persist | _ -> 0)
          lor List.fold_left (fun s j -> s lor live_in_at j) 0 (succs p i)
          lor !h
        in
        let e = effs.(i) in
        let inn = e.use lor (out land lnot e.def) in
        if out <> lout.(i) || inn <> lin.(i) then (
          lout.(i) <- out;
          lin.(i) <- inn;
          changed := true))
    done;
    let h' = List.fold_left (fun s j -> s lor live_in_at j) 0 !on_targets in
    if h' <> !h then (
      h := h';
      changed := true)
  done;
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
  | Alu { f = MOV; rd; ra; _ } -> if t ra >= 0 then set s rd (t ra) else def_opaque s rd 0
  | Alu { f = ADDC | SUBC | SEL | SET; rd; _ } -> def_opaque s rd 0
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
          | _ -> ());
          if p.alive.(i) then p.ops.(i) <- rename_reads o holder);
      !gone)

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
  let origin = ref [] in
  Array.iteri (fun i o -> if p.alive.(i) && o != orig.(i) then origin := (o, orig.(i)) :: !origin) p.ops;
  (to_ins p, !origin)
