(* Expressions (isa.ml section 9, the first table): one session lowers the
   expressions of one step into RUN / IMM bodies over virtual registers
   and flags; [finish] maps the results to their places and the rest to
   the engine's temps (2 RF words, 2 flags). *)
open Protodsl.Ir
open Target
module I = Js_asic.Isa

(* A value as the lowering has it. [Regs]: bits [off, off + w) of the
   registers (low word first; I.Zero for a word known to be 0), complemented
   if [inv]. *)
type kind = Regs of { regs : I.reg list; off : int; inv : bool } | Bits of string (* MSB first *) | Bit of I.cond
type v = { k : kind; w : int }

type session = {
  env : env;
  inf : bool;
  mutable body : I.body list; (* newest first *)
  mutable next_v : int;
  mutable next_f : int;
  mutable gaps : (int * int) list; (* the id before a group, its group's first id *)
  mutable groups : (int * int) list; (* first id, words *)
  mutable fixed : (int * I.reg list) list; (* groups placed in given registers *)
  mutable keep : int list; (* groups live to the end *)
  mutable fkeep : int list; (* flags live to the end *)
  mutable fixedf : (int * int) list; (* virtual flags placed in given flags *)
  mutable up : bool; (* a concatenation's words low first (else high first) *)
}

let session ?(inf = false) env =
  { env; inf; body = []; next_v = Ops.virt + 1; next_f = Ops.virt; gaps = []; groups = []; fixed = []; keep = []; fkeep = []; fixedf = []; up = false }

let emit s b = s.body <- b :: s.body
let ops_count s = List.length s.body

let group s n =
  let base = s.next_v in
  s.gaps <- (base - 1, base) :: s.gaps;
  s.groups <- (base, n) :: s.groups;
  s.next_v <- base + n + 1;
  List.init n (fun k -> I.R (base + k))

let vflag s =
  let f = s.next_f in
  s.next_f <- f + 1;
  f

let cfalse = { I.inv = false; src = I.False }
let run s op = emit s (I.Run { c = cfalse; dl = 0; inf = s.inf; op })
let runc s c op = emit s (I.Run { c; dl = 0; inf = s.inf; op })
let imm s op = emit s (I.Imm { dl = 0; inf = s.inf; op })

(* ---------------- Constants ---------------- *)

let bit_of_const b i = (* bit i (0: LSB) of a constant, MSB first *) let n = String.length b in i < n && b.[n - 1 - i] = '1'

let word_of_const b k =
  let r = ref 0 in
  for i = 15 downto 0 do
    r := (!r lsl 1) lor if bit_of_const b ((16 * k) + i) then 1 else 0
  done;
  !r

let complement b = String.map (fun c -> if c = '1' then '0' else '1') b
let wk w k = min 16 (w - (16 * k))
let mask n = (1 lsl n) - 1
let const_of_int w n = String.init w (fun i -> if (n lsr (w - 1 - i)) land 1 = 1 then '1' else '0')
let lut2 f = List.fold_left (fun acc i -> if f (i lsr 1 = 1) (i land 1 = 1) then acc lor (1 lsl i) else acc) 0 [ 0; 1; 2; 3 ]

let lut8 f =
  List.fold_left (fun acc i -> if f (i lsr 2 = 1) ((i lsr 1) land 1 = 1) (i land 1 = 1) then acc lor (1 lsl i) else acc) 0 (List.init 8 Fun.id)

(* ---------------- Values ---------------- *)

let word v k = match v.k with Regs { regs; _ } -> (match List.nth_opt regs k with Some r -> r | None -> I.Zero) | _ -> I.Zero
let plain v = match v.k with Regs { off; _ } -> off = 0 | _ -> true
let inv_of v = match v.k with Regs { inv; _ } -> inv | _ -> false
let invert v = match v.k with Regs r -> { v with k = Regs { r with inv = not r.inv } } | Bits b -> { v with k = Bits (complement b) } | Bit c -> { v with k = Bit { c with inv = not c.inv } }

let fsh_word s ~d ~regs ~off ~inv ~accum ~lo ~hi =
  (* result bits [lo, hi) of d from bits off + lo .. of regs: window at
     word (off + lo - lo') ... : d bit i = source bit (off + i) *)
  let first = off in
  let wi = Stdlib.( / ) (if first >= 0 then first else first - 15) 16 in
  let k = ((first mod 16) + 16) mod 16 in
  let a =
    if wi >= 0 then match List.nth_opt regs wi with Some r -> r | None -> I.Zero
    else match regs with I.R 0 :: _ -> I.Zero | I.R i :: _ -> I.R (i - 1) | _ -> I.Zero
  in
  run s (I.Fsh { d; a; k; lo; w = hi; accum; inv })

(* A value in whole registers from bit 0 ([Regs] with off 0, not
   complemented unless [inv_ok]): FSH words if it is a selection, a NOT
   if complemented, a load if a constant. *)
let materialize ?(inv_ok = false) s v =
  match v.k with
  | Regs { off = 0; inv; _ } when inv_ok || not inv -> v
  | Regs { regs; off; inv } when off <> 0 || not inv_ok ->
      if off = 0 then (
        let g = group s (chunks v.w) in
        List.iteri (fun k d -> run s (I.Logic { d; a = word v k; b = I.Zero; w = wk v.w k; lut = lut2 (fun a _ -> not a) })) g;
        { v with k = Regs { regs = g; off = 0; inv = false } })
      else
        let g = group s (chunks v.w) in
        List.iteri (fun k d -> fsh_word s ~d ~regs ~off:(off + (16 * k)) ~inv ~accum:false ~lo:0 ~hi:(wk v.w k)) g;
        { v with k = Regs { regs = g; off = 0; inv = false } }
  | Regs _ -> v
  | Bits b ->
      let g = group s (chunks v.w) in
      List.iteri (fun k d -> imm s (I.Ilogic { d; a = I.Zero; imm = word_of_const b k; w = wk v.w k; lut = lut2 (fun _ b -> b) })) g;
      { v with k = Regs { regs = g; off = 0; inv = false } }
  | Bit c ->
      (* a flag as a 1-bit register: BSET from ZERO *)
      let g = group s 1 in
      run s (I.Bset { d = List.hd g; a = I.Zero; k = 0; c });
      { v with k = Regs { regs = g; off = 0; inv = false } }

(* A 1-bit value as a condition: BTST a register bit into a flag. *)
let as_bit s v =
  match v.k with
  | Bit c -> c
  | Bits b -> { I.inv = false; src = (if bit_of_const b 0 then I.True else I.False) }
  | Regs { regs; off; inv } ->
      let f = vflag s in
      let a = match List.nth_opt regs (off / 16) with Some r -> r | None -> I.Zero in
      run s (I.Btst { f; a; k = off mod 16; inv });
      { I.inv = false; src = I.Flag f }

(* ---------------- Expressions ---------------- *)

let is_flag_var x =
  (* the checker's [is_flag]: a 1-bit var, or its ~: *)
  match (Cond.uninverted x).e with Reg (Var, _, _) -> x.width = 1 | _ -> false

(* A concatenation's parts, those of a concatenation inside it in its
   place (each part is then an FSH piece of the result, not a value of its
   own moved in). *)
let rec flat_parts l = List.concat_map (fun (p : Protodsl.Ir.expr) -> match p.e with Concat l -> flat_parts l | _ -> [ p ]) l

(* Two operands, the costlier worked out first (fewer temps held). *)
let both _s f a b =
  if Protodsl.Proto.Cost.ops b > Protodsl.Proto.Cost.ops a then
    let vb = f b in
    let va = f a in
    (va, vb)
  else
    let va = f a in
    let vb = f b in
    (va, vb)

(* Run-time stable lengths and thresholds in [x] into their own registers
   (proto.ml timer_ops), each distinct one once. *)
let rec timer_lengths s x =
  let rec timers x =
    match x.e with
    | Stable (inner, _) -> x :: timers inner
    | Has_data _ | Has_room _ -> [ x ]
    | Op (_, l) -> List.concat_map timers l
    | _ -> []
  in
  List.iter
    (fun t ->
      match t.e with
      | Stable (_, Cycles_of (y, _)) -> into_own s y
      | (Has_data (_, w) | Has_room (_, w)) when not (Cond.is_const w) -> into_own s w
      | _ -> ())
    (List.sort_uniq compare (timers x))

(* A run-time length worked out into its own register (a var: none, it is
   copied). *)
and into_own s y =
  match y.e with
  | Reg _ -> ()
  | _ -> (
      match own_of s.env y with
      | None -> unsupported "%s: no register of its own" (Irshow.expr y)
      | Some o ->
          let v = eval s y in
          let dst = List.init (chunks y.width) (fun k -> I.R (o.at + k)) in
          place s v dst)

(* Put [v] into physical registers [dst] (the group itself if it is a
   fresh one, else moves). *)
and place s v dst =
  match v.k, group_base s v with
  | Regs { regs; off = 0; inv = false }, Some b when List.length regs = List.length dst ->
      s.fixed <- (b, dst) :: s.fixed;
      List.iteri (fun k r -> if r = I.Zero then imm s (I.Ilogic { d = List.nth dst k; a = I.Zero; imm = 0; w = wk v.w k; lut = lut2 (fun _ b -> b) })) regs
  | _ -> moves s v dst

(* The group a value's registers are (its words of 0s aside). *)
and group_base s v =
  match v.k with
  | Regs { regs; off = 0; _ } -> (
      let n = List.length regs in
      match List.find_opt (fun (_, k) -> k = n) (List.filter (fun (b, _) -> List.exists (fun r -> match r with I.R i -> i >= b && i < b + n | _ -> false) regs) s.groups) with
      | Some (b, _) when List.for_all2 (fun r k -> r = I.R (b + k) || r = I.Zero) regs (List.init n Fun.id) -> Some b
      | _ -> None)
  | _ -> None

and moves s v dst =
  List.iteri
    (fun k d ->
      let w = wk v.w k in
      match v.k with
      | Bits b -> imm s (I.Ilogic { d; a = I.Zero; imm = word_of_const b k; w; lut = lut2 (fun _ b -> b) })
      | Regs { off = 0; inv; _ } ->
          run s (I.Logic { d; a = word v k; b = I.Zero; w; lut = lut2 (fun a _ -> a <> inv) })
      | Regs { regs; off; inv } -> fsh_word s ~d ~regs ~off:(off + (16 * k)) ~inv ~accum:false ~lo:0 ~hi:w
      | Bit c -> run s (I.Bset { d; a = I.Zero; k = 0; c }))
    dst

and eval s ?(inv = false) x : v =
  let env = s.env in
  let r =
    match x.e with
    | Op ("~:", [ a ]) -> eval s ~inv:(not inv) a
    | Reg (_, _, id) ->
        if x.width = 1 then { k = Bit { I.inv; src = I.Flag (flag_of env id) }; w = 1 }
        else { k = Regs { regs = words_of env id; off = 0; inv }; w = x.width }
    | Const b -> { k = Bits (if inv then complement b else b); w = x.width }
    | Is _ | Rises _ | Falls _ | Stable _ | Has_data _ | Has_room _ ->
        timer_lengths s x;
        let c = Cond.watched env x in
        { k = Bit { c with inv = c.inv <> inv }; w = 1 }
    | Op (("&:" | "|:" | "^:") as o, [ a; b ]) ->
        let f = match o with "&:" -> ( && ) | "|:" -> ( || ) | _ -> ( <> ) in
        if x.width = 1 then fop s ~inv f a b else logic s ~inv f a b x.width
    | Op (("+:" | "-:") as o, [ a; b ]) -> if x.width = 1 then fop s ~inv ( <> ) a b else add s ~inv ~sub:(o = "-:") a b x.width
    | Op (("==:" | "<:") as o, [ a; b ]) -> cmp s ~inv ~lt:(o = "<:") a b
    | Concat l -> concat s ~inv (flat_parts l) x.width
    | Select (a, hi, lo) -> select s ~inv a hi lo
    | Mux (sel, l) -> mux s ~inv sel l x.width
    | Shift (by, l) -> shift s ~inv by l x.width
    | Op (o, _) -> unsupported "operator %s" o
    | Index _ -> unsupported "IR version 2: a table index (engine target)"
  in
  if r.w <> x.width then unsupported "width %d for %s (%d)" r.w (Irshow.expr x) x.width;
  r

(* 1-bit ops: FOP F := LUT8(x, y), z the word's C (FALSE: the low half;
   both halves alike). *)
and fop s ~inv f a b =
  let ca, cb = both s (fun x -> as_bit s (eval s x)) a b in
  let ff = vflag s in
  let g x y = f (x <> ca.inv) (y <> cb.inv) <> inv in
  run s (I.Fop { f = ff; x = ca.src; y = cb.src; lut = lut8 (fun _ x y -> g x y) });
  { k = Bit { I.inv = false; src = I.Flag ff }; w = 1 }

and logic s ~inv f a b w =
  let va, vb = both s (eval s) a b in
  match va.k, vb.k with
  | Bits x, Bits y -> { k = Bits (String.init w (fun i -> if f (x.[i] = '1') (y.[i] = '1') <> inv then '1' else '0')); w }
  | _ ->
      let swap = match va.k with Bits _ -> true | _ -> false in
      let va, vb, f = if swap then (vb, va, fun x y -> f y x) else (va, vb, f) in
      let va = materialize ~inv_ok:true s va in
      let ia = inv_of va in
      let g = group s (chunks w) in
      (match vb.k with
      | Bits y ->
          List.iteri
            (fun k d -> imm s (I.Ilogic { d; a = word va k; imm = word_of_const y k; w = wk w k; lut = lut2 (fun x y -> f (x <> ia) y <> inv) }))
            g
      | _ ->
          let vb = materialize ~inv_ok:true s vb in
          let ib = inv_of vb in
          List.iteri
            (fun k d -> run s (I.Logic { d; a = word va k; b = word vb k; w = wk w k; lut = lut2 (fun x y -> f (x <> ia) (y <> ib) <> inv) }))
            g);
      { k = Regs { regs = g; off = 0; inv = false }; w }

(* ADD, low word first, cin CY; a complemented result: ~(A' + B' + c) =
   ~A' + ~B' + (1 - c). *)
and add s ~inv ~sub a b w =
  let va, vb = both s (eval s) a b in
  match va.k, vb.k with
  | Bits x, Bits y ->
      let n = (int_of_string ("0b" ^ x) + if sub then -int_of_string ("0b" ^ y) else int_of_string ("0b" ^ y)) land mask w in
      let n = if inv then lnot n land mask w else n in
      { k = Bits (const_of_int w n); w }
  | _ ->
      let g = group s (chunks w) in
      let cin k = if k > 0 then I.Cy else if sub <> inv then I.C1 else I.C0 in
      (match va.k, vb.k with
      | _, Bits y ->
          let va = materialize ~inv_ok:true s va in
          List.iteri
            (fun k d ->
              let c = word_of_const y k in
              let c = if sub <> inv then lnot c land 0xffff else c in
              imm s (I.Iadd { d; a = word va k; imm = c; w = wk w k; cin = cin k; inv_a = inv_of va <> inv }))
            g
      | Bits x, _ ->
          (* x + b, or x - b = ~b + x + 1 *)
          let vb = materialize ~inv_ok:true s vb in
          List.iteri
            (fun k d ->
              let c = word_of_const x k in
              let c = if inv then lnot c land 0xffff else c in
              imm s (I.Iadd { d; a = word vb k; imm = c; w = wk w k; cin = cin k; inv_a = inv_of vb <> sub <> inv }))
            g
      | _ ->
          let va = materialize ~inv_ok:true s va and vb = materialize ~inv_ok:true s vb in
          List.iteri
            (fun k d ->
              run s (I.Add { d; a = word va k; b = word vb k; w = wk w k; cin = cin k; inv_a = inv_of va <> inv; inv_b = inv_of vb <> sub <> inv }))
            g);
      { k = Regs { regs = g; off = 0; inv = false }; w }

(* CMP chain, low word first, F on the last. *)
and cmp s ~inv ~lt a b =
  let wa = a.width in
  if wa = 1 then
    if lt then fop s ~inv (fun x y -> (not x) && y) a b else fop s ~inv (fun x y -> x = y) a b
  else
    let va, vb = both s (eval s) a b in
    let n = chunks wa in
    let ff = vflag s in
    let fk k = if k = n - 1 then Some ff else None in
    (match va.k, vb.k with
    | Bits x, Bits y ->
        let x = int_of_string ("0b" ^ x) and y = int_of_string ("0b" ^ y) in
        let r = (if lt then x < y else x = y) <> inv in
        run s (I.Fop { f = ff; x = I.True; y = I.True; lut = (if r then 0xff else 0) })
    | _ ->
        (* the constant (if any) as B; a complemented A moves to B or into the constant *)
        let kind0 = if lt then I.Lt else I.Eq in
        let flipk = function I.Lt -> I.Gt | I.Gt -> I.Lt | I.Eq -> I.Eq in
        let reg_x, reg_side, other, kind = match va.k with Bits _ -> (b, vb, va, flipk kind0) | _ -> (a, va, vb, kind0) in
        let reg_side = materialize ~inv_ok:true s reg_side in
        (match other.k with
        | Bits y ->
            (* IMM CMP has no W: it compares the whole word, so a low slice
               (its register's bits above it not 0) is masked first *)
            let rec narrowed (x : Protodsl.Ir.expr) =
              match x.e with Op ("~:", [ a ]) -> narrowed a | Select (a, hi, lo) -> lo = 0 && hi + 1 < a.width | _ -> false
            in
            let reg_side =
              if narrowed reg_x && wa mod 16 <> 0 then (
                let g = group s (chunks wa) in
                moves s reg_side g;
                { reg_side with k = Regs { regs = g; off = 0; inv = false } })
              else reg_side
            in
            (* ~a op K  <=>  a op' ~K (on the value's bits) *)
            let ia = inv_of reg_side in
            let kind = if ia then flipk kind else kind in
            List.iter
              (fun k ->
                let c = word_of_const y k in
                let c = if ia then lnot c land mask (wk wa k) else c in
                imm s (I.Icmp { f = fk k; a = word reg_side k; imm = c; kind; neg = inv && k = n - 1; chain = k > 0 }))
              (List.init n Fun.id)
        | _ ->
            let other = materialize ~inv_ok:true s other in
            let ia = inv_of reg_side and ib = inv_of other in
            (* make A plain: swap if only A is complemented; both: drop both *)
            let a_, b_, kind, invb =
              if ia && ib then (reg_side, other, flipk kind, false)
              else if ia then (other, reg_side, flipk kind, true)
              else (reg_side, other, kind, ib)
            in
            List.iter
              (fun k ->
                run s (I.Cmp { f = fk k; a = word a_ k; b = word b_ k; kind; neg = inv && k = n - 1; inv_b = invb; chain = k > 0; w = wk wa k }))
              (List.init n Fun.id)));
    { k = Bit { I.inv = false; src = I.Flag ff }; w = 1 }

(* A part's bits as the result's: a selection of registers (FSH), a
   constant, or a flag (BSET). Computed 1-bit parts are worked out at
   their BSET (fewer flags held); the others first, the costliest first. *)
and concat_prep s ~inv l =
  let parts = snd (List.fold_left (fun (lo, acc) p -> (lo + p.width, (lo, p) :: acc)) (0, []) (List.rev l)) in
  let is_late (_, p) = p.width = 1 && Protodsl.Proto.Cost.ops p > 0 && match p.e with Select _ -> false | _ -> true in
  let early = List.filter (fun x -> not (is_late x)) parts and lates = List.filter is_late parts in
  let order = List.stable_sort (fun (_, a) (_, b) -> compare (Protodsl.Proto.Cost.ops b) (Protodsl.Proto.Cost.ops a)) early in
  let vals = List.map (fun (lo, p) -> (lo, eval s ~inv p)) order in
  (vals, lates)

(* Result word k: nothing (0s), a constant, or ops into [d ()]. *)
and concat_word s ~inv (vals, lates) w k d =
  let base = 16 * k and top = min w (16 * (k + 1)) in
  let here = List.filter (fun (lo, v) -> lo < top && lo + v.w > base) vals in
  let lates = List.filter (fun (lo, p) -> lo < top && lo + p.width > base) lates in
  let fshs = List.filter (fun (_, v) -> match v.k with Regs _ -> true | _ -> false) here in
  let consts =
    List.fold_left
      (fun acc (lo, v) ->
        match v.k with
        | Bits b ->
            let x = ref acc in
            for i = 0 to v.w - 1 do
              let bit = lo + i in
              if bit >= base && bit < top && bit_of_const b i then x := !x lor (1 lsl (bit - base))
            done;
            !x
        | _ -> acc)
      0 here
  in
  let bits = List.filter (fun (_, v) -> match v.k with Bit _ -> true | _ -> false) here in
  if fshs = [] && bits = [] && lates = [] then if consts = 0 then `Zero else `Const consts
  else
    let d = d () in
    let first = ref true in
    List.iter
      (fun (lo, v) ->
        match v.k with
        | Regs { regs = rr; off; inv = vi } ->
            let l0 = max 0 (lo - base) and h0 = min 16 (lo + v.w - base) in
            fsh_word s ~d ~regs:rr ~off:(off + base - lo) ~inv:vi ~accum:(not !first) ~lo:l0 ~hi:h0;
            first := false
        | _ -> ())
      fshs;
    if consts <> 0 then (
      imm s (I.Ilogic { d; a = (if !first then I.Zero else d); imm = consts; w = top - base; lut = lut2 (fun a b -> a || b) });
      first := false);
    let bset lo c =
      run s (I.Bset { d; a = (if !first then I.Zero else d); k = lo - base; c });
      first := false
    in
    List.iter (fun (lo, v) -> match v.k with Bit c -> bset lo c | _ -> ()) bits;
    List.iter (fun (lo, p) -> bset lo (as_bit s (eval s ~inv p))) lates;
    `Reg d

and concat s ~inv l w =
  let pv = concat_prep s ~inv l in
  let n = chunks w in
  let g = group s n in
  let regs = Array.make n I.Zero in
  let ks = if s.up then List.init n Fun.id else List.rev (List.init n Fun.id) in
  List.iter
    (fun k ->
      let d = List.nth g k in
      match concat_word s ~inv pv w k (fun () -> d) with
      | `Zero -> ()
      | `Const c ->
          imm s (I.Ilogic { d; a = I.Zero; imm = c; w = min 16 (w - (16 * k)); lut = lut2 (fun _ b -> b) });
          regs.(k) <- d
      | `Reg d -> regs.(k) <- d)
    ks;
  (* the group, with I.Zero for its words of 0s *)
  { k = Regs { regs = Array.to_list regs; off = 0; inv = false }; w }

and select s ~inv a hi lo =
  let w = hi - lo + 1 in
  let va = eval s ~inv a in
  match va.k with
  | Bits b -> { k = Bits (String.sub b (String.length b - 1 - hi) w); w }
  | Bit _ -> va
  | Regs { regs; off; inv = vi } -> { k = Regs { regs; off = off + lo; inv = vi }; w }

and mux s ~inv sel l w =
  let n = List.length l in
  if w = 1 then (
    (* 1-bit values: FOP on a 1-bit selector *)
    let c = as_bit s (eval s sel) in
    let c0 = as_bit s (eval s (List.nth l 0)) and c1 = as_bit s (eval s (List.nth l (min 1 (n - 1)))) in
    let ff = vflag s in
    runc s c (I.Fop { f = ff; x = c1.src; y = c0.src; lut = lut8 (fun z x y -> (if z then x <> c1.inv else y <> c0.inv) <> inv) });
    { k = Bit { I.inv = false; src = I.Flag ff }; w = 1 })
  else if sel.width = 1 then (
    (* MUX on C: A when C, else B *)
    let c = as_bit s (eval s sel) in
    let v0 = eval s ~inv (List.nth l 0) and v1 = eval s ~inv (List.nth l (min 1 (n - 1))) in
    let g = group s (chunks w) in
    let notc = { c with I.inv = not c.inv } in
    List.iteri
      (fun k d ->
        let wk = wk w k in
        match v0.k, v1.k with
        | Bits b0, Bits b1 ->
            let x0 = word_of_const b0 k and x1 = word_of_const b1 k in
            if x0 = 0 && x1 = 0 then imm s (I.Ilogic { d; a = I.Zero; imm = 0; w = wk; lut = lut2 (fun _ b -> b) })
            else if x0 = 0 then imm s (I.Imux { d; a = I.Zero; imm = x1; sel = I.By c })
            else if x1 = 0 then imm s (I.Imux { d; a = I.Zero; imm = x0; sel = I.By notc })
            else (
              imm s (I.Ilogic { d; a = I.Zero; imm = x0; w = wk; lut = lut2 (fun _ b -> b) });
              imm s (I.Imux { d; a = d; imm = x1; sel = I.By c }))
        | _, Bits b1 ->
            let v0 = materialize s v0 in
            imm s (I.Imux { d; a = word v0 k; imm = word_of_const b1 k; sel = I.By c })
        | Bits b0, _ ->
            let v1 = materialize s v1 in
            imm s (I.Imux { d; a = word v1 k; imm = word_of_const b0 k; sel = I.By notc })
        | _ ->
            let v0 = materialize ~inv_ok:true s v0 and v1 = materialize ~inv_ok:true s v1 in
            runc s c (I.Mux { d; a = word v1 k; b = word v0 k; pr = None; inv_a = inv_of v1; inv_b = inv_of v0; w = wk }))
      g;
    { k = Regs { regs = g; off = 0; inv = false }; w })
  else
    (* PR := selector (SEL), then MUX PR >= k *)
    let vs = materialize ~inv_ok:true s (eval s sel) in
    let cases = List.map (fun c -> eval s ~inv c) l in
    let cases = List.mapi (fun i c -> match c.k with Bits _ -> c | _ -> materialize ~inv_ok:(i > 0) s c) cases in
    let g = group s (chunks w) in
    let sw = sel.width in
    List.iteri
      (fun j d ->
        let wj = wk w j in
        let v0 = List.hd cases in
        (* case 0 into d *)
        (if j = 0 then (
           match v0.k with
           | Bits b -> imm s (I.Isel { d; a = word vs 0; imm = word_of_const b 0; inv = inv_of vs; w = sw })
           | _ -> run s (I.Sel { d; a = word vs 0; b = word v0 0; inv = inv_of vs; w = sw }))
         else
           match v0.k with
           | Bits b when word_of_const b j <> 0 -> imm s (I.Ilogic { d; a = I.Zero; imm = word_of_const b j; w = wj; lut = lut2 (fun _ b -> b) })
           | _ -> ());
        let prev0 k =
          (* the else side of the first MUX of a word >= 1 *)
          if j = 0 || k > 1 then d
          else match v0.k with Bits b -> if word_of_const b j <> 0 then d else I.Zero | _ -> word v0 j
        in
        List.iteri
          (fun k vk ->
            if k >= 1 then
              match vk.k with
              | Bits b -> imm s (I.Imux { d; a = prev0 k; imm = word_of_const b j; sel = I.Pr_ge k })
              | _ -> run s (I.Mux { d; a = word vk j; b = prev0 k; pr = Some k; inv_a = inv_of vk; inv_b = false; w = wj }))
          cases)
      g;
    { k = Regs { regs = g; off = 0; inv = false }; w }

and shift s ~inv by l w =
  let a = List.hd l in
  let left =
    match l with
    | _ :: x1 :: _ -> (
        match x1.e with
        | Concat ({ e = Const _; _ } :: _) -> false (* srl: 0s on top *)
        | Concat parts -> (match List.rev parts with { e = Const _; _ } :: _ -> true | _ -> false)
        | _ -> false)
    | _ -> false
  in
  let va = materialize s (eval s a) in
  let vb = eval s by in
  let amount =
    (* FSHP reads all of reg[B]: a select's register holds more bits than
       the select (the checker charges it 1 op, its FSH into a temp) *)
    match vb.k, by.e with
    | Regs { regs; off = 0; inv = false }, Select _ ->
        let d = List.hd (group s 1) in
        fsh_word s ~d ~regs ~off:0 ~inv:false ~accum:false ~lo:0 ~hi:vb.w;
        d
    | Regs { regs = r :: _; off = 0; inv = false }, _ -> r
    | _ -> word (materialize s vb) 0
  in
  let g = group s (chunks w) in
  (* a left shift's high word first, a right shift's low word first: each
     word then reads only operand words not yet written (in place) *)
  let ks = List.mapi (fun k d -> (k, d)) g in
  List.iter
    (fun (k, d) -> run s (I.Fshp { d; a = word va 0; b = amount; w = wk w k; left; hi = k = 1; one = chunks a.width = 1 }))
    (if left then List.rev ks else ks);
  let v = { k = Regs { regs = g; off = 0; inv = false }; w } in
  if inv then invert v else v

(* ---------------- Finishing a session ---------------- *)

(* A value in consecutive registers of its own (its words of 0s written). *)
let whole s v =
  let v = materialize s v in
  match v.k, group_base s v with
  | Regs { regs; _ }, Some b when List.mem I.Zero regs ->
      List.iteri (fun k r -> if r = I.Zero then imm s (I.Ilogic { d = I.R (b + k); a = I.Zero; imm = 0; w = wk v.w k; lut = lut2 (fun _ b -> b) })) regs;
      { v with k = Regs { regs = List.init (List.length regs) (fun k -> I.R (b + k)); off = 0; inv = false } }
  | Regs { regs; _ }, None when List.mem I.Zero regs || List.length regs > 1 && not (match regs with I.R b :: _ -> List.for_all2 (fun r k -> r = I.R (b + k)) regs (List.init (List.length regs) Fun.id) | _ -> false) ->
      let g = group s (List.length regs) in
      moves s v g;
      { v with k = Regs { regs = g; off = 0; inv = false } }
  | _ -> v

(* Keep a value (in temps) to the end of the session; its registers. *)
let keep s v =
  match v.k with
  | Regs { regs = I.R b :: _; off = 0; inv = false } when b >= Ops.virt ->
      s.keep <- b :: s.keep;
      v
  | _ -> v

let keep_flag s (c : I.cond) = (match c.src with I.Flag f when f >= Ops.virt -> s.fkeep <- f :: s.fkeep | _ -> ()); c

(* Allocate the virtual groups and flags; the bodies, renamed. *)
let finish s =
  let body = Array.of_list (List.rev s.body) in
  let n = Array.length body in
  let group_of r = match r with I.R i when i >= Ops.virt -> List.find_opt (fun (b, k) -> i >= b && i < b + k) s.groups | _ -> None in
  let word_of r = match group_of r with Some (g, _) -> (match r with I.R i -> Some (g, i - g) | _ -> None) | None -> None in
  (* per group word: first write, last read *)
  let fw = Hashtbl.create 16 and lr = Hashtbl.create 16 and frange = Hashtbl.create 16 in
  let touchf key i = match Hashtbl.find_opt frange key with Some (a, b) -> Hashtbl.replace frange key (min a i, max b i) | None -> Hashtbl.replace frange key (i, i) in
  Array.iteri
    (fun i b ->
      let e = Ops.effects b in
      List.iter (fun r -> match word_of r with Some gk -> if not (Hashtbl.mem fw gk) then Hashtbl.replace fw gk i | None -> ()) e.w;
      List.iter
        (fun r ->
          match word_of r with
          | Some gk ->
              if not (Hashtbl.mem fw gk) then Hashtbl.replace fw gk i;
              Hashtbl.replace lr gk (max i (Option.value (Hashtbl.find_opt lr gk) ~default:i))
          | None -> ())
        e.r;
      List.iter (fun f -> if f >= Ops.virt then touchf f i) (e.fr @ e.fw))
    body;
  List.iter
    (fun g ->
      let k = List.assoc g s.groups in
      List.iter
        (fun j ->
          Hashtbl.replace lr (g, j) n;
          if not (Hashtbl.mem fw (g, j)) then Hashtbl.replace fw (g, j) n)
        (List.init k Fun.id))
    s.keep;
  List.iter (fun f -> touchf f n) s.fkeep;
  let used g = List.exists (fun j -> Hashtbl.mem fw (g, j)) (List.init (List.assoc g s.groups) Fun.id) in
  let fwv g j = Option.value (Hashtbl.find_opt fw (g, j)) ~default:n in
  let lrv g j = max (fwv g j) (Option.value (Hashtbl.find_opt lr (g, j)) ~default:(fwv g j)) in
  let start g = List.fold_left (fun m j -> min m (fwv g j)) n (List.init (List.assoc g s.groups) Fun.id) in
  let place = Hashtbl.create 16 in
  List.iter (fun (g, regs) -> Hashtbl.replace place g regs) s.fixed;
  (* a value worked out on the way may live in the destination of the
     result: none touches the destination after it starts, and each word
     is read last where the result's word is first written *)
  let coalesce =
    List.concat_map
      (fun (rg, dst) ->
        let k = List.length dst in
        let touches_dst_from i0 =
          let x = ref false in
          Array.iteri
            (fun i b ->
              if i >= i0 then
                let e = Ops.effects b in
                if List.exists (fun r -> List.mem r dst) (e.r @ e.w) then x := true)
            body;
          !x
        in
        let cands = List.filter (fun (g, kk) -> kk = k && g <> rg && (not (Hashtbl.mem place g)) && used g) s.groups in
        let cands = List.filter (fun (g, _) -> (not (touches_dst_from (start g))) && List.for_all (fun j -> lrv g j <= fwv rg j) (List.init k Fun.id)) cands in
        let cands = List.sort (fun (a, _) (b, _) -> compare (start a) (start b)) cands in
        (* all that fit one after another in the destination, word by word *)
        let apart g c = List.for_all (fun j -> lrv g j <= fwv c j || lrv c j <= fwv g j) (List.init k Fun.id) in
        let chosen = List.fold_left (fun acc (g, _) -> if List.for_all (apart g) (rg :: acc) then acc @ [ g ] else acc) [] cands in
        [ (chosen, dst) ])
      s.fixed
  in
  (* the rest onto the temps, word by word: a temp is free for a word
     first written where its last value is last read *)
  let t0, t1 = s.env.temps in
  let alloc extra =
    let place = Hashtbl.copy place in
    List.iter (fun (gs, dst) -> List.iter (fun g -> Hashtbl.replace place g dst) gs) extra;
    let busy = Hashtbl.create 4 in
    Hashtbl.replace busy t0 (-1);
    Hashtbl.replace busy t1 (-1);
    let order = List.sort (fun (a, _) (b, _) -> compare (start a) (start b)) (List.filter (fun (g, _) -> used g && not (Hashtbl.mem place g)) s.groups) in
    List.iter
      (fun (g, k) ->
        let free t j = (not (Hashtbl.mem fw (g, j))) || Hashtbl.find busy t <= fwv g j in
        let regs =
          if k = 2 then if free t0 0 && free t1 1 then [ t0; t1 ] else unsupported "temps: a 2-word value needs both RF temps"
          else if k = 1 then
            match List.filter (fun t -> free t 0) [ t0; t1 ] with r :: _ -> [ r ] | [] -> unsupported "temps: more than %d RF words at once" 2
          else unsupported "temps: a %d-word value" k
        in
        List.iteri (fun j t -> if Hashtbl.mem fw (g, j) then Hashtbl.replace busy t (lrv g j)) regs;
        Hashtbl.replace place g (List.map (fun r -> I.R r) regs))
      order;
    place
  in
  let place =
    let rec go first = function
      | [] -> ( match first with Some m -> unsupported "%s" m | None -> assert false)
      | c :: rest -> ( try alloc c with Target.Unsupported m -> go (Some (Option.value first ~default:m)) rest)
    in
    go None [ coalesce; [] ]
  in
  let fplace = Hashtbl.create 8 in
  List.iter (fun (f, p) -> Hashtbl.replace fplace f p) s.fixedf;
  let f0, f1 = s.env.ftemps in
  let ffree = ref [ f0; f1 ] and factive = ref [] in
  let franges = List.sort (fun (_, (a, _)) (_, (b, _)) -> compare a b) (Hashtbl.fold (fun f r acc -> (f, r) :: acc) frange []) in
  List.iter
    (fun (f, (start, stop)) ->
      if not (Hashtbl.mem fplace f) then (
        let ended, still = List.partition (fun (_, e, _) -> e <= start) !factive in
        List.iter (fun (_, _, x) -> ffree := !ffree @ [ x ]) ended;
        factive := still;
        match List.sort compare !ffree with
        | x :: rest ->
            ffree := rest;
            factive := (f, stop, x) :: !factive;
            Hashtbl.replace fplace f x
        | [] -> unsupported "temps: more than %d flags at once" 2))
    franges;
  let reg r =
    match r with
    | I.R i when i >= Ops.virt -> (
        match group_of r with
        | Some (g, _) -> ( match Hashtbl.find_opt place g with Some regs -> List.nth regs (i - g) | None -> I.Zero)
        | None -> (
            match List.assoc_opt i s.gaps with
            | Some g -> ( match Hashtbl.find_opt place g with Some (I.R 0 :: _) -> I.Zero | Some (I.R j :: _) -> I.R (j - 1) | _ -> I.Zero)
            | None -> unsupported "virtual register %d" i))
    | r -> r
  in
  let flag f = if f >= Ops.virt then match Hashtbl.find_opt fplace f with Some x -> x | None -> unsupported "virtual flag %d" f else f in
  (Array.to_list (Array.map (Ops.map_body reg flag) body), reg, flag)

(* ---------------- Step-level uses ---------------- *)

let reads_reg s r = Array.exists (fun b -> List.mem r (Ops.effects b).r) (Array.of_list s.body)

(* Whether mapping group [b] (n words) onto [dst] is safe: no op after the
   first write of word k reads dst's word k. *)
let safe_onto s b dst =
  let body = Array.of_list (List.rev s.body) in
  let ok = ref true in
  List.iteri
    (fun k d ->
      let first = ref (-1) in
      Array.iteri (fun i x -> if !first < 0 && List.mem (I.R (b + k)) (Ops.effects x).w then first := i) body;
      if !first >= 0 then
        Array.iteri (fun i x -> if i > !first && List.mem d (Ops.effects x).r then ok := false) body)
    dst;
  !ok

let safe_flag s f dst =
  let body = Array.of_list (List.rev s.body) in
  let first = ref (-1) in
  Array.iteri (fun i x -> if !first < 0 && List.mem f (Ops.effects x).fw then first := i) body;
  let ok = ref true in
  Array.iteri (fun i x -> if !first >= 0 && i > !first && List.mem dst (Ops.effects x).fr then ok := false) body;
  !ok

let copy_flag s ~dst (c : I.cond) = run s (I.Fop { f = dst; x = c.src; y = I.False; lut = lut8 (fun _ x _ -> x <> c.inv) })

(* x := e, into a var or result, or a concatenation of them. *)
let assign s dst e =
  let env = s.env in
  match dst.e with
  | Reg (_, _, id) when dst.width = 1 -> (
      let c = as_bit s (eval s e) in
      let f = flag_of env id in
      match c.src with
      | I.Flag v when v >= Ops.virt && (not c.inv) && safe_flag s v f -> s.fixedf <- (v, f) :: s.fixedf
      | _ -> copy_flag s ~dst:f c)
  | Reg (_, _, id) -> (
      let v = eval s e in
      let dst = words_of env id in
      match v.k, group_base s v with
      | Regs { off = 0; inv = false; _ }, Some b when safe_onto s b dst -> place s v dst
      | _ ->
          (* through temps (or straight from the operand's registers), moved last *)
          let v = match v.k with Regs { regs; _ } when List.exists (fun r -> List.mem r dst) regs && not (plain v) -> keep s (whole s v) | _ -> v in
          moves s v dst)
  | Concat parts ->
      let v = eval s e in
      let reads_dst = List.exists (fun p -> match p.e with Reg (_, _, id) -> (match (reg_of env id).place with Rf at -> List.exists (fun k -> reads_reg s (I.R (at + k))) (List.init (chunks p.width) Fun.id) || (match v.k with Regs { regs; _ } -> List.exists (fun r -> List.mem r (words_of env id)) regs | _ -> false) | Fl _ -> false) | _ -> false) parts in
      let v = if reads_dst then keep s (whole s v) else v in
      ignore
        (List.fold_left
           (fun lo p ->
             let lo = lo - p.width in
             (match p.e with
             | Reg (_, _, id) when p.width = 1 -> (
                 let f = flag_of env id in
                 match v.k with
                 | Regs { regs; off; inv } ->
                     let bit = off + lo in
                     run s (I.Btst { f; a = (match List.nth_opt regs (bit / 16) with Some r -> r | None -> I.Zero); k = bit mod 16; inv })
                 | Bits b -> copy_flag s ~dst:f { I.inv = false; src = (if bit_of_const b lo then I.True else I.False) }
                 | Bit c -> copy_flag s ~dst:f c)
             | Reg (_, _, id) ->
                 let ws = words_of env id in
                 List.iteri
                   (fun k d ->
                     let w = wk p.width k in
                     match v.k with
                     | Regs { regs; off; inv } -> fsh_word s ~d ~regs ~off:(off + lo + (16 * k)) ~inv ~accum:false ~lo:0 ~hi:w
                     | Bits b ->
                         let x = ref 0 in
                         for i = w - 1 downto 0 do
                           x := (!x lsl 1) lor if bit_of_const b (lo + (16 * k) + i) then 1 else 0
                         done;
                         imm s (I.Ilogic { d; a = I.Zero; imm = !x; w; lut = lut2 (fun _ b -> b) })
                     | Bit c -> run s (I.Bset { d; a = I.Zero; k = 0; c }))
                   ws
             | _ -> unsupported "store into %s" (Irshow.expr p));
             lo)
           dst.width parts)
  | _ -> unsupported "store into %s" (Irshow.expr dst)

(* A condition as a flag (a pin level, an edge ... copied into a flag temp). *)
let flag_value s (c : I.cond) =
  match c.src with
  | I.Flag _ -> keep_flag s c
  | _ ->
      let f = vflag s in
      copy_flag s ~dst:f c;
      keep_flag s { I.inv = false; src = I.Flag f }

(* push ch e: e's ops, then a PUSH per entry, LAST on the last. *)
let rec push s ch e =
  match e.e with
  | Concat l when chunks e.width > 1 ->
      (* a word at a time: each word's temp is free after its PUSH *)
      let n = chunks e.width in
      let pv = concat_prep s ~inv:false l in
      List.iter
        (fun j ->
          let last = j = n - 1 in
          match concat_word s ~inv:false pv e.width j (fun () -> List.hd (group s 1)) with
          | `Zero -> imm s (I.Ipush { imm = 0; ch; j; last })
          | `Const c -> imm s (I.Ipush { imm = c; ch; j; last })
          | `Reg d -> run s (I.Push { a = I.Reg d; ch; j; last; inv = false }))
        (List.init n Fun.id)
  | _ -> push1 s ch e

and push1 s ch e =
  let v = eval s e in
  let n = chunks e.width in
  let v = match v.k with Regs { off; _ } when off <> 0 -> materialize s v | _ -> v in
  let v = match v.k with Bit { src = I.Flag _; _ } | Bits _ | Regs _ -> v | Bit c -> { v with k = Bit (flag_value s c) } in
  List.iter
    (fun j ->
      let last = j = n - 1 in
      match v.k with
      | Bits b -> imm s (I.Ipush { imm = word_of_const b j; ch; j; last })
      | Regs { inv; _ } -> run s (I.Push { a = I.Reg (word v j); ch; j; last; inv })
      | Bit { src = I.Flag f; inv } -> run s (I.Push { a = I.Flg f; ch; j; last; inv })
      | Bit _ -> assert false)
    (List.init n Fun.id)

(* pop ch ~into:x: a POP per var word or flag, WAIT on the first, LAST on the last. *)
let pop s ch dst =
  let env = s.env in
  let parts = match dst.e with Concat l -> l | _ -> [ dst ] in
  let pieces =
    snd
      (List.fold_left
         (fun (lo, acc) p ->
           let lo = lo - p.width in
           match p.e with
           | Reg (_, _, id) when p.width = 1 -> (lo, acc @ [ (I.Flg (flag_of env id), lo, 1) ])
           | Reg (_, _, id) -> (lo, acc @ List.mapi (fun k r -> (I.Reg r, lo + (16 * k), wk p.width k)) (words_of env id))
           | _ -> unsupported "pop into %s" (Irshow.expr p))
         (dst.width, []) parts)
  in
  let n = List.length pieces in
  List.iteri
    (fun i (d, bit, w) -> run s (I.Pop { d; ch; j = bit / 16; last = i = n - 1; wait = i = 0; k = bit mod 16; w })) pieces

(* A 1-bit value as a condition for BR (a flag temp if computed). *)
let cond s e = keep_flag s (as_bit s (eval s e))

(* A value in registers of its own (consecutive, from bit 0), held to the
   end of the session: for the bit unit and the timers, which read it in
   place. *)
let regs s e =
  let v = eval s e in
  let v = whole s v in
  (* they read whole words: a low slice (its register's bits above it not
     0) is moved (masked) into a temp first, as for IMM CMP *)
  let rec narrowed (x : Protodsl.Ir.expr) = match x.e with Select (a, hi, 0) -> hi + 1 < a.width | Op ("~:", [ a ]) -> narrowed a | _ -> false in
  let v =
    match v.k with
    | Regs _ when narrowed e && v.w mod 16 <> 0 ->
        let g = group s (chunks v.w) in
        moves s v g;
        { v with k = Regs { regs = g; off = 0; inv = false } }
    | _ -> v
  in
  match keep s v with { k = Regs { regs; _ }; _ } -> regs | _ -> assert false

(* A 1-bit or multi-bit value, for an item that sends it: a flag, a
   register list, or a constant. *)
let operand s e =
  let v = eval s e in
  match v.k with
  | Bits _ -> v
  | Bit c -> { v with k = Bit (flag_value s c) }
  | Regs { off = 0; inv = true; regs = I.R b :: _ } when b < Ops.virt -> v (* a var, complemented: DATA INV *)
  | Regs _ -> keep s (whole s v)
