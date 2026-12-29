(* Watched conditions into entries of the barrel chip's condition unit
   (hw/src/cond.ml, the spec of record; Bisa section 1). Shared by the
   compiler (compile/barrel_lower.ml, which emits the entries' use and
   configuration) and the checker (barrel_model.ml, which counts them), so
   the two count the same entries.

   An entry: 2 sources (a pin's synchronised level, a soft flag, another
   entry's out), a 16-bit LUT over (a, a', b, b') (a' the previous
   cycle's), a mode (plain; held: f stable for thr * u + 1 cycles) and a
   12-bit threshold counted in ticks of u = 1, 16 or 256 cycles (the tick
   select, cond.ml section 1: exact, the prescaler restarts with the
   run). Entries 0-3 have the counter (and the stamp and the
   filter, unused here), so a held entry, and a net (a port's clock or
   rnet: bchip's nets are the L of entries 0-3, no lag), must be one of them.

   A condition (a 1-bit expression of [is], [rises], [falls], [stable],
   1-bit vars and [&:] [|:] [^:] [~:]) becomes a tree of entries:
   - a sub-expression over at most 2 sources is one LUT; over more, its
     operands are entries of their own (one cycle a hop);
   - [stable c ~for_:n] is a held entry with L = c and a held time h = n
     - 1 = thr * u: the smallest u of 1, 16, 256 with h / u <= 4095, thr =
     h / u; a remainder (h mod u, or past 4095 x 256) is a chained held
     entry of its own ([pieces]; stable (stable c a) b = stable c (a + b -
     1)), at most 4 entries a [stable] (r4-casc: with the package's
     "cascade", a cascade pair where it takes fewer entries, [chain];
     r3-g: one past a single entry
     that a wait watches alone is counted in software from 1 or 2
     entries, [long_stable]); a run-time length is one held
     entry whose thr the code writes as the watching step starts (u = 1,
     capped at 4095; over 12 bits, r3-de: its tick select too, the
     smallest u that fits, thr = (len - 1) / u, written once in the
     pre-run when params alone make it, else when it changes);
   - [stable (is p high) n |: stable (is p low) n] (p unchanged for n
     samples) is one held entry over a = a', thr = n - 2;
   - a 1-bit var is a soft flag (the code mirrors every store into it; a
     store restarts the held entries that read it: a CLR of their
     counters, as proto.mli's stable has it).
   Exact timing (cond.ml section 2): an entry's out is its condition [d +
   1] cycles late, d its sources' (a pin: 2, the synchroniser; a flag:
   1 after its SFLG's W; an entry: its own); so a condition over pins
   only is 3 cycles late, each hop above adds 1. A held entry's out is
   exactly [stable] of its input, that late. *)
open Ir

exception Unsupported of string

let unsupported fmt = Printf.ksprintf (fun s -> raise (Unsupported s)) fmt

type src = Pin of pin | Flag of int (* var id *) | Ent of int | Zero
type mode = Plain | Held | Count_to (* r3-g: count-to (out = cnt >= thr), a long stable's period count *)
type thr = Static of int | Runtime of expr (* the length; thr = its value - 1 *)

type entry = {
  a : src;
  b : src;
  lut : int;
  mode : mode;
  thr : thr;
  tick : int; (* the tick select ts: u = 1, 16, 256 (cond.ml); 3: the cascade's high entry *)
  restarts : int list; (* vars whose store zeroes this entry's counter *)
  pair : int;
      (* r4-casc: 0, or a cascade pair's code (its low and its high: the
         image puts them at k, k + 1, shared only together) *)
  filt : int;
      (* r4-netf: the filter's N (cond.ml: 1 none); a net of a clock we
         follow on an open-drain pin under netf, in an entry with the
         filter (0 .. the package's cond_filters - 1) *)
}

let entries = 8
let low_entries = 4 (* with counter, stamp and filter; the nets *)
let max_thr = 4095
let max_len = max_thr + 1 (* one held entry, u = 1 *)
let ticks = [ (0, 1); (1, 16); (2, 256) ] (* ts, u: the chip's tick 8 (Cond.tick_unit) *)

(* a held time h (cycles) as chained held entries' (thr, ts), exact: the
   smallest tick whose thr fits, the rest after it *)
let rec pieces h =
  if h <= 0 then []
  else
    let ts, u = match List.find_opt (fun (_, u) -> h / u <= max_thr) ticks with Some t -> t | None -> List.nth ticks (List.length ticks - 1) in
    let thr = min max_thr (h / u) in
    (thr, ts) :: pieces (h - (thr * u))

(* r4-casc: the counter cascade (cond.ml section 1, the package's
   "cascade"): a held entry L (thr B, tick u) and the next entry H (thr
   A, ts 3) over the same input: L restarts at B and wraps, H counts its
   wraps, so H's out is the input stable for (A x 4096 - B) x u + 1
   cycles. A held time h as such a pair (k = h / u ticks, k past one
   entry's 4095) and the rest h mod u as [pieces] chained after it; a
   chain is [Single (thr, ts)] and [Pair] pieces *)
let cascade = Chip_pkg.Pkg.has Chip_pkg.Pkg.current "cascade"

(* r4-netf: the nets of filtered entries carry f (cond.ml [netf]); a
   clock we follow on an open-drain pin (I2C's SCL) is read through
   [od_filt] cycles of the filter: pulses up to 3 cycles (50 ns, UM10204
   t_SP) are dropped, the net is N cycles later than the pin's *)
let netf = Chip_pkg.Pkg.has Chip_pkg.Pkg.current "netf" && Chip_pkg.Pkg.current.cond_filters > 0
let od_filt = 4

(* the filter of a followed clock's net (the compiler's and the checker's) *)
let clock_filt (clock : pin) = if netf && clock.kind = Open_drain then od_filt else 1
let pair_max = max_thr * 4096 (* ticks of u in a pair: A <= 4095 *)

type piece = Single of int * int | Pair of { lo_thr : int; ts : int; hi_thr : int }

let entries_of ps = List.fold_left (fun n p -> n + match p with Single _ -> 1 | Pair _ -> 2) 0 ps

let chain h =
  let plain = List.map (fun (thr, ts) -> Single (thr, ts)) (pieces h) in
  if not cascade then plain
  else
    let pairs =
      List.filter_map
        (fun (ts, u) ->
          let k = h / u in
          if k <= max_thr || k > pair_max then None
          else
            let a = (k + 4095) / 4096 in
            Some (Pair { lo_thr = (a * 4096) - k; ts; hi_thr = a } :: List.map (fun (thr, ts) -> Single (thr, ts)) (pieces (h - (k * u)))))
        ticks
    in
    List.fold_left (fun best c -> if entries_of c < entries_of best then c else best) plain pairs

(* r3-g: a long [stable] a wait lowers in software (barrel_lower
   [soft_stable]; below, [long_stable]) *)
type long =
  | Lvar of { p : int; y : int; n : int } (* over vars only: P pulses every [var_period] of the run, Y counts them *)
  | Lpin of { h : int; n : int } (* over pins: H = held [long_thr] ticks of 256, its stamp and counter *)
(* /r3-g *)

type t = {
  mutable es : entry list; (* index order *)
  mutable net : int list; (* entries that are nets *)
  mutable fired : int list; (* entries whose fired bit the code uses (owned by its thread) *)
  mutable flags : int list; (* var ids read, soft flag order *)
  mutable longs : (expr * long) list; (* r3-g: the long stables lowered in software *)
}

let create () = { es = []; net = []; fired = []; flags = []; longs = [] }
let size t = List.length t.es
let entry t i = List.nth t.es i

let src_key = function Pin p -> `P p.pin_id | Flag v -> `F v | Ent e -> `E e | Zero -> `Z
let key e = (src_key e.a, src_key e.b, e.lut, e.mode, e.thr, e.tick, List.sort compare e.restarts, e.pair, e.filt)

let add t e =
  let k = key e in
  let rec ix i = function [] -> None | x :: r -> if key x = k then Some i else ix (i + 1) r in
  match ix 0 t.es with
  | Some i -> i
  | None ->
      t.es <- t.es @ [ e ];
      List.length t.es - 1

(* does an entry need entries 0-3 *)
let low t i = (entry t i).mode <> Plain || List.mem i t.net || (entry t i).filt > 1

(* ---------------- Boolean functions over (a, a', b, b') ---------------- *)

(* a function of its sources' current and previous values *)
type fn = { srcs : src list; f : (src -> bool -> bool) -> bool (* look s prev *) }

let same a b = src_key a = src_key b
let union a b = List.fold_left (fun acc s -> if List.exists (same s) acc then acc else acc @ [ s ]) a b
let leaf ?(prev = false) s = { srcs = [ s ]; f = (fun look -> look s prev) }
let const v = { srcs = []; f = (fun _ -> v) }
let fnot x = { x with f = (fun l -> not (x.f l)) }
let lift2 op x y = { srcs = union x.srcs y.srcs; f = (fun l -> op (x.f l) (y.f l)) }

(* the LUT: bit {b', b, a', a} (cond.ml section 1) *)
let lut_of (x : fn) =
  let a, b = match x.srcs with [] -> (Zero, Zero) | [ a ] -> (a, Zero) | [ a; b ] -> (a, b) | _ -> assert false in
  let v = ref 0 in
  for idx = 0 to 15 do
    let bit j = (idx lsr j) land 1 = 1 in
    let look s prev = if same s a && a <> Zero then bit (if prev then 1 else 0) else if same s b && b <> Zero then bit (if prev then 3 else 2) else false in
    if x.f look then v := !v lor (1 lsl idx)
  done;
  (a, b, !v)

let plain t (x : fn) =
  let a, b, lut = lut_of x in
  add t { a; b; lut; mode = Plain; thr = Static 0; tick = 0; restarts = []; pair = 0; filt = 1 }

(* x as an entry's out *)
let as_ent t (x : fn) =
  match x.srcs with
  | [ (Ent _ as s) ] when lut_of x = (s, Zero, 0xAAAA) -> s
  | _ -> Ent (plain t x)

let rec vars (x : expr) =
  match x.e with
  | Reg ((Var | Result), _, id) -> [ id ]
  | Op (_, l) -> List.concat_map vars l
  | Stable (c, _) -> vars c
  | _ -> []

let flag t id = if not (List.mem id t.flags) then t.flags <- t.flags @ [ id ]

let rec comb t (x : expr) : fn =
  match x.e with
  | Is (p, High) -> leaf (Pin p)
  | Is (p, (Low | Released)) -> fnot (leaf (Pin p)) (* Released reads as not high, as the interpreter's [is] *)
  | Rises p -> lift2 ( && ) (leaf (Pin p)) (fnot (leaf ~prev:true (Pin p)))
  | Falls p -> lift2 ( && ) (fnot (leaf (Pin p))) (leaf ~prev:true (Pin p))
  | Reg ((Var | Result | Shared (* lx-data: the program's flag *)), _, id) when x.width = 1 ->
      flag t id;
      leaf (Flag id)
  | Reg (Param, n, _) -> unsupported "a param (%s) in a watched condition: store it into a 1-bit var first" n
  | Const "1" -> const true
  | Const "0" -> const false
  | Op ("|:", [ { e = Stable ({ e = Is (p, l1); _ }, Cycles n1); _ }; { e = Stable ({ e = Is (q, l2); _ }, Cycles n2); _ } ])
    when p.pin_id = q.pin_id && n1 = n2 && n1 >= 2 && (l1 = High) <> (l2 = High) ->
      (* stable (is p high) n |: stable (is p low) n: p unchanged over n
         samples, a held entry over "a = a'" (n - 1 cycles of it; held
         time n - 2) *)
      leaf (held_chain t (lift2 ( = ) (leaf (Pin p)) (leaf ~prev:true (Pin p))) (n1 - 2) [] ~what:(Printf.sprintf "unchanged for %d cycles" n1))
  | Op ("~:", [ y ]) when x.width = 1 -> fnot (comb t y)
  | Op (("&:" | "|:" | "^:") as o, l) when x.width = 1 && l <> [] ->
      let op = match o with "&:" -> ( && ) | "|:" -> ( || ) | _ -> ( <> ) in
      List.fold_left (fun acc y -> join t op acc (comb t y)) (comb t (List.hd l)) (List.tl l)
  | Stable (c, len) -> leaf (stable t c len)
  | Has_data _ | Has_room _ -> unsupported "a has_data / has_room under ~:, or combined with other inputs by &: or ^: (the condition unit has no channel sources: a watched channel term is one |: term of the condition; ~: has_data q is not has_room q)"
  | _ -> unsupported "a watched condition over %s (store it into a 1-bit var first)" (match x.e with Op (o, _) -> o | Mux _ -> "mux" | Select _ -> "a bit select" | _ -> "a wide value")

(* two operands into at most 2 sources: the wider ones become entries *)
and join t op x y =
  let n a b = List.length (union a.srcs b.srcs) in
  if n x y <= 2 then lift2 op x y
  else
    let ex () = leaf (as_ent t x) and ey () = leaf (as_ent t y) in
    if List.length x.srcs >= List.length y.srcs && n (ex ()) y <= 2 then lift2 op (ex ()) y
    else if n x (ey ()) <= 2 then lift2 op x (ey ())
    else if n (ex ()) y <= 2 then lift2 op (ex ()) y
    else lift2 op (ex ()) (ey ())

(* x held for h cycles (out = x stable for h + 1): [pieces] chained, the
   first entry restarted by a store into [restarts] (a later one's input
   falls with it) *)
and held_chain t (x : fn) h restarts ~what : src =
  let ps = chain h in
  if entries_of ps > low_entries then
    unsupported "%s: %d held entries chained (at most %d x %d cycles each%s); the condition unit has %d with a counter (a wait on such a stable alone, no timeout or ~elapsed, is lowered in software)" what (entries_of ps) max_thr
      (snd (List.nth ticks (List.length ticks - 1)))
      (if cascade then Printf.sprintf ", a cascade pair %d x 256" pair_max else "")
      low_entries;
  let held restarts (x : fn) p =
    let a, b, lut = lut_of x in
    match p with
    | Single (thr, tick) -> Ent (add t { a; b; lut; mode = Held; thr = Static thr; tick; restarts; pair = 0; filt = 1 })
    | Pair { lo_thr; ts; hi_thr } ->
        (* r4-casc: both at once, adjacent (an equal pair: both shared) *)
        let code = 1 + ts + (4 * lo_thr) + (4 * 4096 * hi_thr) in
        let lo = { a; b; lut; mode = Held; thr = Static lo_thr; tick = ts; restarts; pair = code; filt = 1 } in
        let hi = { lo with thr = Static hi_thr; tick = 3 } in
        let rec find i = function
          | x :: (y :: _ as r) -> if key x = key lo && key y = key hi then Some (i + 1) else find (i + 1) r
          | _ -> None
        in
        (match find 0 t.es with
        | Some i -> Ent i
        | None ->
            t.es <- t.es @ [ lo; hi ];
            Ent (List.length t.es - 1))
  in
  match ps with
  | [] -> as_ent t x
  | p0 :: rest -> List.fold_left (fun e p -> held [] (leaf e) p) (held restarts x p0) rest

(* [stable c ~for_:len]: a held entry (chained: a remainder, or past 4095 x 256) *)
and stable t c len : src =
  let fc = comb t c in
  let base = if List.length fc.srcs <= 2 then fc else leaf (as_ent t fc) in
  let restarts = vars c in
  match len with
  | Cycles n when n <= 1 -> as_ent t base
  | Cycles n -> held_chain t base (n - 1) restarts ~what:(Printf.sprintf "stable for %d cycles" n)
  | Cycles_of (e, _) ->
      let a, b, lut = lut_of base in
      Ent (add t { a; b; lut; mode = Held; thr = Runtime e; tick = 0; restarts; pair = 0; filt = 1 })

(* r3-g: a long [stable c ~for_:n] (held time n - 1 past one entry's
   4095 x 256) watched by a wait alone: entries the code reads (barrel_lower
   [soft_stable] counts the rest in software, exact):
   - over vars only (c changes only at this thread's stores, which restart
     it), n <= [var_max]: P, held over c & ~P (u = 1, thr [var_period] - 2):
     a pulse every [var_period] cycles of the run (out at run m x 4096 - 2,
     then 2 cycles low; the run's phase restarts with each store), and Y,
     count-to over P's out (cnt = the pulses since the store, from 2 cycles
     after each). Both restart at a store into c's vars (a CLR of their
     counters, and of P's fired). A wait reads P's stamp (CIN: the latest
     pulse) and Y: the run at that pulse is Y x 4096 - 2.
   - otherwise (pins, past a chain of 4 held entries: [soft_pins_from]): H, held over c (u = 256, thr [long_thr]): H rises at
     run [long_thr] x 256; its stamp is when, its counter the run / 256
     (saturating at 4095: a run longer than 4095 x 256 + 255 cycles as the
     wait starts counts as that long); a break restarts H, and the wait
     restarts with it.
   Their keys are their own (P reads itself), so another use shares them
   only through [longs]. *)
let var_period = 4096
let var_max = (max_thr * var_period) - 1 (* n + 1 <= 4095 x 4096: Y does not saturate before the deadline *)
let long_thr = 128 (* H: 32768 cycles, past the software's chunk (16384) and a check *)
let one_max = max_thr * 256

let rec has_pin (x : expr) =
  match x.e with
  | Is _ | Rises _ | Falls _ | Stable _ -> true
  | Op (_, l) | Concat l -> List.exists has_pin l
  | Mux (s, l) | Shift (s, l) -> List.exists has_pin (s :: l)
  | Select (a, _, _) -> has_pin a
  | _ -> false

let long_of t (x : expr) = List.assoc_opt x t.longs

(* over pins, the software's only past what a chain of held entries can
   hold (a chain is exact whatever the run as the wait starts; software
   past 4095 x 256 + 255 of it is late); a test lowers it *)
let soft_pins_from = ref (low_entries * one_max)

let long_stable t (x : expr) =
  match x.e with
  | Stable (c, Cycles n) when n - 1 > one_max && (not (has_pin c) || n - 1 > !soft_pins_from) -> (
      match long_of t x with
      | Some l -> Some l
      | None ->
          let fc = comb t c in
          let restarts = vars c in
          let l =
            if (not (has_pin c)) && restarts <> [] && n <= var_max then (
              let base = if List.length fc.srcs <= 1 then fc else leaf (as_ent t fc) in
              let p = size t in
              let a, b, lut = lut_of (lift2 ( && ) base (fnot (leaf (Ent p)))) in
              t.es <- t.es @ [ { a; b; lut; mode = Held; thr = Static (var_period - 2); tick = 0; restarts; pair = 0; filt = 1 } ];
              let y = size t in
              t.es <- t.es @ [ { a = Ent p; b = Zero; lut = 0xAAAA; mode = Count_to; thr = Static max_thr; tick = 0; restarts; pair = 0; filt = 1 } ];
              Lvar { p; y; n })
            else
              let base = if List.length fc.srcs <= 2 then fc else leaf (as_ent t fc) in
              let a, b, lut = lut_of base in
              let h = size t in
              t.es <- t.es @ [ { a; b; lut; mode = Held; thr = Static long_thr; tick = 2; restarts; pair = 0; filt = 1 } ];
              Lpin { h; n }
          in
          let k = match l with Lvar { p; _ } -> p | Lpin { h; _ } -> h in
          if not (List.mem k t.fired) then t.fired <- t.fired @ [ k ];
          t.longs <- t.longs @ [ (x, l) ];
          Some l)
  | _ -> None

(* the P entries a store into var [id] clears the fired bit of (a pulse in
   the store's cycle sets it again: the code checks, barrel_lower) *)
let restarted_fired t id =
  List.filter_map (fun (_, l) -> match l with Lvar { p; _ } when List.mem id (entry t p).restarts -> Some p | _ -> None) t.longs
(* /r3-g *)

(* ---------------- Uses ---------------- *)

(* an edge outside every [stable]: the condition is a pulse; the code
   waits on its fired bit (cleared as the watching step starts) *)
let rec has_edge (x : expr) =
  match x.e with
  | Rises _ | Falls _ -> true
  | Op (_, l) -> List.exists has_edge l
  | _ -> false

(* r4-fuzzfix (fuzz D8): false whenever no edge holds (edges under &: and
   |: only, each |: arm a pulse): its fired bit alone is exact. A
   condition with an edge that is not a pulse ([~: rises i], [rises i |:
   is j high]) may hold as its step starts, where the fired bit (a rise of
   the entry's out) never sets: the code reads its level first. *)
let rec pulse (x : expr) =
  match x.e with
  | Rises _ | Falls _ -> true
  | Op ("&:", l) -> List.exists pulse l
  | Op ("|:", l) -> List.for_all pulse l
  | _ -> false

(* a waited condition whose code reads its level before the fired bit
   (barrel_lower's wait: EVT, BNEI; barrel_model counts the 2 ops) *)
let level_first (x : expr) = has_edge x && not (pulse x)

(* how the barrel sees a condition *)
type use =
  | Always
  | Never
  | Pin_low of pin (* Bisa.src_pin_low: no entry *)
  | Level of int
  | Fired of int (* the entry's sticky rise *)

let use ?(fired = false) t (x : expr) =
  match x.e with
  | Const "1" -> Always
  | Const "0" -> Never
  | Is (p, (Low | Released)) when not fired -> Pin_low p
  | _ ->
      let fx = comb t x in
      let e = match as_ent t fx with Ent e -> e | _ -> assert false in
      if fired || has_edge x then (
        if not (List.mem e t.fired) then t.fired <- t.fired @ [ e ];
        Fired e)
      else Level e

(* the || terms of a condition (has_data / has_room terms are barrel sources) *)
let rec or_terms (x : expr) = match x.e with Op ("|:", l) when x.width = 1 -> List.concat_map or_terms l | _ -> [ x ]
let is_chan (x : expr) = match x.e with Has_data _ | Has_room _ -> true | _ -> false

(* a port net (a clock we follow, a pin a tx port reads): a plain copy
   (r4-netf: through the N-cycle filter, [filt]; bchip's nets carry its f) *)
let net ?(filt = 1) t (p : pin) =
  let e =
    if filt = 1 then plain t (leaf (Pin p))
    else
      let a, b, lut = lut_of (leaf (Pin p)) in
      add t { a; b; lut; mode = Plain; thr = Static 0; tick = 0; restarts = []; pair = 0; filt }
  in
  if not (List.mem e t.net) then t.net <- t.net @ [ e ];
  e

(* the held entries a store into var [id] restarts *)
let restarted t id = List.concat (List.mapi (fun i e -> if List.mem id e.restarts then [ i ] else []) t.es)

(* the entries with a run-time length under entry [i] (written as the step starts) *)
let rec runtime t i =
  let e = entry t i in
  let sub = function Ent j -> runtime t j | _ -> [] in
  (match e.thr with Runtime x -> [ (i, x) ] | Static _ -> []) @ sub e.a @ sub e.b

let runtime_of_use t = function Level i | Fired i -> runtime t i | _ -> []

(* entries needing 0-3 *)
let lows t = List.filter (low t) (List.init (size t) Fun.id)

(* the condition-unit part of a WAIT's condition (its || terms that are
   not channel sources) *)
let wait_cond (x : expr) =
  match List.filter (fun y -> not (is_chan y)) (or_terms x) with [] -> None | [ c ] -> Some c | c :: _ as l -> Some { c with e = Op ("|:", l) }

(* r4-fuzzfix (fuzz D10): a WAIT has 2 sources; a timer (a timeout, a
   wide ~elapsed's chunks) takes one. The condition unit's part of a
   waited condition is one, each channel term one. The limit's one
   definition: the compiler (barrel_lower's wait) and the checker
   (barrel_model) call it. *)
let wait_sources (x : expr) = (match wait_cond x with Some _ -> 1 | None -> 0) + List.length (List.filter is_chan (or_terms x))

let check_wait ~timer (x : expr) =
  let n = wait_sources x and room = if timer then 1 else 2 in
  if n > room then
    unsupported "a wait%s on %d sources (a condition and channel terms); a WAIT has 2%s" (if timer then " with a timeout (or an ~elapsed over 16 bits)" else "") n
      (if timer then ", and its timer takes one" else "")

(* ---------------- A process's conditions, before its code ---------------- *)

(* Every condition a process watches, as its code uses them: a wait's
   ([wait_cond]), a machine's ~on ([~fired]), a stream's [~until], and
   the edges and stables read in expressions (their levels). Built
   before the code, so a store into a var knows its soft flag and the
   held entries it restarts wherever it comes. *)
let arms = function
  | Expect (_, l) | By_receiver l | Wait (_, _, _, l) | Crc { over = l; _ } -> [ l ]
  | Stuffed { over; else_; _ } | Chars { over; else_; _ } -> over :: Option.to_list else_
  | Stream { else_ = Some l; _ } -> [ l ]
  | Receive (_, Some { else_; _ }, f) -> [ f; else_ ]
  | Monitored { over; else_ } -> [ over; else_ ]
  | Arbitration { over; _ } -> [ over ]
  | Branch (_, a, b) -> [ a; b ]
  | Send (_, f) | Receive (_, None, f) -> [ f ]
  | Machine { states; _ } -> List.map snd states
  | Timed { step; else_; _ } -> [ [ step ]; else_ ] (* lx-timing *)
  (* lx-data *)
  | Feed { over; _ } -> [ over ]
  | Acc_check { else_ = Some l; _ } -> [ l ]
  | Repeat { body; _ } -> [ body ]
  (* /lx-data *)
  | _ -> []

let plain_exprs = function
  | Field { x; bits; into; _ } -> (x :: Option.to_list bits) @ Option.to_list into
  | Expect (c, _) | Reserved c | Skip c -> [ c ]
  | Stream { words; count; _ } -> Option.to_list words @ Option.to_list count
  | Crc { ok; _ } | Chars { ok; _ } -> Option.to_list ok
  | Stuffed { value; _ } -> Option.to_list value
  | Arbitration { won; _ } -> [ won ]
  | Branch (c, _, _) -> [ c ]
  | Assign (_, x) | Pop (_, x) | Push (_, x) -> [ x ]
  | Wait (_, _, el, _) -> Option.to_list el
  | _ -> []

let rec reads (x : expr) =
  match x.e with
  | Rises _ | Falls _ | Stable _ -> [ x ]
  | Op (_, l) | Concat l -> List.concat_map reads l
  | Mux (s, l) | Shift (s, l) -> List.concat_map reads (s :: l)
  | Select (a, _, _) -> reads a
  | _ -> []

let prescan t (p : process) =
  let rec node n =
    (match n with
    (* r3-g: a long stable alone, no timeout or ~elapsed: in software *)
    | Wait (c, None, None, _) when long_stable t c <> None -> ()
    (* /r3-g *)
    | Wait (c, _, _, _) -> Option.iter (fun c -> ignore (use t c)) (wait_cond c)
    | Machine { on; _ } -> List.iter (fun (c, _) -> if not (is_chan c) then ignore (use ~fired:true t c)) on
    | Stream { until = Some u; _ } when not (is_chan u) -> ignore (use t u)
    | _ -> ());
    List.iter (fun x -> List.iter (fun y -> ignore (use t y)) (reads x)) (plain_exprs n);
    (* lx-data: a 1-bit shared var's writer mirrors its stores into the
       program's soft flag (barrel_image shares it), for the threads that wait on it *)
    (match n with
    | Assign (d, _) | Pop (_, d) ->
        let rec parts (d : expr) = match d.e with Concat l -> List.concat_map parts l | _ -> [ d ] in
        List.iter (fun (q : expr) -> match q.e with Reg (Shared, _, id) when q.width = 1 -> flag t id | _ -> ()) (parts d)
    | _ -> ());
    (* /lx-data *)
    List.iter (List.iter node) (arms n)
  in
  List.iter (fun (tr : transaction) -> List.iter node tr.body) p.transactions
