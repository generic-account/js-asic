open Ir

let err fmt = Printf.ksprintf invalid_arg fmt

(* ---------------- Expressions: Hardcaml's Comb.Make over the IR ---------------- *)

type t = Ir.expr

let rec show x =
  match x.e with
  | Reg (_, n, _) -> n
  | Const b -> Printf.sprintf "%d'b%s" x.width b
  | Op (op, [ a; b ]) -> Printf.sprintf "(%s %s %s)" (show a) op (show b)
  | Op (op, l) -> op ^ "(" ^ String.concat ", " (List.map show l) ^ ")"
  | Mux (s, l) -> "mux " ^ show s ^ " [" ^ String.concat "; " (List.map show l) ^ "]"
  | Select (a, hi, lo) -> Printf.sprintf "%s.:[%d, %d]" (show a) hi lo
  | Concat l -> "(" ^ String.concat " @: " (List.map show l) ^ ")"
  | Is (p, _) -> "is " ^ p.pin_name
  | Rises p -> "rises " ^ p.pin_name
  | Falls p -> "falls " ^ p.pin_name
  | Stable (c, _) -> "stable " ^ show c
  | Has_room c -> "has_room " ^ c.chan_name
  | Has_data c -> "has_data " ^ c.chan_name
  | Drive_value i -> Printf.sprintf "driver %d value" i
  | Drive_enable i -> Printf.sprintf "driver %d enable" i
  | Pin_in _ -> "pin_in"

let mk e width = { e; width }

module Prims = struct
  type t = Ir.expr

  let sexp_of_t x = Sexplib0.Sexp.Atom (show x)
  let equal = ( = )
  let empty = mk (Concat []) 0
  let is_empty x = x.width = 0
  let width x = x.width
  let to_string = show

  let of_constant c =
    mk (Const (Hardcaml.Constant.to_binary_string c)) (Hardcaml.Constant.width c)

  let to_constant x =
    match x.e with
    | Const b -> Hardcaml.Constant.of_binary_string b
    | _ -> err "%s is not a constant" (show x)

  let concat_msb l =
    let w = List.fold_left (fun w x -> w + x.width) 0 l in
    let const x = match x.e with Const b -> Some b | _ -> None in
    if l <> [] && List.for_all (fun x -> const x <> None) l then mk (Const (String.concat "" (List.filter_map const l))) w
    else mk (Concat l) w
  let select x hi lo = mk (Select (x, hi, lo)) (hi - lo + 1)
  let ( -- ) x _ = x
  let op w name l = mk (Op (name, l)) w
  let ( &: ) a b = op a.width "&:" [ a; b ]
  let ( |: ) a b = op a.width "|:" [ a; b ]
  let ( ^: ) a b = op a.width "^:" [ a; b ]
  let ( ~: ) a = op a.width "~:" [ a ]
  let mux s l = mk (Mux (s, l)) (List.hd l).width
  let ( +: ) a b = op a.width "+:" [ a; b ]
  let ( -: ) a b = op a.width "-:" [ a; b ]
  let ( *: ) a b = op (a.width + b.width) "*:" [ a; b ]
  let ( *+ ) a b = op (a.width + b.width) "*+" [ a; b ]
  let ( ==: ) a b = op 1 "==:" [ a; b ]
  let ( <: ) a b = op 1 "<:" [ a; b ]
end

include (Hardcaml.Comb.Make (Prims) : Hardcaml.Comb.S with type t := t)

type width = { n : int; depth : int option }

let bits ?depth n =
  if n <= 0 then err "bits %d: a width is at least 1" n;
  Option.iter (fun d -> if d < 1 then err "bits ~depth:%d: at least 1 word" d) depth;
  { n; depth }
let id = ref 0
let reg kind name w = incr id; mk (Reg (kind, name, !id)) w
let const_value x = match x.e with Const b when String.length b < 62 -> Some (int_of_string ("0b" ^ b)) | _ -> None
let is_const x = match x.e with Const _ -> true | _ -> false
let one_bit what c = if width c <> 1 then err "%s: %s is %d bits, not 1" what (show c) (width c)
let const what c = if not (is_const c) then err "%s %s: not a constant" what (show c)


(* ---------------- Time ---------------- *)

type time = Ir.time

let nonneg what n = if n < 0 then err "%s %d: a time is not negative" what n
let ns n = nonneg "ns" n; Cycles ((n * 60 + 999) / 1000)
let us n = nonneg "us" n; ns (n * 1_000)
let ms n = nonneg "ms" n; ns (n * 1_000_000)
let cycles n = nonneg "cycles" n; Cycles n

let rec minimum = function
  | Cycles n -> Some n
  | Cycles_of (_, bound) -> Option.bind bound minimum

let shortest floor t = Option.map (max floor) (minimum t)

let cycles_of ?min x =
  if width x = 0 then err "cycles_of: 0 bits";
  match const_value x, min with
  | Some k, None -> Cycles k
  | Some k, Some (Cycles m) -> Cycles (max k m)
  | _ -> Cycles_of (x, min)

let at_least n what = function
  | Cycles k when k < n -> err "%s: %d cycles; at least %d" what k n
  | _ -> ()

(* ---------------- Pins, conditions, FIFOs ---------------- *)

type 'can pin = Ir.pin
type 'can pin_kind = Ir.pin_kind

let input = Input
let output = Output
let open_drain = Open_drain
let inout = Inout

type 'can level = Ir.level

let low = Low
let high = High
let released = Released

let members p = match p.kind with Lanes pins -> pins | _ -> [ p ]

let lanes pins =
  match List.concat_map members pins with
  | [] -> err "lanes: no pins"
  | pins -> incr id; { pin_name = "lanes"; pin_id = !id; kind = Lanes pins }

let single what p = match p.kind with Lanes _ -> err "%s: lanes are only for line data" what | _ -> ()

let is p l = single "is" p; mk (Is (p, l)) 1
let rises p = single "rises" p; mk (Rises p) 1
let falls p = single "falls" p; mk (Falls p) 1
(* A watched condition: what the engine's condition unit checks every
   cycle. Pins, edges, has_data, has_room, stable timers and 1-bit registers,
   combined with &: |: ^: ~:, at most 4 of them. *)
let max_inputs = 4
let max_timers = 6

let watched what c =
  one_bit what c;
  let rec inputs x =
    match x.e with
    | Op (("&:" | "|:" | "^:" | "~:"), l) -> List.concat_map inputs l
    | Const _ -> []
    | Is (p, _) -> [ is p high ]
    | Rises _ | Falls _ | Has_data _ | Has_room _ | Stable _ -> [ x ]
    | Reg _ when x.width = 1 -> [ x ]
    | _ ->
        err "%s %s: a watched condition is pins, edges, has_data, has_room, stable and 1-bit vars with &: |: ^: ~: (store anything else in a 1-bit var first)"
          what (show x)
  in
  let n = List.length (List.sort_uniq compare (inputs c)) in
  if n > max_inputs then err "%s %s: %d inputs; a watched condition has at most %d" what (show c) n max_inputs

let stable c ~for_ = watched "stable" c; at_least 1 "stable ~for_" for_; mk (Stable (c, for_)) 1

type 'dir channel = Ir.channel

let has_room ch = mk (Has_room ch) 1
let has_data ch = mk (Has_data ch) 1

(* ---------------- Nodes ---------------- *)

(* A node is a list of IR nodes, so [seq] is just concatenation. *)
type ('k, 's, 'e) node = Ir.node list
type ('s, 'e) item = ([ `Item ], 's, 'e) node
type ('s, 'e) step = ([ `Step ], 's, 'e) node
type no_machine = |

let flat = List.concat

(* The nodes directly inside [n]. *)
let inside = function
  | Expect (_, l) | By_receiver l | Wait (_, _, _, l) | Crc { over = l; _ } -> l
  | Stuffed { over; else_; _ } | Chars { over; else_; _ } -> over @ Option.value else_ ~default:[]
  | Monitored { over; else_ } -> over @ else_
  | Arbitration { over; _ } -> over
  | Branch (_, a, b) -> a @ b
  | Send (_, f) | Receive (_, _, f) -> f
  | Machine { states; _ } -> List.concat_map snd states
  | _ -> []

(* The frame items directly inside an item (not its ~else_ steps). *)
let sub_items = function
  | By_receiver l | Crc { over = l; _ } | Chars { over = l; _ } | Stuffed { over = l; _ }
  | Monitored { over = l; _ } | Arbitration { over = l; _ } -> l
  | Branch (_, a, b) -> a @ b
  | _ -> []

(* Whether [n] or an item inside it satisfies [p]. *)
let rec exists_item p n = p n || List.exists (exists_item p) (sub_items n)

let rec gotos = function Goto s -> [ s ] | Machine _ -> [] | n -> List.concat_map gotos (inside n)

(* ---------------- Lines ---------------- *)

type bit_order = Ir.bit_order = Msb_first | Lsb_first
type coding = Ir.coding = Nrz | Nrzi | Manchester
type edge = Ir.edge = Rise | Fall
type timing = Ir.line_timing
type line = Ir.line

let symbol_length symbol =
  let add total (_, t) =
    match total, shortest 1 t with
    | Some n, Some k -> Some (n + k)
    | _ -> None
  in
  List.fold_left add (Some 0) symbol

module Timing = struct
  let period p = at_least 4 "Timing.period" p; Period p

  let quanta ~quantum ~before ~after ~sjw =
    at_least 2 "Timing.quanta ~quantum" quantum;
    if before < 1 || after < 1 then err "Timing.quanta: each segment is at least 1 quantum";
    if sjw < 1 || sjw > min before after then err "Timing.quanta: ~sjw:%d is not 1..%d" sjw (min before after);
    Quanta { quantum; before; after; sjw }

  let clocked ?(idle = Low) ~t_low ~t_high ~t_hold clock =
    at_least 2 "Timing.clocked ~t_low" t_low;
    at_least 2 "Timing.clocked ~t_high" t_high;
    single "Timing.clocked" clock;
    (match ((if idle = High then t_high else t_low), t_hold) with
    | Cycles l, Cycles h when h >= l -> err "Timing.clocked: t_hold (%d cycles) is not inside the idle phase (%d cycles)" h l
    | _ -> ());
    Clocked { clock; idle; t_low; t_high; t_hold }

  let clocked_by ?(t_hold = Cycles 0) ?min_period ~sample clock =
    single "Timing.clocked_by" clock;
    Clocked_by { clock; sample; t_hold; min_period }

  let pulses ~zero ~one ~read =
    (match zero, one with
    | [], _ | _, [] -> err "Timing.pulses: empty symbol"
    | (a, _) :: _, (b, _) :: _ when a <> b -> err "Timing.pulses: different starting levels"
    | _ -> ());
    let check symbol =
      List.iter (fun (_, t) -> at_least 1 "pulse" t) symbol;
      match minimum read, symbol_length symbol with
      | Some r, Some n when r >= n -> err "Timing.pulses: read outside symbol"
      | _ -> ()
    in
    check zero;
    check one;
    (* The level a symbol has [r] cycles in, if its lengths are constants. *)
    let level_at symbol r =
      let rec go t = function
        | [] -> None
        | (l, d) :: rest -> (match minimum d with Some n when r < t + n -> Some l | Some n -> go (t + n) rest | None -> None)
      in
      go 0 symbol
    in
    (match minimum read with
    | Some r when level_at zero r <> None && level_at zero r = level_at one r -> err "Timing.pulses: the symbols have the same level at ~read"
    | _ -> ());
    Pulses { zero; one; read }
end

let line ?tx ?rx ?idle ?(bit_order = Msb_first) ?(coding = Nrz) timing =
  let pins = Option.fold ~none:[] ~some:members tx in
  let fixed = List.exists (fun p -> p.kind = Output) pins in
  let idle = Option.value idle ~default:(if fixed then High else Released) in
  if fixed && idle = Released then err "line: an output cannot be released";
  (match timing with
  | Clocked { clock; _ } | Clocked_by { clock; _ } ->
      let is_clock = function Some p -> List.mem clock (members p) | None -> false in
      if is_clock tx || is_clock rx then err "line: the clock %s is also a data pin" clock.pin_name
  | Pulses { zero; one; _ } when fixed ->
      if List.mem_assoc Released (zero @ one) then err "Timing.pulses: an output cannot be released"
  | _ -> ());
  (match (coding, timing) with
  | Manchester, (Pulses _ | Quanta _ | Clocked _ | Clocked_by _) -> err "line: Manchester needs a Timing.period line"
  | _ -> ());
  { tx; rx; idle; timing; bit_order; coding }

(* ---------------- Items ---------------- *)

let field ?bits ?into x =
  if is_const x then err "field %s: a constant is not data; use expect or reserved" (show x);
  if width x = 0 then err "field: 0 bits";
  Option.iter (fun n -> if width n = 0 then err "field ~bits: 0 bits") bits;
  [ Field { x; bits; into } ]

let expect ~else_ c = const "expect" c; [ Expect (c, flat else_) ]
let reserved c = const "reserved" c; [ Reserved c ]

let skip n =
  if width n = 0 then err "skip: empty count";
  [ Skip n ]

let stream ?(words = vdd) ch =
  if width words = 0 then err "stream ~words: 0 bits";
  (match const_value words with
  | Some k when (not ch.to_host) && k > ch.chan_depth -> err "stream %s ~words:%d: the FIFO holds %d" ch.chan_name k ch.chan_depth
  | _ -> ());
  [ Stream { ch; words } ]

let stream_until ~count ch until =
  watched "stream_until" until;
  [ Stream_until { ch; until; count } ]

let has_skip = exists_item (function Skip _ -> true | _ -> false)

let crc ?(init = 0) ?(xor_out = 0) ?ok ~width ~poly over =
  let over = flat over in
  if width < 1 || width > 32 then err "crc ~width:%d: 1..32" width;
  if poly = 0 then err "crc ~poly:0";
  if over = [] then err "crc over nothing";
  if List.exists has_skip over then err "crc over a skip: nobody drives those bits";
  let fits what v = if v < 0 || v >= 1 lsl width then err "crc %s:0x%x: more than %d bits" what v width in
  fits "~poly" poly;
  fits "~init" init;
  fits "~xor_out" xor_out;
  Option.iter (one_bit "crc ~ok") ok;
  [ Crc { width; poly; init; xor_out; ok; over } ]

let stuffed ?value ?else_ ~after over =
  Option.iter (one_bit "stuffed ~value") value;
  let over = flat over in
  if after < 1 then err "stuffed ~after:%d: at least 1" after;
  if over = [] then err "stuffed over nothing";
  if List.exists (exists_item (function Stuffed _ -> true | _ -> false)) over then err "stuffed inside stuffed";
  if List.exists has_skip over then err "stuffed over a skip: nobody drives those bits";
  if List.exists (exists_item (function By_receiver _ -> true | _ -> false)) over then
    err "stuffed over a by_receiver: the run would change hands";
  if List.exists (exists_item (function Chars _ -> true | _ -> false)) over then err "stuffed around chars";
  [ Stuffed { after; value; over; else_ = Option.map flat else_ } ]

(* Track possible lengths modulo eight. Unknown runtime counts stay unchecked. *)
let rec lengths items =
  let item = function
    | Field { x; bits = None; _ } | Expect (x, _) | Reserved x -> [ width x ]
    | Field { x; bits = Some n; _ } -> List.map (min (width x)) (Option.to_list (const_value n))
    | Stream { ch; _ } when ch.chan_width mod 8 = 0 -> [ 0 ]
    | Stream { ch; words } -> List.map (( * ) ch.chan_width) (Option.to_list (const_value words))
    | Skip n -> Option.to_list (const_value n)
    | Branch (_, a, b) -> lengths a @ lengths b
    | Crc { width; over; _ } -> List.map (( + ) width) (lengths over)
    | By_receiver over | Monitored { over; _ } | Arbitration { over; _ } -> lengths over
    | _ -> []
  in
  let add sums n =
    let widths = item n in
    List.concat_map (fun s -> List.map (fun w -> (s + w) mod 8) widths) sums |> List.sort_uniq compare
  in
  List.fold_left add [ 0 ] items

let chars ?parity ?else_ ~stop over =
  let over = flat over in
  if stop < 1 then err "chars: at least one stop bit";
  if List.exists (exists_item (function Stuffed _ -> true | _ -> false)) over then err "chars around stuffed";
  if List.exists (( <> ) 0) (lengths over) then err "chars: expected whole characters";
  [ Chars { parity; stop; over; else_ = Option.map flat else_ } ]

let by_receiver l = [ By_receiver (flat l) ]
let monitored ~else_ over = [ Monitored { over = flat over; else_ = flat else_ } ]
let arbitration ~won over = one_bit "arbitration ~won" won; [ Arbitration { won; over = flat over } ]

(* ---------------- Items and steps ---------------- *)

let branch ?(else_ = []) c then_ = one_bit "branch" c; [ Branch (c, flat then_, flat else_) ]
let seq = flat

(* ---------------- Steps ---------------- *)

(* Drop the ~else_ and ~ok that this side ([reads]: the receiver) never runs. *)
let rec strip ~sending ~reads n =
  let l = List.map (strip ~sending ~reads) in
  match n with
  | Expect (c, e) -> Expect (c, if reads then e else [])
  | Crc r -> Crc { r with ok = (if reads then r.ok else None); over = l r.over }
  | Field r when not sending || reads -> Field { r with into = None }
  | Stuffed r -> Stuffed { r with over = l r.over; else_ = (if reads then r.else_ else None) }
  | Chars r -> Chars { r with over = l r.over; else_ = (if reads then r.else_ else None) }
  | Monitored r -> Monitored { over = l r.over; else_ = (if reads then [] else r.else_) }
  | Arbitration r -> Arbitration { r with over = l r.over }
  | By_receiver x -> By_receiver (List.map (strip ~sending ~reads:(not reads)) x)
  | Branch (c, a, b) -> Branch (c, l a, l b)
  | n -> n

let frame what ~reads f =
  match flat f with
  | [] -> err "%s: an empty frame" what
  | f ->
      let rec count n = (match n with Arbitration _ -> 1 | _ -> 0) + List.fold_left (fun k x -> k + count x) 0 (sub_items n) in
      let arbitrations = List.fold_left (fun k x -> k + count x) 0 f in
      if arbitrations > 1 then err "%s: more than one arbitration" what;
      (* after losing arbitration a sender reads too *)
      if arbitrations = 1 && List.exists (exists_item (function Stream _ -> true | _ -> false)) f then
        err "%s: a stream in a frame with an arbitration" what;
      if arbitrations = 1 && not reads then f else List.map (strip ~sending:(not reads) ~reads) f

let send l f = [ Send (l, frame "send" ~reads:false f) ]
let receive ?hunt l f = Option.iter (const "receive ~hunt") hunt; [ Receive (l, hunt, frame "receive" ~reads:true f) ]
let drive p l = single "drive" p; [ Drive (p, l) ]
let hold t = at_least 1 "hold" t; [ Hold t ]

let wait ?timeout ?(else_ = []) ?elapsed c =
  Option.iter (fun v -> match v.e with Reg (Var, _, _) -> () | _ -> err "wait ~elapsed: expected a var") elapsed;
  watched "wait" c;
  (match (timeout, else_) with None, _ :: _ -> err "wait ~else_ needs ~timeout" | _ -> ());
  Option.iter (at_least 1 "wait ~timeout") timeout;
  if timeout = None && const_value c = Some 0 then err "wait gnd waits forever";
  [ Wait (c, timeout, elapsed, flat else_) ]


(* Errors and states are constant constructors: their index, 0..255. *)
let index what v =
  let r = Obj.repr v in
  if not (Obj.is_int r && (Obj.obj r : int) >= 0 && (Obj.obj r : int) < 256) then
    err "%s must be constant constructors (A | B), at most 256 of them" what;
  (Obj.obj r : int)

let code e ~width = of_int ~width (index "errors" e)
let fail e = [ Fail (index "errors" e) ]
let goto s = [ Goto (index "machine states" s) ]

(* The states [l] can go to before any step that takes time, and whether
   every path through [l] takes time or jumps. *)
let rec instant = function
  | [] -> ([], false)
  | (Send _ | Receive _ | Hold _ | Wait _ | Pop _ | Fail _) :: _ -> ([], true)
  | Goto s :: _ -> ([ s ], true)
  | Machine { states; _ } :: rest ->
      (* it takes time if no state of it can end it at once *)
      if List.for_all (fun (_, b) -> snd (instant b)) states then ([], true) else instant rest
  | Branch (_, a, b) :: rest ->
      let ga, ta = instant a and gb, tb = instant b in
      if ta && tb then (ga @ gb, true) else let g, t = instant rest in (ga @ gb @ g, t)
  | _ :: rest -> instant rest

let machine ?(on = []) start f =
  let states = ref [] in
  let rec visit i =
    if not (List.mem_assoc i !states) then (
      let body = flat (f (Obj.magic i)) in
      states.contents <- (i, body) :: !states;
      List.iter visit (List.concat_map gotos body))
  in
  let start = index "machine states" start in
  visit start;
  let on = List.map (fun (c, s) -> watched "machine ~on" c; let i = index "machine states" s in visit i; (c, i)) on in
  let states = List.rev !states in
  let rec loop path i =
    if List.mem i path then err "machine: a loop of states with no step that takes time (add a wait or hold)";
    List.iter (loop (i :: path)) (fst (instant (List.assoc i states)))
  in
  List.iter (fun (i, _) -> loop [] i) states;
  [ Machine { start; states; on } ]

let forever body =
  machine () (fun () -> [ flat body @ [ Goto 0 ] ])

(* The registers stored into by [x]; each at most once. *)
let destinations what x =
  let rec go x =
    match x.e with
    | Reg ((Var | Result), _, id) -> [ id ]
    | Concat l -> List.concat_map go l
    | _ -> err "%s: %s is not a var or result (only those can be stored into)" what (show x)
  in
  if width x = 0 then err "%s: nothing to store into" what;
  let ids = go x in
  if List.length (List.sort_uniq compare ids) <> List.length ids then
    err "%s: %s stores into one register twice" what (show x)

let pop ch ~into =
  destinations "pop ~into" into;
  if width into <> ch.chan_width then
    err "pop %s ~into:%s: a %d-bit FIFO into %d bits" ch.chan_name (show into) ch.chan_width (width into);
  [ Pop (ch, into) ]

let push ch x =
  if width x <> ch.chan_width then err "push %s: %d bits into a %d-bit FIFO" (show x) (width x) ch.chan_width;
  [ Push (ch, x) ]

let ( := ) dst x =
  destinations ":=" dst;
  if width dst <> width x then err "%s := %s: %d bits := %d bits" (show dst) (show x) (width dst) (width x);
  [ Assign (dst, x) ]

(* ---------------- Step costs ---------------- *)

let chunks w = (w + 15) / 16
let widest l = List.fold_left (fun m (y : Ir.expr) -> max m y.width) 0 l

(* Cycles for the operators in [x]: 1 per operator, select or
   concatenation per 16 bits of its widest input; [~:] is free. *)
let rec ops x =
  let sum l = List.fold_left (fun s y -> s + ops y) 0 l in
  match x.e with
  | Op (("*:" | "*+"), _) -> err "%s: a multiply is not done in a step" (show x)
  | Op ("~:", [ a ]) -> ops a
  | Op (_, l) | Concat l -> chunks (widest l) + sum l
  | Mux (s, l) -> ((List.length l - 1) * chunks (widest l)) + sum (s :: l)
  | Select (a, _, _) -> chunks a.width + ops a
  | _ -> 0

(* Cycles to store into [d]: per register, 1 per 16 bits. *)
let rec stores d = match d.e with Concat l -> List.fold_left (fun s y -> s + stores y) 0 l | _ -> chunks d.width

let clock_pin = function
  | Clocked { clock; _ } | Clocked_by { clock; _ } -> Some clock
  | _ -> None

let line_pins l =
  List.concat_map members (List.filter_map Fun.id [ l.tx; l.rx; clock_pin l.timing ])

let timing_times = function
  | Period t | Quanta { quantum = t; _ } -> [ t ]
  | Clocked { t_low; t_high; t_hold; _ } -> [ t_low; t_high; t_hold ]
  | Clocked_by { t_hold; _ } -> [ t_hold ]
  | Pulses { zero; one; read } -> read :: List.map snd (zero @ one)

let rec time_exprs = function
  | Cycles _ -> []
  | Cycles_of (x, bound) -> x :: List.concat_map time_exprs (Option.to_list bound)

let setup = function
  | Hold t | Wait (_, Some t, _, _) -> [ t ]
  | Send (l, _) | Receive (l, _, _) -> timing_times l.timing
  | _ -> []

(* Each path from here to the next step that takes time: its cycles,
   whether it drives a pin, and that step. [outer]: where each enclosing
   machine goes on when it ends. *)
let rec runs ?(seen = []) ((states, outer) as ctx) cost drove steps =
  let next = runs ~seen ctx in
  match steps with
  | [] -> (
      match outer with
      | [] -> [ (cost, drove, None) ]
      | (st, l, path) :: o -> runs ~seen:path (st, o) cost drove l)
  | Machine { start; states = inner; _ } :: rest ->
      runs ~seen:[ start ] (inner, (states, rest, seen) :: outer) cost drove (List.assoc start inner)
  | ((Send _ | Receive _ | Hold _ | Wait _) as t) :: _ ->
      let inputs = List.concat_map time_exprs (setup t) in
      let cost = List.fold_left (fun k x -> k + ops x) cost inputs in
      [ (cost, drove, Some t) ]
  | Fail _ :: _ -> [ (cost, drove, None) ]
  | Goto s :: _ ->
      (* A loop through pop may wait. Count one pass instead of following it forever. *)
      if List.mem s seen then [ (cost + 1, drove, None) ]
      else runs ~seen:(s :: seen) (states, outer) (cost + 1) drove (List.assoc s states)
  | Branch (c, a, b) :: rest ->
      let k = cost + 1 + ops c in
      next k drove (a @ rest) @ next k drove (b @ rest)
  | Pop (_, d) :: rest -> next (cost + stores d) drove rest
  | Assign (d, x) :: rest -> next (cost + stores d + ops x) drove rest
  | Push (_, x) :: rest -> next (cost + chunks x.width + ops x) drove rest
  | Drive (p, _) :: rest -> next (cost + 1) (p :: drove) rest
  | _ :: rest -> next cost drove rest

(* Cycles from a bit's read point to the next bit's start, at the
   earliest (a resync may shorten the bit by sjw quanta). *)
let slack (l : line) =
  match l.timing with
  | Period t ->
      let remaining p = p - if l.coding = Manchester then p * 3 / 4 else p / 2 in
      Option.map remaining (shortest 4 t)
  | Quanta { quantum; after; sjw; _ } -> Option.map (fun q -> q * (after - sjw)) (shortest 2 quantum)
  | Clocked_by { min_period = Some t; t_hold = Cycles h; _ } ->
      Option.map (fun p -> max 0 (p / 2 - h)) (minimum t)
  | Clocked { t_low; t_high; t_hold = Cycles h; _ } ->
      (* Driven clock budget = t_high + t_low - t_hold. The change reserves the hold interval. *)
      (match shortest 2 t_low, shortest 2 t_high with
      | Some lo, Some hi -> Some (max 0 (lo + hi - h))
      | _ -> None)
  | Pulses { zero; one; read = Cycles r } ->
      (match symbol_length zero, symbol_length one with
      | Some a, Some b -> Some (min a b - r)
      | _ -> None)
  | _ -> None

(* The ~else_ step lists in a frame. *)
let rec elses n =
  let here =
    match n with
    | Expect (_, e) | Monitored { else_ = e; _ } -> [ e ]
    | Stuffed { else_; _ } | Chars { else_; _ } -> Option.to_list else_
    | _ -> []
  in
  here @ List.concat_map elses (sub_items n)

let same_line (a : line) (b : line) =
  let wires = Option.map members in
  wires a.tx = wires b.tx && wires a.rx = wires b.rx && a.timing = b.timing

(* On a driven clock the hold interval is already excluded from the budget.
   Otherwise the next bit's start cycle must itself be free. *)
let late timing cost budget =
  match timing with Clocked _ -> cost > budget | _ -> cost >= budget

(* The longest run of steps between two timed steps; a build error where
   a transfer continuing a grid would start late. *)
let longest body =
  let open Stdlib in
  let worst = ref 0 in
  let from ctx x l =
    List.iter
      (fun (c, drove, next) ->
        worst := max !worst c;
        match (x, next) with
        | (Send (a, _) | Receive (a, _, _)), Some ((Send (b, _) | Receive (b, _, _)) as n) when same_line a b -> (
            let what = match n with Send _ -> "a send" | _ -> "a receive" in
            if List.exists (fun p -> List.mem p (line_pins a)) drove then
              err "%s continues a bit grid, but a drive comes before it, while the line is busy" what;
            match slack a with
            | Some s when late a.timing c s ->
                err "%s continues a bit grid, but the steps before it take up to %d cycles; its first bit starts in %d" what c s
            | _ -> ())
        | _ -> ())
      (runs ctx 0 [] l)
  in
  let rec visit ((states, outer) as ctx) k = function
    | [] -> ()
    | x :: rest ->
        let k' = rest @ k in
        (match x with
        | Send (_, f) | Receive (_, _, f) ->
            from ctx x k';
            List.iter (fun e -> from ctx x e; visit ctx k' e) (List.concat_map elses f)
        | Hold _ -> from ctx x k'
        | Wait (_, _, _, e) -> from ctx x k'; from ctx x (e @ k'); visit ctx k' e
        | Branch (_, a, b) -> visit ctx k' a; visit ctx k' b
        | Machine { states = inner; _ } -> List.iter (fun (_, b) -> visit (inner, (states, k', []) :: outer) [] b) inner
        | _ -> ());
        visit ctx k rest
  in
  List.iter (fun (c, _, _) -> worst := max !worst c) (runs ([], []) 0 [] body);
  visit ([], []) [] body;
  !worst

(* ---------------- Checking a process ---------------- *)

type process = Ir.process
type transaction = Ir.transaction

module Errors = Set.Make (Int)

(* Everything a process touches. *)
type uses = {
  mutable pins : Ir.pin list;
  mutable regs : (reg * string * int) list;
  mutable chans : Ir.channel list;
  mutable errors : int; (* distinct errors that can reach the host *)
  mutable fails : Errors.t; (* those of the transaction being checked *)
  mutable timers : Ir.expr list; (* distinct stable conditions *)
}

let add_wire u (p : Ir.pin) = if not (List.exists (fun (q : Ir.pin) -> q.pin_id = p.pin_id) u.pins) then u.pins <- p :: u.pins
let add_pin u p = List.iter (add_wire u) (members p)
let add_chan u (c : Ir.channel) = if not (List.exists (fun (d : Ir.channel) -> d.chan_id = c.chan_id) u.chans) then u.chans <- c :: u.chans

let rec expr u x =
  match x.e with
  | Reg (k, n, i) -> if not (List.mem (k, n, i) u.regs) then u.regs <- (k, n, i) :: u.regs
  | Is (p, _) | Rises p | Falls p -> add_pin u p
  | Has_data c | Has_room c -> add_chan u c
  | Stable (c, t) -> if not (List.mem x u.timers) then u.timers <- x :: u.timers; expr u c; List.iter (expr u) (time_exprs t)
  | Op (_, l) | Concat l -> List.iter (expr u) l
  | Mux (s, l) -> List.iter (expr u) (s :: l)
  | Select (a, _, _) -> expr u a
  | Const _ -> ()
  | Drive_value _ | Drive_enable _ | Pin_in _ -> err "pin_in is for a program's custom share, not a process"

let time u t = List.iter (expr u) (time_exprs t)

let timing u t =
  Option.iter (add_pin u) (clock_pin t);
  List.iter (time u) (timing_times t)

let write u what x = destinations what x; expr u x

let rec jumps l = match List.rev l with (Fail _ | Goto _) :: _ -> true | Branch (_, a, b) :: _ -> jumps a && jumps b | _ -> false

(* The leaves of an expression: registers, pins, constants, [stable] ... *)
let rec leaves x =
  match x.e with
  | Op (_, l) | Concat l -> List.concat_map leaves l
  | Mux (s, l) -> List.concat_map leaves (s :: l)
  | Select (a, _, _) -> leaves a
  | _ -> [ x ]

let rec reg_ids x =
  List.concat_map
    (fun y ->
      match y.e with
      | Reg (_, _, id) -> [ id ]
      | Stable (a, t) -> reg_ids a @ List.concat_map reg_ids (time_exprs t)
      | _ -> [])
    (leaves x)

(* The registers that this side ([reads]: the receiver's side) stores into
   in a frame. *)
let rec stored ~reads = function
  | Field { x; into; _ } -> if reads then reg_ids x else List.concat_map reg_ids (Option.to_list into)
  | Crc { ok; over; _ } -> (if reads then Option.fold ~none:[] ~some:reg_ids ok else []) @ List.concat_map (stored ~reads) over
  | Stream_until { count; _ } -> if reads then reg_ids count else []
  | By_receiver l -> List.concat_map (stored ~reads:(not reads)) l
  | n -> List.concat_map (stored ~reads) (sub_items n)

(* Items that make the other side drive, or us read back. *)
let other_way ~sending =
  exists_item (function By_receiver _ -> true | Field { into = Some _; _ } | Monitored _ | Arbitration _ -> sending | _ -> false)

let arbitrates = exists_item (function Arbitration _ -> true | _ -> false)

(* Only CRC and stuffing may wrap the final stream. *)
let rec until_last = function
  | [] | [ Stream_until _ ] -> ()
  | [ Crc { over; _ } ] | [ Stuffed { over; _ } ] -> until_last over
  | n :: rest ->
      if exists_item (function Stream_until _ -> true | _ -> false) n then
        err "stream_until: must end the frame, inside only crc or stuffed";
      until_last rest

type ctx = {
  reads : bool; (* in a frame: this side reads the current item *)
  later : int list; (* in a frame: registers this side stores into later *)
}

(* Each item sees what the rest of the list stores later. *)
let rec items check u c = function
  | [] -> ()
  | x :: rest ->
      let later = List.concat_map (stored ~reads:c.reads) rest @ c.later in
      check u { c with later } x;
      items check u c rest

let transfer check u (l : line) f ~sending =
  let what = if sending then "send" else "receive" in
  let own, other = if sending then (l.tx, l.rx) else (l.rx, l.tx) in
  (match own with
  | Some p -> add_pin u p
  | None -> err "%s on a line without ~%s" what (if sending then "tx" else "rx"));
  (* a quanta transfer resyncs on rx *)
  if (match l.timing with Quanta _ -> true | _ -> false) || List.exists (other_way ~sending) f then (
    match other with
    | Some p -> add_pin u p
    | None -> err "%s: field ~into, by_receiver, monitored and Timing.quanta need a line with both ~tx and ~rx" what);
  timing u l.timing;
  until_last f;
  items check u { reads = not sending; later = [] } f

let rec check u c n =
  let transfer = transfer check u in
  let steps l = List.iter (check u { reads = false; later = [] }) l in
  let items = items check u in
  (* an item's ~else_ runs, and is checked, only on the side that reads it *)
  let between ~runs what l =
    if runs then (
      if not (jumps l) then err "%s ~else_ ends the transfer: end it with fail or goto" what;
      steps l)
  in
  let framing what over else_ =
    items c over;
    match else_ with
    | None when c.reads -> err "%s is read here: give ~else_" what
    | Some e -> between ~runs:c.reads what e
    | None -> ()
  in
  let test what ~later x =
    ignore (ops x);
    expr u x;
    if List.exists (fun i -> List.mem i later) (reg_ids x) then
      err "%s %s: tests a var this side reads later in the frame" what (show x)
  in
  match n with
  | Field { x; bits; into } ->
      Option.iter (test "field ~bits" ~later:(stored ~reads:c.reads n @ c.later)) bits;
      let rec storable x = match x.e with Reg ((Var | Result), _, _) -> true | Concat l -> List.for_all storable l | _ -> false in
      if c.reads && not (storable x) then
        err "field %s is read here, but it is a param or an expression; receive into a var, then compare with branch"
          (show x);
      if c.reads then write u "field" x
      else (
        expr u x;
        Option.iter (fun y ->
          if width y <> width x then err "field ~into: expected %d bits" (width x);
          write u "field ~into" y) into)
  | Expect (_, e) -> between ~runs:c.reads "expect" e
  | Reserved _ -> ()
  | Skip n -> test "skip" ~later:c.later n
  | Stream { ch; words } ->
      add_chan u ch;
      if ch.to_host <> c.reads then err "stream %s: the reader pushes a to_host FIFO, the sender pops a from_host one" ch.chan_name;
      test "stream ~words" ~later:c.later words
  | Stream_until { ch; until; count } ->
      add_chan u ch;
      if not c.reads then err "stream_until %s: only a reader stops on a condition" ch.chan_name;
      test "stream_until" ~later:(reg_ids count @ c.later) until;
      write u "stream_until ~count" count
  | Crc { ok; over; _ } ->
      (match ok with
      | Some ok -> if c.reads then write u "crc ~ok" ok
      | None -> if c.reads then err "crc is read here: give ~ok to store whether it matched");
      let ok = match ok with Some ok when c.reads -> reg_ids ok | _ -> [] in
      items { c with later = ok @ c.later } over
  | Stuffed { over; else_; value; _ } ->
      Option.iter (expr u) value;
      framing "stuffed" over else_
  | Chars { over; else_; _ } -> framing "chars" over else_
  | By_receiver l ->
      if List.exists (exists_item (function Monitored _ | Arbitration _ -> true | _ -> false)) l then
        err "by_receiver: monitored and arbitration are for the transmitter's bits";
      items { c with reads = not c.reads } l
  | Monitored { over; else_ } -> items c over; between ~runs:(not c.reads) "monitored" else_
  | Arbitration { won; over } -> write u "arbitration ~won" won; items c over
  | Branch (x, a, b) ->
      test "branch" ~later:(stored ~reads:c.reads n @ c.later) x;
      items c a;
      items c b
  | Send (l, f) ->
      transfer l f ~sending:true;
      (* after losing arbitration the sender reads the rest as a receiver *)
      if List.exists arbitrates f then transfer l f ~sending:false
  | Receive (l, _, f) -> transfer l f ~sending:false
  | Drive (p, _) -> add_pin u p
  | Assign (dst, x) -> write u ":=" dst; expr u x
  | Hold t -> time u t
  | Wait (x, t, elapsed, e) ->
      expr u x;
      Option.iter (time u) t;
      Option.iter (write u "wait ~elapsed") elapsed;
      steps e
  | Fail e -> u.fails <- Errors.add e u.fails
  | Goto _ -> ()
  | Machine { states; on; _ } ->
      List.iter (fun (x, _) -> expr u x) on;
      List.iter (fun (_, body) -> List.iter (check u c) body) states
  | Pop (ch, into) -> add_chan u ch; write u "pop ~into" into
  | Push (ch, x) -> add_chan u ch; expr u x

let uses_of (p : process) =
  let u = { pins = []; regs = []; chans = []; errors = 0; fails = Errors.empty; timers = [] } in
  List.iter
    (fun (t : transaction) ->
      u.fails <- Errors.empty;
      List.iter (check u { reads = false; later = [] }) t.body;
      u.errors <- u.errors + Errors.cardinal u.fails)
    p.transactions;
  u

(* ---------------- Programs ---------------- *)

type phys = Ir.phys

let bank n i = if i < 0 || i > 7 then err "pin %d: 0..7" i else n i
let ui = bank (fun i -> Ui i)
let uo = bank (fun i -> Uo i)
let uio = bank (fun i -> Uio i)

let phys_name = function
  | Ui i -> Printf.sprintf "ui %d" i
  | Uo i -> Printf.sprintf "uo %d" i
  | Uio i -> Printf.sprintf "uio %d" i

type placement = Ir.pin * phys

let ( => ) p x = (p, x)

type instance = Ir.instance
type signals = { value : t; enable : t }
type share = (instance -> signals) -> instance list -> signals

let any_ l = List.fold_left ( |: ) gnd l
let wired_and : share = fun d ds -> { value = gnd; enable = any_ (List.map (fun i -> (d i).enable) ds) }

let tri_state : share =
 fun d ds ->
  let ds = List.map d ds in
  let rec pick = function [] -> gnd | x :: r -> mux2 x.enable x.value (pick r) in
  { value = pick ds; enable = any_ (List.map (fun x -> x.enable) ds) }

let custom f : share = fun d _ -> f d
let pin_in x = match x with Uo _ -> err "pin_in (%s): an output pin" (phys_name x) | _ -> mk (Pin_in x) 1

type chip = { instances : instance list; share : (phys * share) list }

let chip ?(share = []) instances = { instances; share }
let same_pin (p : Ir.pin) (q : Ir.pin) = p.pin_id = q.pin_id

let place (p : process) pins =
  let u = uses_of p in
  List.iter
    (fun pn ->
      match List.filter (fun (q, _) -> same_pin q pn) pins with
      | [] -> err "place %s: pin %s is not placed" p.p_name pn.pin_name
      | [ _ ] -> ()
      | _ -> err "place %s: pin %s is placed twice" p.p_name pn.pin_name)
    u.pins;
  List.iter
    (fun ((pn : Ir.pin), x) ->
      if not (List.exists (same_pin pn) u.pins) then err "place %s: %s is placed but not used" p.p_name pn.pin_name;
      (match List.find_opt (fun ((q : Ir.pin), y) -> y = x && not (same_pin q pn)) pins with
      | Some (q, _) -> err "place %s: %s and %s are both on %s" p.p_name pn.pin_name q.pin_name (phys_name x)
      | None -> ());
      let ok = match (pn.kind, x) with _, Uio _ | Input, Ui _ | Output, Uo _ -> true | _ -> false in
      if not ok then
        err "place %s: %s cannot go on %s (open_drain and inout need uio)" p.p_name pn.pin_name (phys_name x))
    pins;
  { i_name = p.p_name; process = p; pins }

(* Things a process owns, by id: no other process may use them. *)
let owned what (items : instance -> (int * string) list) instances =
  let owners = Hashtbl.create 16 in
  List.iter
    (fun (i : instance) ->
      List.iter
        (fun (id, name) ->
          match Hashtbl.find_opt owners id with
          | Some p when p != i.process -> err "%s %s is used by two processes; processes talk through host FIFOs" what name
          | Some _ -> ()
          | None -> Hashtbl.add owners id i.process)
        (items i))
    instances

let pin_ins y = List.filter_map (fun z -> match z.e with Pin_in p -> Some p | _ -> None) (leaves y)

let program name { instances; share } =
  List.iteri
    (fun k (i : instance) ->
      if List.exists (fun j -> j == i) (List.filteri (fun j _ -> j < k) instances) then
        err "chip: one instance of %s is listed twice; call place again for a second engine" i.i_name)
    instances;
  (* name repeated instances name#1, name#2 *)
  let name_of (i : instance) =
    let same = List.filter (fun (j : instance) -> j.i_name = i.i_name) instances in
    if List.length same = 1 then i.i_name
    else
      let rec idx n = function [] -> n | x :: r -> if x == i then n else idx (n + 1) r in
      Printf.sprintf "%s#%d" i.i_name (idx 1 same)
  in
  let uses = List.map (fun (i : instance) -> (i, uses_of i.process)) instances in
  let uses_of_inst i = List.assq i uses in
  owned "var or result"
    (fun i -> List.filter_map (fun (k, n, id) -> if k = Param then None else Some (id, n)) (uses_of_inst i).regs)
    instances;
  owned "FIFO" (fun i -> List.map (fun (c : Ir.channel) -> (c.chan_id, c.chan_name)) (uses_of_inst i).chans) instances;
  let pins_on x (i : instance) = List.filter (fun (_, y) -> y = x) i.pins in
  let drivers x = List.filter (fun i -> List.exists (fun ((p : Ir.pin), _) -> p.kind <> Input) (pins_on x i)) instances in
  let open_drain_only x =
    List.for_all (fun i -> List.for_all (fun ((p : Ir.pin), _) -> p.kind = Open_drain || p.kind = Input) (pins_on x i))
  in
  let resolve x (policy : share) ds =
    let d i =
      if not (List.memq i ds) then err "share on %s: %s does not drive it" (phys_name x) (name_of i);
      let rec index k = function [] -> k | j :: r -> if j == i then k else index (k + 1) r in
      let n = index 0 instances in
      { value = mk (Drive_value n) 1; enable = mk (Drive_enable n) 1 }
    in
    let r = policy d ds in
    let signals =
      List.concat_map
        (fun (what, y) ->
          one_bit ("share on " ^ phys_name x ^ ": " ^ what) y;
          List.filter_map
            (fun z ->
              match z.e with
              | Drive_value _ | Drive_enable _ | Pin_in _ -> Some z.e
              | Const _ -> None
              | _ -> err "share on %s: %s is not a driver's signal, a pin_in or a constant" (phys_name x) (show z))
            (leaves y))
        [ ("value", r.value); ("enable", r.enable) ]
    in
    let n = List.length (List.sort_uniq compare signals) in
    (match (x, r.enable.e) with
    | Uo _, Const "1" | (Ui _ | Uio _), _ -> ()
    | Uo _, _ -> err "share on %s: a uo pin is always driven; its enable must be vdd" (phys_name x));
    if n > 4 then err "share on %s needs %d signals; a pin combines at most 4" (phys_name x) n;
    (x, { Ir.value = r.value; enable = r.enable })
  in
  List.iter
    (fun (x, _) ->
      (match x with Ui _ -> err "share on %s: an input pin; nothing drives it" (phys_name x) | _ -> ());
      if List.length (List.filter (fun (y, _) -> y = x) share) > 1 then err "share on %s: given twice" (phys_name x);
      if drivers x = [] then err "share on %s: no placed process drives it" (phys_name x))
    share;
  let all_phys = List.sort_uniq compare (List.concat_map (fun (i : instance) -> List.map snd i.pins) instances) in
  let shares =
    List.filter_map
      (fun x ->
        let ds = drivers x in
        match List.assoc_opt x share with
        | Some p -> Some (resolve x p ds)
        | None when List.length ds <= 1 -> None
        | None when open_drain_only x ds -> Some (resolve x wired_and ds)
        | None ->
            err "%s is driven by %s: give the program ~share:[ (%s, tri_state) ] (or another share)" (phys_name x)
              (String.concat " and " (List.map name_of ds))
              (phys_name x))
      all_phys
  in
  (* a share may read other pins, but not (through them) its own *)
  let rec visit path x =
    if List.mem x path then err "share on %s: it reads its own pin (a loop)" (phys_name x);
    match List.assoc_opt x shares with
    | Some (r : Ir.resolved) -> List.iter (visit (x :: path)) (pin_ins r.value @ pin_ins r.enable)
    | None -> ()
  in
  List.iter (fun (x, _) -> visit [] x) shares;
  let instances = List.map (fun (i : instance) -> { i with i_name = name_of i }) instances in
  { prog_name = name; instances; shares }

(* ---------------- Declarations ---------------- *)

type program = Ir.program

module Declare = struct
  let fresh () = incr id; !id
  let pin name kind = { pin_name = name; pin_id = fresh (); kind }
  let register kind name w =
    if w.depth <> None then err "%s: ~depth is for a host FIFO" name;
    reg kind name w.n
  let param = register Param
  let result = register Result
  let var = register Var
  let chan to_host name w =
    { chan_name = name; chan_id = fresh (); chan_width = w.n; chan_depth = Option.value w.depth ~default:16; to_host }
  let from_host = chan false
  let to_host = chan true
  let transaction name body =
    let body = flat body in
    ignore (longest body);
    { t_name = name; body }

  let process name ts =
    let p = { p_name = name; transactions = ts } in
    let u = uses_of p in
    let n = List.length u.timers in
    if n > max_timers then err "process %s: %d stable timers; an engine has %d" name n max_timers;
    p

  let program = program
end

let ir p = p

let summary (p : program) =
  let b = Buffer.create 256 in
  let pr fmt = Printf.bprintf b fmt in
  pr "program %s: %d engine(s)\n" p.prog_name (List.length p.instances);
  List.iter
    (fun (i : instance) ->
      let u = uses_of i.process in
      let regs k = List.rev (List.filter_map (fun (k', n, _) -> if k = k' then Some n else None) u.regs) in
      pr "  %s: %s\n" i.i_name
        (String.concat ", " (List.map (fun ((p : Ir.pin), x) -> p.pin_name ^ " => " ^ phys_name x) i.pins));
      pr "    transactions: %s\n" (String.concat ", " (List.map (fun (t : transaction) -> t.t_name) i.process.transactions));
      let list name l = if l <> [] then pr "    %s: %s\n" name (String.concat ", " l) in
      list "params" (regs Param);
      list "results" (regs Result);
      list "FIFOs" (List.rev_map (fun (c : Ir.channel) -> (if c.to_host then "to_host " else "from_host ") ^ c.chan_name) u.chans);
      pr "    longest run of steps: %d cycles\n"
        (List.fold_left (fun m (t : transaction) -> max m (longest t.body)) 0 i.process.transactions);
      pr "    vars: %d; errors reaching the host: %d\n"
        (List.fold_left (fun s (k, _, _) -> if k = Var then s + 1 else s) 0 u.regs)
        u.errors)
    p.instances;
  List.iter (fun (x, _) -> pr "  shared pin: %s\n" (phys_name x)) p.shares;
  Buffer.contents b
