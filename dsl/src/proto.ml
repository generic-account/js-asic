open Ir

let err fmt = Printf.ksprintf invalid_arg fmt

(* ---------------- Engine limits: chip.ml (proto.mli: Engine limits) ---------------- *)

module Chip = Chip

let max_inputs = Chip.inputs
let latency_in = Chip.latency_in
let latency_out = Chip.latency_out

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
  | Shift (by, l) -> Printf.sprintf "log_shift %s %s" (show (List.hd l)) (show by)
  | Concat l -> "(" ^ String.concat " @: " (List.map show l) ^ ")"
  | Is (p, _) -> "is " ^ p.pin_name
  | Rises p -> "rises " ^ p.pin_name
  | Falls p -> "falls " ^ p.pin_name
  | Stable (c, _) -> "stable " ^ show c
  | Has_room (c, _) -> "has_room " ^ c.chan_name
  | Has_data (c, _) -> "has_data " ^ c.chan_name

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
    (* a @: b @: c is one concatenation, as concat_msb [a; b; c] *)
    let l = List.concat_map (fun x -> match x.e with Concat inner -> inner | _ -> [ x ]) l in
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

(* A run-time shift is one IR node (it costs as one, see [ops]): the value
   shifted by each amount, as Hardcaml's chain of mux2s would give it. The
   engine shifts right or left with 0s in (isa.ml FSHP): srl or sll, of at
   most Chip.shift_bits, by at most Chip.shift_amount_bits; the IR lists
   the amounts below the width (more gives 0s). *)
let log_shift op a by =
  if width a > Chip.shift_bits then err "log_shift of %d bits: at most %d" (width a) Chip.shift_bits;
  if width by > Chip.shift_amount_bits then
    err "log_shift by %d bits: the amount has at most %d (select its low bits)" (width by) Chip.shift_amount_bits;
  let stages = List.filter (fun i -> 1 lsl i <= width a) (List.init (width by) Fun.id) in
  let is f = List.for_all (fun i -> op a (1 lsl i) = f a (1 lsl i)) stages in
  if not (is srl || is sll) then err "log_shift: srl or sll only (the engine shifts in 0s, one way)";
  let shifted k = List.fold_left (fun x i -> if k land (1 lsl i) <> 0 then op x (1 lsl i) else x) a stages in
  mk (Shift (by, List.init (min (1 lsl width by) (width a)) shifted)) (width a)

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

(* A run-time operand the bit unit or a timer reads is a register (isa.ml
   RF, CP): a 1-bit value (a flag, FL) is none. *)
let register_operand what x =
  if (not (is_const x)) && width x = 1 then
    err "%s %s: a run-time 1-bit value; the engine reads counts and lengths from a register (2 bits or more: zero 1 @: x)" what (show x)

let cycles_of ?min x =
  if width x = 0 then err "cycles_of: 0 bits";
  register_operand "cycles_of" x;
  (* the step timer and the bit unit take a floor from the word (isa.ml TIMED FLOOR, a line's L0/L1) *)
  (match min with Some (Cycles_of (y, _)) -> err "cycles_of ~min:(cycles_of %s): ~min is a constant" (show y) | _ -> ());
  match const_value x, min with
  | Some k, None -> Cycles k
  | Some k, Some (Cycles m) -> Cycles (max k m)
  | _ -> Cycles_of (x, min)

let at_least n what = function
  | Cycles k when k < n -> err "%s: %d cycles; at least %d" what k n
  | _ -> ()

(* A time the build knows: not a run-time length. *)
let constant what = function
  | Cycles k -> k
  | Cycles_of (x, _) -> err "%s cycles_of %s: must be a constant" what (show x)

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
  | pins when List.length pins > Chip.lanes -> err "lanes: %d pins; at most %d (isa.ml's LN)" (List.length pins) Chip.lanes
  | pins when List.length (List.sort_uniq compare (List.map (fun p -> p.pin_id) pins)) < List.length pins ->
      err "lanes: a pin listed twice (each lane is its own pin)"
  | pins -> incr id; { pin_name = "lanes"; pin_id = !id; kind = Lanes pins }

let single what p = match p.kind with Lanes _ -> err "%s: lanes are only for line data" what | _ -> ()

let is p l = single "is" p; mk (Is (p, l)) 1
let rises p = single "rises" p; mk (Rises p) 1
let falls p = single "falls" p; mk (Falls p) 1
(* A watched condition: what the engine's condition unit checks every
   cycle. Pins, edges, has_data, has_room, stable timers and 1-bit registers,
   combined with &: |: ^: ~:, at most [max_inputs] of them. *)
let watched what c =
  one_bit what c;
  let rec inputs x =
    match x.e with
    | Op (("&:" | "|:" | "^:" | "~:"), l) -> List.concat_map inputs l
    | Const _ -> []
    | Is (p, _) -> [ is p high ]
    | Rises _ | Falls _ | Has_data _ | Has_room _ | Stable _ -> [ x ]
    | Reg (Var, _, _) when x.width = 1 -> [ x ]
    | _ ->
        err "%s %s: a watched condition is pins, edges, has_data, has_room, stable and 1-bit vars with &: |: ^: ~: (store anything else in a 1-bit var first)"
          what (show x)
  in
  let l = List.sort_uniq compare (inputs c) in
  let n = List.length l in
  if n > max_inputs then err "%s %s: %d inputs; a watched condition has at most %d" what (show c) n max_inputs

let stable c ~for_ =
  watched "stable" c;
  at_least 1 "stable ~for_" for_;
  (* a stable compares its count with its length itself (isa.ml: cnt >= max(L, 1)): no floor *)
  (match for_ with Cycles_of (x, Some _) -> err "stable ~for_:(cycles_of ~min %s): a stable's run-time length has no ~min" (show x) | _ -> ());
  (match for_ with
  | Cycles_of (x, _) when width x > Chip.length_bits ->
      err "stable ~for_:(cycles_of %s): %d bits; at most %d" (show x) (width x) Chip.length_bits
  | _ -> ());
  mk (Stable (c, for_)) 1

type 'dir channel = Ir.channel

let chunks w = (w + 15) / 16

(* A FIFO's depth counts words; the 16-bit entries it takes: a flop FIFO
   (at most Chip.fifo_entries) gives a word whole entries, the frame buffer
   (deeper) packs two words of at most 8 bits into one. *)
let entries ch =
  let whole = ch.chan_depth * chunks ch.chan_width in
  if whole <= Chip.fifo_entries || ch.chan_width > 8 then whole else (ch.chan_depth + 1) / 2

(* A FIFO of more than Chip.fifo_entries whole entries, or of one word, is a
   frame buffer (isa.ml channel FB), else a flop FIFO (fifo.ml: 2 to 16
   words). *)
let frame_buffer ch = ch.chan_depth * chunks ch.chan_width > Chip.fifo_entries || ch.chan_depth < 2

(* Without ~depth: the words that fit a flop FIFO (at least one). *)
let default_depth w = max 1 (Chip.fifo_entries / chunks w)

(* At least [words] words, or room for them: more than the FIFO holds is never. *)
let fill what ch words =
  if width words = 0 then err "%s %s ~words: 0 bits" what ch.chan_name;
  match const_value words with
  | Some k when k > ch.chan_depth -> err "%s %s ~words:%d: the FIFO holds %d" what ch.chan_name k ch.chan_depth
  | Some _ -> ()
  | None ->
      register_operand (what ^ " ~words") words;
      if width words > Chip.threshold_bits then
        err "%s %s ~words:%s: a run-time threshold of %d bits; at most %d" what ch.chan_name (show words) (width words) Chip.threshold_bits

let has_room ?(words = vdd) ch = fill "has_room" ch words; mk (Has_room (ch, words)) 1
let has_data ?(words = vdd) ch = fill "has_data" ch words; mk (Has_data (ch, words)) 1

(* ---------------- Nodes ---------------- *)

(* A node is a list of IR nodes, so [seq] is just concatenation. *)
type ('k, 's, 'e) node = Ir.node list
type ('s, 'e) item = ([ `Item ], 's, 'e) node
type ('s, 'e) step = ([ `Step ], 's, 'e) node
type no_machine = |

let flat = List.concat

(* The lists of nodes directly inside [n]: frames, ~else_ steps, branch arms, states. *)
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
  | _ -> []

(* The nodes directly inside [n]. *)
let inside n = List.concat (arms n)

(* The frame items directly inside an item (not its ~else_ steps). *)
let sub_items = function
  | By_receiver l | Crc { over = l; _ } | Chars { over = l; _ } | Stuffed { over = l; _ }
  | Monitored { over = l; _ } | Arbitration { over = l; _ } -> l
  | Branch (_, a, b) -> a @ b
  | _ -> []

(* Whether [n] or an item inside it satisfies [p]. *)
let rec exists_item p n = p n || List.exists (exists_item p) (sub_items n)

let rec gotos = function Goto s -> [ s ] | Machine _ -> [] | n -> List.concat_map gotos (inside n)

(* The FIFOs [n] and the nodes inside it use. *)
let rec node_chans n =
  (match n with Pop (ch, _) | Push (ch, _) -> [ ch ] | Stream { ch; into; _ } -> ch :: Option.to_list into | _ -> [])
  @ List.concat_map node_chans (inside n)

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

(* The level a symbol has [r] cycles in, if its lengths are known. *)
let level_at symbol r =
  let rec go t = function
    | [] -> None
    | (l, d) :: rest -> (match minimum d with Some n when r < t + n -> Some l | Some n -> go (t + n) rest | None -> None)
  in
  go 0 symbol

(* The first cycle at which the two symbols have different levels. *)
let first_difference zero one =
  match symbol_length zero, symbol_length one with
  | Some a, Some b ->
      let rec go r = if r >= min a b then None else if level_at zero r <> level_at one r then Some r else go (r + 1) in
      go 0
  | _ -> None

module Timing = struct
  let period ?sample ?resync bit =
    at_least 4 "Timing.period" bit;
    let s = Option.map (constant "Timing.period ~sample:") sample in
    let j = Option.map (constant "Timing.period ~resync:") resync in
    (match shortest 4 bit, s, j with
    | None, Some _, _ | None, _, Some _ -> err "Timing.period: ~sample and ~resync need a bit length with a ~min"
    | Some p, Some s, _ when s < 1 || s >= p -> err "Timing.period ~sample: %d cycles is not inside the bit (%d)" s p
    | Some p, s, Some j ->
        let s = Option.value s ~default:(p / 2) in
        if j < 1 || j > s - 1 || j > p - s then err "Timing.period ~resync: %d cycles is not 1..%d" j (min (s - 1) (p - s));
        if j > Chip.resync_max then err "Timing.period ~resync: %d cycles; at most %d (isa.ml's SJW)" j Chip.resync_max
    | _ -> ());
    Period { bit; sample; resync }

  (* A bit's first phase, before the read edge, and its second. *)
  let phases ~sample ~t_low ~t_high = if sample = Rise then (t_low, t_high) else (t_high, t_low)

  let clocked ~sample ?idle ~t_low ~t_high ?(t_hold = Cycles 0) clock =
    at_least 2 "Timing.clocked ~t_low" t_low;
    at_least 2 "Timing.clocked ~t_high" t_high;
    single "Timing.clocked" clock;
    let h = constant "Timing.clocked ~t_hold:" t_hold in
    if h >= 1 lsl Chip.hold_bits then err "Timing.clocked ~t_hold: %d cycles; less than 2^%d (isa.ml's HOLD)" h Chip.hold_bits;
    (* against the first phase's shortest (a run-time one: its ~min) *)
    (match shortest 2 (fst (phases ~sample ~t_low ~t_high)) with
    | Some l when h >= l -> err "Timing.clocked: t_hold (%d cycles) is not inside the first phase (%d cycles at least)" h l
    | None when h > 0 -> err "Timing.clocked: t_hold %d against a run-time first phase without ~min" h
    | _ -> ());
    let idle = Option.value idle ~default:(if sample = Rise then Low else High) in
    Clocked { clock; sample; idle; t_low; t_high; t_hold }

  (* The settle check: each phase is at least p/2 - 1 cycles, and tx must
     have changed on the pin within it: the change edge is seen 2 cycles
     late, tx changes t_hold later and reaches the pin 1 cycle after that. *)
  let clocked_by ?(t_hold = Cycles 0) ~min_period ~sample clock =
    single "Timing.clocked_by" clock;
    let h = constant "Timing.clocked_by ~t_hold:" t_hold in
    if h >= 1 lsl Chip.hold_bits then err "Timing.clocked_by ~t_hold: %d cycles; less than 2^%d (isa.ml's HOLD)" h Chip.hold_bits;
    let p = constant "Timing.clocked_by ~min_period:" min_period in
    let settle = latency_in + h + latency_out in
    if not (settle < (p / 2) - 1) then
      err "Timing.clocked_by: 3 + t_hold (%d cycles) is not less than min_period/2 - 1 (%d cycles)" settle ((p / 2) - 1);
    Clocked_by { clock; sample; t_hold; min_period }

  let pulses ~zero ~one ?read () =
    (match zero, one with
    | [], _ | _, [] -> err "Timing.pulses: empty symbol"
    | (a, _) :: _, (b, _) :: _ when a <> b -> err "Timing.pulses: different starting levels"
    | _ -> ());
    let r = Option.map (constant "Timing.pulses ~read:") read in
    let check symbol =
      List.iter (fun (_, t) -> at_least 1 "pulse" t) symbol;
      (* the line slot holds each symbol (isa.ml SYM) *)
      if List.length symbol > Chip.symbol_segments then
        err "Timing.pulses: a symbol of %d levels; at most %d" (List.length symbol) Chip.symbol_segments;
      List.iter
        (fun (_, t) ->
          let k = constant "Timing.pulses: a pulse of" t in
          if k >= 1 lsl Chip.symbol_bits then err "Timing.pulses: a pulse of %d cycles; less than 2^%d" k Chip.symbol_bits)
        symbol;
      match r, symbol_length symbol with
      | Some r, Some n when r >= n -> err "Timing.pulses: read outside symbol"
      | _ -> ()
    in
    check zero;
    check one;
    (match r with
    | Some r when level_at zero r <> None && level_at zero r = level_at one r -> err "Timing.pulses: the symbols have the same level at ~read"
    | _ -> ());
    Pulses { zero; one; read }
end

(* A line's distinct run-time lengths (pulses are constants). *)
let line_lengths timing =
  let lengths =
    match timing with
    | Period { bit; _ } -> [ bit ]
    | Clocked { t_low; t_high; _ } -> [ t_low; t_high ]
    | Clocked_by _ | Pulses _ -> []
  in
  List.sort_uniq compare (List.filter_map (function Cycles_of (x, _) -> Some x | Cycles _ -> None) lengths)

let line ?tx ?rx ?idle ?(bit_order = Msb_first) ?(coding = Nrz) timing =
  let pins = Option.fold ~none:[] ~some:members tx in
  (match tx, rx with
  | Some t, Some r when List.length (members t) <> List.length (members r) ->
      err "line: tx has %d lanes, rx %d; a line's lanes are the same on both (isa.ml LN)" (List.length (members t)) (List.length (members r))
  | _ -> ());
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
  (* the bit unit takes a line's run-time lengths from copies of their
     registers (isa.ml CP), each one register or a pair *)
  List.iter
    (fun x ->
      if width x > Chip.length_bits then
        err "line: a run-time length of %d bits (%s); at most %d" (width x) (show x) Chip.length_bits)
    (line_lengths timing);
  (match (coding, timing) with
  | Manchester, (Pulses _ | Clocked _ | Clocked_by _) -> err "line: Manchester needs a Timing.period line"
  | Manchester, Period { sample = Some _; _ } | Manchester, Period { resync = Some _; _ } ->
      err "line: Manchester places its own reads (no ~sample or ~resync)"
  | _ -> ());
  { tx; rx; idle; timing; bit_order; coding }

(* ---------------- Items ---------------- *)

(* A count the bit unit reads (~bits, ~words, skip): one register, or a
   constant of 16 bits (isa.ml DATA X, STREAM / SKIP X and N). *)
let bit_count what n =
  match const_value n with
  | Some k -> if k >= 1 lsl Chip.word_bits then err "%s %d: less than 2^%d" what k Chip.word_bits
  | None ->
      register_operand what n;
      if width n > Chip.word_bits then err "%s %s: a run-time count of %d bits; at most %d (one register)" what (show n) (width n) Chip.word_bits

(* A concatenation's parts, an expression as one. *)
let parts x = match x.e with Concat l -> l | _ -> [ x ]

let field ?bits ?into x =
  if is_const x then err "field %s: a constant is not data; use expect or reserved" (show x);
  if width x = 0 then err "field: 0 bits";
  Option.iter
    (fun n ->
      if width n = 0 then err "field ~bits: 0 bits";
      match const_value n with
      | None when is_const n -> () (* wider than any field: all *)
      | None -> bit_count "field ~bits" n
      | Some k ->
          (* a constant count goes in the first DATA piece (isa.ml N) *)
          if k < width x && k >= min 255 (if width x <= 255 then width x else Chip.constant_count) then
            err "field ~bits:%d of a %d-bit field: a constant count under %d (isa.ml DATA N, in its first piece)" k (width x)
              Chip.constant_count)
    bits;
  (* checked here, as a receive drops ~into *)
  Option.iter
    (fun y ->
      destinations "field ~into" y;
      if width y <> width x then err "field ~into: expected %d bits" (width x);
      (* one DATA item per part sends a part and reads into its twin (isa.ml DATA INTO) *)
      if List.map width (parts x) <> List.map width (parts y) then
        err "field %s ~into:%s: the parts do not line up (%s bits sent, %s read into); give ~into the parts of the field"
          (show x) (show y) (String.concat "+" (List.map (fun p -> string_of_int (width p)) (parts x)))
          (String.concat "+" (List.map (fun p -> string_of_int (width p)) (parts y))))
    into;
  [ Field { x; bits; into } ]

let expect ~else_ c = const "expect" c; [ Expect (c, flat else_) ]
let reserved c = const "reserved" c; [ Reserved c ]

let skip n =
  if width n = 0 then err "skip: empty count";
  bit_count "skip" n;
  [ Skip n ]

let stream ?words ?until ?count ?into ?else_ ch =
  let what = "stream " ^ ch.chan_name in
  (match words, until, count with
  | Some _, _, Some _ -> err "%s: ~words or ~count, not both" what
  | _, Some _, None -> err "%s ~until: give ~count, for the number of words" what
  | _ -> ());
  (* a pushed word is one entry (isa.ml section 6: a reader pushes one entry) *)
  if ch.to_host && ch.chan_width > Chip.pushed_bits then
    err "%s: %d-bit words; a stream pushes words of at most %d bits (one entry; push wider ones from a var)" what ch.chan_width
      Chip.pushed_bits;
  Option.iter
    (fun (d : Ir.channel) ->
      if ch.to_host then err "%s ~into:%s: ~into is for a sender, which streams from a from_host FIFO" what d.chan_name;
      if d.chan_width > Chip.pushed_bits then
        err "%s ~into:%s: %d-bit words; a stream pushes words of at most %d bits" what d.chan_name d.chan_width Chip.pushed_bits;
      if d.chan_width <> ch.chan_width then
        err "%s ~into:%s: %d-bit words into a %d-bit FIFO" what d.chan_name ch.chan_width d.chan_width)
    into;
  Option.iter (watched (what ^ " ~until")) until;
  (* the bit unit counts into one register *)
  Option.iter
    (fun n ->
      match n.e with
      | Reg ((Var | Result), _, _) when n.width > 1 && n.width <= Chip.count_bits -> ()
      | _ ->
          err "%s ~count:%s: one var or result of 2 to %d bits (the words are counted into one register)" what (show n)
            Chip.count_bits)
    count;
  let words = if count = None then Some (Option.value words ~default:vdd) else None in
  Option.iter
    (fun w ->
      if width w = 0 then err "%s ~words: 0 bits" what;
      bit_count (what ^ " ~words") w;
      match const_value w with
      | Some k when (not ch.to_host) && k > ch.chan_depth -> err "%s ~words:%d: the FIFO holds %d" what k ch.chan_depth
      | _ -> ())
    words;
  [ Stream { ch; words; until; count; into; else_ = Option.map flat else_ } ]

let has_skip = exists_item (function Skip _ -> true | _ -> false)

let crc ?(init = 0) ?(xor_out = 0) ?ok ~width ~poly over =
  let over = flat over in
  let widest = Chip.largest (fun c -> c.Chip.crc_bits) in
  if width < 1 || width > widest then err "crc ~width:%d: 1..%d" width widest;
  if poly = 0 then err "crc ~poly:0";
  (* the residue check of a stream ~count's CRC is exact only then (isa.ml OKW) *)
  if poly land 1 = 0 && List.exists (exists_item (function Stream { count = Some _; _ } -> true | _ -> false)) over then
    err "crc ~poly:0x%x over a stream ~count: an odd poly (its x^0 term set)" poly;
  if over = [] then err "crc over nothing";
  if width = 1 && List.exists (exists_item (function Crc { width = 1; _ } -> true | _ -> false)) over then
    err "crc inside crc: an engine runs one parity at a time";
  if List.exists has_skip over then err "crc over a skip: nobody drives those bits";
  (* one CRC unit, and a parity flop beside it *)
  if width > 1 && List.exists (exists_item (function Crc { width; _ } -> width > 1 | _ -> false)) over then
    err "crc inside crc: an engine runs one CRC wider than 1 bit at a time (parity inside is fine)";
  let fits what v = if v < 0 || v >= 1 lsl width then err "crc %s:0x%x: more than %d bits" what v width in
  fits "~poly" poly;
  fits "~init" init;
  fits "~xor_out" xor_out;
  Option.iter (one_bit "crc ~ok") ok;
  [ Crc { width; poly; init; xor_out; ok; over } ]

let stuffed ?value ?else_ ~after over =
  Option.iter (fun v -> one_bit "stuffed ~value" v; const "stuffed ~value" v) value;
  let over = flat over in
  if after < 1 || after > Chip.stuff_after then err "stuffed ~after:%d: 1..%d (isa.ml's STF)" after Chip.stuff_after;
  if over = [] then err "stuffed over nothing";
  if List.exists (exists_item (function Stuffed _ -> true | _ -> false)) over then err "stuffed inside stuffed";
  if List.exists has_skip over then err "stuffed over a skip: nobody drives those bits";
  if List.exists (exists_item (function By_receiver _ -> true | _ -> false)) over then
    err "stuffed over a by_receiver: the run would change hands";
  if List.exists (exists_item (function Chars _ -> true | _ -> false)) over then err "stuffed around chars";
  [ Stuffed { after; value; over; else_ = Option.map flat else_ } ]

(* How many of [x]'s low bits are known to be 0 (n @: zero 3 has 3). *)
let rec low_zeros x =
  match x.e with
  | Const b ->
      let rec count i = if i >= 0 && b.[i] = '0' then 1 + count (i - 1) else 0 in
      count (String.length b - 1)
  | Concat l ->
      (* from the last (lowest) part up, while the parts are all zeros *)
      let add (total, going) part =
        if not going then (total, false)
        else
          let z = low_zeros part in
          (total + z, z = width part)
      in
      fst (List.fold_left add (0, true) (List.rev l))
  | _ -> 0

(* [x]'s value modulo [m], if known: a constant, or a multiple of [m] (a
   power of 2) by its low 0s. *)
let modulo m x =
  match const_value x with
  | Some k -> Some (k mod m)
  | None -> if m land (m - 1) = 0 && (1 lsl low_zeros x) mod m = 0 then Some 0 else None

(* The possible lengths in bits of [items] modulo [m] (8: characters; a
   line's lanes, where a skip counts bit times), after [from], or None if
   one cannot be told. *)
let rec lengths ?(m = 8) ?(from = [ 0 ]) items =
  let item = function
    | Field { x; bits = None; _ } | Expect (x, _) | Reserved x -> Some [ width x mod m ]
    | Field { x; bits = Some n; _ } -> (
        match const_value n, modulo m n with
        | Some k, _ -> Some [ min (width x) k mod m ]
        | None, Some 0 -> Some [ 0; width x mod m ] (* fewer bits than x, or all of them *)
        | _ -> None)
    | Stream { ch; _ } when ch.chan_width mod m = 0 -> Some [ 0 ]
    | Stream { ch; words = Some words; _ } -> Option.map (fun k -> [ ch.chan_width * k mod m ]) (modulo m words)
    | Skip _ when m <> 8 -> Some [ 0 ]
    | Skip n -> Option.map (fun k -> [ k ]) (modulo m n)
    | Branch (_, a, b) -> (
        match lengths ~m a, lengths ~m b with
        | Some x, Some y -> Some (x @ y)
        | _ -> None)
    | Crc { width; over; _ } -> Option.map (List.map (( + ) width)) (lengths ~m over)
    | By_receiver over | Monitored { over; _ } | Arbitration { over; _ } -> lengths ~m over
    | Chars _ when m = 8 -> Some [ 0 ] (* checks its own *)
    | _ -> None
  in
  let add sums n =
    match sums, item n with
    | Some sums, Some widths ->
        Some (List.sort_uniq compare (List.concat_map (fun s -> List.map (fun w -> (s + w) mod m) widths) sums))
    | _ -> None
  in
  List.fold_left add (Some from) items

let chars ?parity ?ok ?else_ ~stop over =
  let over = flat over in
  if stop < 1 || stop > Chip.stop_bits then err "chars ~stop:%d: 1..%d stop bits (isa.ml's CHR)" stop Chip.stop_bits;
  if List.exists (exists_item (function Stuffed _ -> true | _ -> false)) over then err "chars around stuffed";
  (match lengths over with
  | Some l when List.for_all (( = ) 0) l -> ()
  | Some _ -> err "chars: expected whole characters"
  | None -> err "chars: a length here may not be whole characters (a run-time count must be a multiple of 8, e.g. n @: zero 3)");
  Option.iter (one_bit "chars ~ok") ok;
  [ Chars { parity; stop; ok; over; else_ = Option.map flat else_ } ]

let by_receiver l = [ By_receiver (flat l) ]
let monitored ~else_ over = [ Monitored { over = flat over; else_ = flat else_ } ]
let arbitration ~won over =
  one_bit "arbitration ~won" won;
  let over = flat over in
  (* after a loss a field is read into itself: one write, not two (isa.ml RF W, FL's two ports with won) *)
  if List.exists (exists_item (function Field { into = Some _; _ } -> true | _ -> false)) over then
    err "arbitration: a field ~into inside; after a loss the field is read into its own var";
  [ Arbitration { won; over } ]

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
  | Chars r -> Chars { r with over = l r.over; ok = (if reads then r.ok else None); else_ = (if reads then r.else_ else None) }
  | Monitored r -> Monitored { over = l r.over; else_ = (if reads then [] else r.else_) }
  | Arbitration r -> Arbitration { r with over = l r.over }
  | By_receiver x -> By_receiver (List.map (strip ~sending ~reads:(not reads)) x)
  | Branch (c, a, b) -> Branch (c, l a, l b)
  | n -> n

(* An item that has no bits if its count is 0. *)
let may_be_empty n =
  let zero_or_run_time x = match const_value x with Some k -> k = 0 | None -> true in
  match n with
  | Field { bits = Some x; _ } | Skip x | Stream { words = Some x; _ } -> zero_or_run_time x
  | _ -> false

(* Two stuffed (or two chars, the second with ~ok) regions with the same
   parameters and no bit between would run as one (isa.ml section 6: a
   region spans consecutive items whose contexts have it): a build error,
   on every path. *)
let adjacent_regions what f =
  let key = function
    | Stuffed { after; value; _ } -> Some (`Stuffed (after, value))
    | Chars { parity; stop; _ } -> Some (`Chars (parity, stop))
    | _ -> None
  in
  (* a chars that follows one alike differs only in its ~ok (CHR's OK runs on) *)
  let starts n k = match n with Chars { ok = None; _ } -> [] | _ -> [ k ] in
  (* a list's (firsts, lasts, may have no bits) *)
  let rec list l =
    List.fold_left
      (fun (firsts, lasts, empty) n ->
        let f, la, e = node n in
        List.iter
          (fun k -> if List.mem k lasts then err "%s: two stuffed or chars regions alike with no bit between (they would run as one)" what)
          f;
        ((if empty then firsts @ f else firsts), (if e then lasts @ la else la), empty && e))
      ([], [], true) l
  and node n =
    match key n, n with
    | Some k, (Stuffed { over; _ } | Chars { over; _ }) -> ignore (list over); (starts n k, [ k ], false)
    | _, Branch (_, a, b) ->
        let fa, la, ea = list a and fb, lb, eb = list b in
        (fa @ fb, la @ lb, ea || eb)
    | _, (Crc { over; _ }) -> let f, _, _ = list over in (f, [], false)
    | _, (Monitored { over; _ } | Arbitration { over; _ } | By_receiver over) -> list over
    | _ -> ([], [], may_be_empty n)
  in
  ignore (list f)

let frame what ~reads f =
  match flat f with
  | [] -> err "%s: an empty frame" what
  | f ->
      adjacent_regions what f;
      let rec count n = (match n with Arbitration _ -> 1 | _ -> 0) + List.fold_left (fun k x -> k + count x) 0 (sub_items n) in
      let arbitrations = List.fold_left (fun k x -> k + count x) 0 f in
      if arbitrations > 1 then err "%s: more than one arbitration" what;
      (* after losing arbitration a sender reads too: a stream says where to *)
      let streams into = List.exists (exists_item (function Stream s -> (s.into <> None) = into | _ -> false)) f in
      if (not reads) && arbitrations = 1 && streams false then
        err "%s: a stream in a frame with an arbitration needs ~into, for what it reads after a loss" what;
      if (not reads) && arbitrations = 0 && streams true then
        err "%s: a stream ~into pushes only after losing arbitration, and this frame has none" what;
      if reads && streams true then err "%s: a stream ~into is for a send (a receive pushes to the stream's own FIFO)" what;
      if arbitrations = 1 && not reads then f else List.map (strip ~sending:(not reads) ~reads) f

let send l f = [ Send (l, frame "send" ~reads:false f) ]
let receive ?hunt ?within ?(else_ = []) l f =
  match hunt with
  | None ->
      if within <> None || else_ <> [] then err "receive ~within and ~else_ need ~hunt";
      [ Receive (l, None, frame "receive" ~reads:true f) ]
  | Some pattern ->
      const "receive ~hunt" pattern;
      if width pattern > Chip.hunt_bits then err "receive ~hunt: %d bits; at most %d" (width pattern) Chip.hunt_bits;
      if within = None && else_ <> [] then err "receive ~else_ needs ~within";
      (* the bound is a constant up to Chip.within_constant, else one register or a pair *)
      Option.iter
        (fun n ->
          if width n = 0 then err "receive ~within: 0 bits";
          register_operand "receive ~within" n;
          if width n > Chip.length_bits then err "receive ~within: %d bits; at most %d" (width n) Chip.length_bits)
        within;
      let f = if flat f = [] then [] else frame "receive" ~reads:true f (* the hunt alone *) in
      [ Receive (l, Some { pattern; within; else_ = flat else_ }, f) ]
let drive p l = single "drive" p; [ Drive (p, l) ]
let hold t = at_least 1 "hold" t; [ Hold t ]

let wait ?timeout ?(else_ = []) ?elapsed c =
  Option.iter (destinations "wait ~elapsed") elapsed;
  (* a timed step writes ~elapsed into one register or a pair *)
  Option.iter
    (fun d ->
      match d.e with
      | Reg ((Var | Result), _, _) when d.width > 1 -> ()
      | _ -> err "wait ~elapsed:%s: one var or result of 2 bits or more (the count goes into one register)" (show d))
    elapsed;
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

let code e ~width =
  let i = index "errors" e in
  if i >= 1 lsl min width 8 then err "code: error index %d does not fit in %d bits" i width;
  of_int ~width i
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

(* The machines with an ~on that can be the last step of [l]: they end
   with it. *)
let rec ending_ons l =
  match List.rev l with
  | (Machine { on; states; _ } as m) :: _ -> (if on <> [] then [ m ] else []) @ List.concat_map (fun (_, b) -> ending_ons b) states
  | Branch (_, a, b) :: _ -> ending_ons a @ ending_ons b
  | Wait (_, _, _, e) :: _ | Receive (_, Some { else_ = e; _ }, _) :: _ -> ending_ons e
  | _ -> []

(* A machine with an ~on that starts as soon as it (one built alike: the
   same code) has ended keeps its entries armed, so a condition that holds
   then is not seen as it starts (isa.ml: an entry fires on 0 to 1 while
   armed). A build error: some step must come between. *)
let rec restarts l =
  let rec pairs = function
    | a :: (Machine { on = _ :: _; _ } as b) :: rest ->
        if List.mem b (ending_ons [ a ]) then
          err "machine with ~on, right after itself: its ~on entries stay armed, so it would not see a condition that holds as it starts again; put a step between";
        pairs (b :: rest)
    | _ :: rest -> pairs rest
    | [] -> ()
  in
  pairs l;
  List.iter (fun n -> List.iter restarts (arms n)) l

let pop ch ~into =
  destinations "pop ~into" into;
  if width into <> ch.chan_width then
    err "pop %s ~into:%s: a %d-bit FIFO into %d bits" ch.chan_name (show into) ch.chan_width (width into);
  (* the engine fills each 16-bit word of a var from one 16-bit entry of
     the FIFO word (isa.ml POP), so no word may straddle two *)
  let parts = match into.e with Concat l -> List.rev l | _ -> [ into ] in
  ignore
    (List.fold_left
       (fun lo (x : Ir.expr) ->
         if x.width > 1 then
           List.iter
             (fun i ->
               let a = lo + (Chip.word_bits * i) and b = lo + min x.width (Chip.word_bits * (i + 1)) - 1 in
               if a / Chip.word_bits <> b / Chip.word_bits then
                 err "pop %s ~into:%s: %s's bits %d..%d of the word span two of the FIFO's 16-bit entries; put a var's 16-bit words inside entries (split it, or pop into one var and select)"
                   ch.chan_name (show into) (show x) a b)
             (List.init (chunks x.width) Fun.id);
         lo + x.width)
       0 parts);
  [ Pop (ch, into) ]

let push ch x =
  if width x <> ch.chan_width then err "push %s: %d bits into a %d-bit FIFO" (show x) (width x) ch.chan_width;
  [ Push (ch, x) ]

let ( := ) dst x =
  destinations ":=" dst;
  if width dst <> width x then err "%s := %s: %d bits := %d bits" (show dst) (show x) (width dst) (width x);
  [ Assign (dst, x) ]

(* ---------------- Step costs ---------------- *)

let widest l = List.fold_left (fun m (y : Ir.expr) -> max m y.width) 0 l

let rec time_exprs = function
  | Cycles _ -> []
  | Cycles_of (x, bound) -> x :: List.concat_map time_exprs (Option.to_list bound)

let rec uninverted x = match x.e with Op ("~:", [ a ]) -> uninverted a | _ -> x
let is_flag x = match (uninverted x).e with Reg (Var, _, _) -> x.width = 1 | _ -> false
let is_zero x = match x.e with Const b -> not (String.contains b '1') | _ -> false

(* A concatenation's pieces: each part's bits that land in one 16-bit word
   of the result, but none for a part of 0s. *)
let pieces l =
  let add (lo, k) x =
    let k = if is_zero x then k else k + ((lo + x.width - 1) / 16) - (lo / 16) + 1 in
    (lo + x.width, k)
  in
  snd (List.fold_left add (0, 0) (List.rev l))

(* Whether [x] is complemented an odd number of times. *)
let rec inverted x = match x.e with Op ("~:", [ a ]) -> not (inverted a) | _ -> false

(* The 16-bit words of constant bits [b] (MSB first), low first: not 0. *)
let word_set b =
  let n = String.length b in
  List.init (chunks n) (fun i -> let lo = max 0 (n - (16 * (i + 1))) in String.contains (String.sub b lo (n - (16 * i) - lo)) '1')

(* Constants loaded into a register first (isa.ml section 9), 1 per 16-bit
   word: a mux2 on a 1-bit var takes one constant arm as IMM MUX's imm (sel
   C or ~C; the other arm a register, ZERO for 0s), so with both constant,
   the words where both are not 0; a mux on a selector that is not a 1-bit
   var takes a constant case 0 by IMM SEL in word 0 only, so its words 1
   and up that are not 0. Stored by [:=] into one var, the load goes into
   that var, for free ([assign_ops]). *)
let loads x =
  match x.e with
  | Mux (s, [ { e = Const a; _ }; { e = Const b; _ } ]) when is_flag s && x.width > 1 ->
      List.length (List.filter Fun.id (List.map2 ( && ) (word_set a) (word_set b)))
  | Mux (s, { e = Const b; _ } :: _ :: _) when not (is_flag s) -> List.length (List.filter Fun.id (List.tl (word_set b)))
  | _ -> 0

(* Cycles for the operators in [x]: 1 per operator per 16 bits of its
   widest input; a concatenation, 1 per piece; an n-way mux, n - 1 per 16
   bits, and 1 more for a selector that is not a 1-bit var ([loads] more);
   1 per select per 16 bits it selects; a [log_shift], 1 per 16 bits, and
   1 more to put the amount in a register (isa.ml FSHP's B) unless an op
   computes it there (not a flag: BSET) or it is a var of 2 bits or more;
   [~:] is free. A [stable]'s condition is watched, not computed; its
   run-time length and a run-time [~words] are copied, an expression worked
   out into its own register ([store_ops]). *)
(* Cycles for a value the engine reads in place from a register (a timed
   length, [~bits], [~words], [skip], [~within], a line's length, a
   [log_shift]'s operand): a [~:] with no op to fold into costs 1 per 16
   bits. *)
let rec in_place x = match ops x with 0 when inverted x -> chunks x.width | k -> k

and ops x =
  let sum l = List.fold_left (fun s y -> s + ops y) 0 l in
  match x.e with
  | Op (("*:" | "*+"), _) -> err "%s: a multiply is not done in a step" (show x)
  | Op ("~:", [ a ]) -> ops a
  | Op (_, l) -> chunks (widest l) + sum l
  | Concat l -> pieces l + sum l
  | Mux (s, l) ->
      if (not (is_flag s)) && width s > Chip.selector_bits then
        err "%s: a mux selector of %d bits; at most %d (or a 1-bit var)" (show x) (width s) Chip.selector_bits;
      if x.width = 1 && width s > 1 then
        err "%s: a mux of 1-bit values on a %d-bit selector (select the bit with log_shift srl, then lsb)" (show x) (width s);
      if List.length l > Chip.mux_cases then err "%s: a mux of %d cases; at most %d (isa.ml MUX's PR >= k)" (show x) (List.length l) Chip.mux_cases;
      ((List.length l - 1) * chunks (widest l)) + (if is_flag s then 0 else 1) + loads x + inverted_arm x + sum (s :: l)
  | Shift (by, l) ->
      (* isa.ml FSHP takes the amount from any register (B), the operand
         from its own (a ~: is read in place) *)
      let a = List.hd l (* shifted by 0 *) in
      let computed = ops by > 0 && width by > 1 in
      let in_register = (match by.e with Reg _ -> true | _ -> false) && width by > 1 in
      chunks x.width + (if computed || in_register then 0 else 1) + ops by + in_place a
  | Select (a, hi, lo) -> chunks (hi - lo + 1) + ops a
  | Stable _ | Has_data _ | Has_room _ -> timer_ops x
  | _ -> 0

(* The cost of the [stable] lengths and [~words] in a watched condition [c]
   (the condition unit checks [c] itself for free), the [stable]s inside a
   [stable] too, each distinct one once. *)
and timer_ops c =
  let rec timers x =
    match x.e with
    | Stable (inner, _) -> x :: timers inner
    | Has_data _ | Has_room _ -> [ x ]
    | Op (_, l) -> List.concat_map timers l
    | _ -> []
  in
  List.fold_left
    (fun k x ->
      k
      +
      match x.e with
      | Stable (_, Cycles_of (y, _)) -> store_ops y
      | (Has_data (_, w) | Has_room (_, w)) when not (is_const w) -> store_ops w
      | _ -> 0)
    0
    (List.sort_uniq compare (timers c))

(* A mux2 on a 1-bit var with a constant arm (isa.ml IMM MUX, D := sel ?
   imm : A, no INV): a [~:] var as the other arm is complemented first, 1
   per 16 bits, unless the constant is loaded ([loads]: then RUN MUX inverts). *)
and inverted_arm x =
  match x.e with
  | Mux (s, [ a; b ]) when is_flag s && x.width > 1 && loads x = 0 ->
      let inv y = inverted y && ops y = 0 && not (is_const (uninverted y)) in
      if (is_const a && inv b) || (is_const b && inv a) then chunks x.width else 0
  | _ -> 0

(* Cycles for a run-time stable length or threshold (isa.ml section 9): a
   var is copied (CP), free; an expression is worked out into its own
   register, its ops (a [~:] var: 1 per 16 bits). *)
and store_ops x = in_place x

(* [x := e]'s cycles for [e]: a [loads] at its top goes into the var, if it
   is one (into a concatenation, the stores are its moves). *)
let assign_ops d x = ops x - match d.e with Concat _ -> 0 | _ -> loads x


(* A [~within]: a constant up to Chip.within_constant goes in the item, a
   larger one is loaded into a register (1 per 16 bits). *)
let within_ops n =
  match const_value n with
  | Some k -> if k <= Chip.within_constant then 0 else if k < 1 lsl Chip.word_bits then 1 else 2
  | None -> in_place n

(* Cycles to store into [d]: per register, 1 per 16 bits. *)
let rec stores d = match d.e with Concat l -> List.fold_left (fun s y -> s + stores y) 0 l | _ -> chunks d.width

let clock_pin = function
  | Clocked { clock; _ } | Clocked_by { clock; _ } -> Some clock
  | _ -> None

let line_pins l =
  List.concat_map members (List.filter_map Fun.id [ l.tx; l.rx; clock_pin l.timing ])

let timing_times = function
  | Period { bit; sample; resync } -> bit :: Option.to_list sample @ Option.to_list resync
  | Clocked { t_low; t_high; t_hold; _ } -> [ t_low; t_high; t_hold ]
  | Clocked_by { t_hold; _ } -> [ t_hold ]
  | Pulses { zero; one; read } -> Option.to_list read @ List.map snd (zero @ one)

(* The stream ~until conditions in a frame. *)
let rec untils n = (match n with Stream { until = Some c; _ } -> [ c ] | _ -> []) @ List.concat_map untils (sub_items n)

(* What a frame works out between two bits (Lines: due) runs one after
   another in the gap before the next bit (isa.ml section 8: the work
   between two bits, plus 1 per item word after the first issued there):
   its tests, the next item's own work below, and 1 for each item before
   it that may have no bits (a run-time count of 0) whose word is issued
   in the gap too. *)
let own_work ~sending = function
  | Field { x; bits; _ } -> (if sending then ops x else 0) + Option.fold ~none:0 ~some:in_place bits
  | Skip n -> in_place n
  | Stream { words; _ } -> Option.fold ~none:0 ~some:in_place words
  | _ -> 0

(* The gap before the next bit: [work] cycles of work since the bit
   before; [words], the item words issued in it so far (the next item's is
   then not the first); [queued]: nothing yet since a bit, so the next
   item's word went into the bit unit's queue while that bit ran (isa.ml:
   a queue of 2) and is not issued in the gap. *)
type gap = { work : int; words : int; queued : bool }

let after_bit = { work = 0; words = 0; queued = true }
let frame_start = { work = 0; words = 0; queued = false }

(* The cycles before an item's first bit, [own] its own work. *)
let gap_cost g own = g.work + own + g.words

(* After an item: a bit, or (one that may have none) its word in the gap. *)
let after_item g n own =
  if not (may_be_empty n) then after_bit
  else if g.queued && own = 0 then { g with queued = false }
  else { work = g.work + own; words = g.words + 1; queued = false }

let after_test g c = { g with work = g.work + 1 + ops c; queued = false }

(* The gaps of a frame, path by path: from the states [st] (a gap, and
   whether a bit has come), [at k ~first] is called with the cycles [k]
   before each item's first bit ([first]: the frame's first); gives the
   states after [items]. *)
let rec gaps ~sending ~at st items =
  let uniq = List.sort_uniq compare in
  match items with
  | [] -> st
  | n :: rest ->
      let st =
        match n with
        | Branch (c, a, b) ->
            let st = List.map (fun (g, seen) -> (after_test g c, seen)) st in
            uniq (gaps ~sending ~at st a @ gaps ~sending ~at st b)
        | By_receiver l -> gaps ~sending:(not sending) ~at st l
        | Crc { over; _ } ->
            (* then its CRC bits *)
            List.iter (fun (g, seen) -> at n (gap_cost g 0) ~first:(not seen)) (gaps ~sending ~at st over);
            [ (after_bit, true) ]
        | Stuffed { over; _ } | Chars { over; _ } | Monitored { over; _ } | Arbitration { over; _ } -> gaps ~sending ~at st over
        | _ ->
            let w = own_work ~sending n in
            List.iter (fun (g, seen) -> at n (gap_cost g w) ~first:(not seen)) st;
            let bits = (after_bit, true) in
            if may_be_empty n then uniq (bits :: List.map (fun (g, seen) -> (after_item g n w, seen)) st) else [ bits ]
      in
      gaps ~sending ~at st rest

(* Cycles to work out what a frame's first bit needs (in the bit before
   it: for a transfer that continues a grid, with the steps between). *)
let lead ~sending items =
  let most = ref 0 in
  ignore (gaps ~sending ~at:(fun _ k ~first -> if first then most.contents <- max !most k) [ (frame_start, false) ] items);
  !most

(* The work after a frame's last bit (tests, and items with no bits whose
   words issue then): the run after the transfer waits for it. A path with
   no bit at all has no last bit to count from. *)
let trailing ~sending items =
  List.fold_left
    (fun m (g, seen) -> if seen then max m (g.work + g.words) else m)
    0
    (gaps ~sending ~at:(fun _ _ ~first:_ -> ()) [ (frame_start, false) ] items)

(* A sender's stream ~else_ for an underrun: it runs as the stream's word
   would become current, after the work in the gap before it (isa.ml
   section 6), so its run starts with that work. *)
let underrun_starts items =
  let starts = ref [] in
  ignore
    (gaps ~sending:true
       ~at:(fun n k ~first:_ -> match n with Stream { else_ = Some e; _ } -> starts.contents <- (e, k) :: !starts | _ -> ())
       [ (frame_start, false) ] items);
  fun e -> List.fold_left (fun m (e', k) -> if e' == e then max m k else m) 0 !starts

(* Whether a frame's first bit is due at its change (this side drives it)
   rather than its read; None if it is never due (a chars start bit we
   send). A chars start bit we read is due at its change: we must be
   waiting for its fall. Where branches differ, the change: it is sooner. *)
let either a b =
  match a, b with
  | Some x, Some y -> Some (x || y)
  | Some x, None | None, Some x -> Some x
  | None, None -> None

let rec first_ours ~sending items =
  match items with
  | Chars _ :: _ -> if sending then None else Some true
  | Branch (_, a, b) :: rest -> either (first_ours ~sending (a @ rest)) (first_ours ~sending (b @ rest))
  | (Crc { over; _ } | Stuffed { over; _ } | Monitored { over; _ } | Arbitration { over; _ }) :: _ ->
      first_ours ~sending over
  | By_receiver l :: _ -> first_ours ~sending:(not sending) l
  | Skip _ :: _ -> Some false (* nobody drives it *)
  | _ -> Some sending

(* Cycles to work out what a timed step needs as it starts: its run-time
   lengths, those of the [stable]s it watches, and its first bit's. *)
let setup t =
  let times =
    match t with
    | Hold t | Wait (_, Some t, _, _) -> [ t ]
    | Send (l, _) | Receive (l, _, _) -> timing_times l.timing
    | _ -> []
  in
  let within = match t with Receive (_, Some { within = Some n; _ }, _) -> within_ops n | _ -> 0 in
  let watched =
    match t with
    | Wait (c, _, _, _) -> [ c ]
    | Receive (_, _, f) -> List.concat_map untils f
    | _ -> []
  in
  let first = match t with Send (_, f) -> lead ~sending:true f | Receive (_, _, f) -> lead ~sending:false f | _ -> 0 in
  (* a stream ~count's UNTIL header, a run word (isa.ml section 6) *)
  let counted = exists_item (function Stream { count = Some _; _ } -> true | _ -> false) in
  let header = match t with Receive (_, _, f) when List.exists counted f -> 1 | _ -> 0 in
  List.fold_left (fun k x -> k + in_place x) 0 (List.concat_map time_exprs times)
  + List.fold_left (fun k c -> k + timer_ops c) 0 watched
  + within + first + header

(* A run so far: its cycles, and its costliest step's. *)
let add k (run, step) = (run + k, max step k)

(* A frame-buffer FIFO's word: k entries of 16 bits (one for words of at
   most 8 bits). *)
let fb_entries (ch : Ir.channel) = chunks ch.chan_width

(* channel.ml's contract (isa.ml section 9; nothing can absorb the slack: a
   run's words go in order, a bit when due): a take (a stream word, a pop's
   last word) and a pop's read come k cycles or more after the take before;
   busy (a take and its k - 1 cycles after, a push's entry) at most
   Chip.fb_busy cycles running. [fb]: per frame buffer, its last take and
   its busy streak, in the run's cycles (-1: the cycle before it starts). *)
type fb_state = { take : int option; busy : (int * int) option }

let access ~take ~read ~busy fb (ch : Ir.channel) t =
  if not (frame_buffer ch) then fb
  else
    let k = fb_entries ch in
    let st = Option.value (List.assoc_opt ch.chan_id fb) ~default:{ take = None; busy = None } in
    (match st.take with
    | Some t0 when read && t - t0 < k ->
        err "%s: a frame-buffer FIFO of %d-entry words: a take or pop %d cycles after the take before; at least %d (put a step between)"
          ch.chan_name k (t - t0) k
    | _ -> ());
    let busy =
      if busy = 0 then st.busy
      else
        let e' = t + busy - 1 in
        match st.busy with Some (a, e) when t <= e + 1 -> Some (a, max e e') | _ -> Some (t, e')
    in
    (match busy with
    | Some (a, e) when e - a + 1 > Chip.fb_busy ->
        err "%s: a frame-buffer FIFO busy %d cycles running; at most %d (put a step between)" ch.chan_name (e - a + 1) Chip.fb_busy
    | _ -> ());
    (ch.chan_id, { take = (if take then Some t else st.take); busy }) :: List.remove_assoc ch.chan_id fb

let fb_take fb ch t = access ~take:true ~read:true ~busy:(fb_entries ch) fb ch t
let fb_read fb ch t = access ~take:false ~read:true ~busy:0 fb ch t
let fb_push fb ch t = access ~take:false ~read:false ~busy:1 fb ch t

(* The FIFOs a send takes from at its first bit: taken as the step starts
   (past items that may have no bits). *)
let rec first_takes = function
  | [] -> []
  | n :: rest ->
      (match n with
      | Stream { ch; _ } -> [ ch ]
      | Crc { over; _ } | Stuffed { over; _ } | Chars { over; _ } | Monitored { over; _ } | Arbitration { over; _ } -> first_takes over
      | Branch (_, a, b) -> first_takes (a @ rest) @ first_takes (b @ rest)
      | _ -> [])
      @ if may_be_empty n then first_takes rest else []

(* The FIFOs a frame may push to at its last bit (a reader's stream, or a
   sender's ~into after a loss), seen by the run after it (past items that
   may have no bits). *)
let last_pushes ~sending items =
  let rec go ~sending = function
    | [] -> []
    | n :: before ->
        (match n with
        | Stream { ch; into; _ } -> if sending then Option.to_list into else [ ch ]
        | Crc { over; _ } | Stuffed { over; _ } | Chars { over; _ } | Monitored { over; _ } | Arbitration { over; _ } ->
            go ~sending (List.rev over)
        | By_receiver l -> go ~sending:(not sending) (List.rev l)
        | Branch (_, a, b) ->
            (if a = [] || b = [] then go ~sending before else []) @ go ~sending (List.rev a) @ go ~sending (List.rev b)
        | _ -> [])
        @ if may_be_empty n then go ~sending before else []
  in
  go ~sending (List.rev items)

(* Each path from here to the next step that takes time: its cycles and
   its costliest step's, the pins it drives, and that step. [outer]: where
   each enclosing machine goes on when it ends. *)
let rec runs ?(seen = []) ?(fb = []) ((states, outer) as ctx) cost drove steps =
  let next ?(fb = fb) k = runs ~seen ~fb ctx (add k cost) in
  let now = fst cost in
  match steps with
  | [] -> (
      match outer with
      | [] -> [ (cost, drove, None) ]
      | (st, l, path) :: o -> runs ~seen:path ~fb (st, o) cost drove l)
  | Machine { start; states = inner; on } :: rest ->
      let run, step = cost in
      let run = List.fold_left (fun k (c, _) -> k + timer_ops c) run on in
      runs ~seen:[ start ] ~fb (inner, (states, rest, seen) :: outer) (run, step) drove (List.assoc start inner)
  | ((Send _ | Receive _ | Hold _ | Wait _) as t) :: _ ->
      let cost = add (setup t) cost in
      (match t with Send (_, f) -> ignore (List.fold_left (fun fb ch -> fb_take fb ch (fst cost)) fb (first_takes f)) | _ -> ());
      [ (cost, drove, Some t) ]
  | Fail _ :: _ -> [ (cost, drove, None) ]
  | Goto s :: _ ->
      (* A loop through pop may wait. Count one pass instead of following it forever. *)
      if List.mem s seen then [ (add 1 cost, drove, None) ]
      else runs ~seen:(s :: seen) ~fb (states, outer) (add 1 cost) drove (List.assoc s states)
  | Branch (c, a, b) :: rest ->
      let k = 1 + ops c in
      next k drove (a @ rest) @ next k drove (b @ rest)
  | Pop (ch, d) :: rest ->
      (* 1 POP a cycle, each reading the cursor's word; the last takes it *)
      let k = stores d in
      let fb = List.fold_left (fun fb i -> (if i = k - 1 then fb_take else fb_read) fb ch (now + i)) fb (List.init k Fun.id) in
      next ~fb k drove rest
  | Assign (d, x) :: rest -> next (stores d + assign_ops d x) drove rest
  | Push (ch, x) :: rest ->
      (* its ops, then 1 PUSH a cycle *)
      let n = chunks x.width in
      next ~fb:(List.fold_left (fun fb i -> fb_push fb ch (now + ops x + i)) fb (List.init n Fun.id)) (n + ops x) drove rest
  | Drive (p, _) :: _ when List.memq p drove ->
      err "drive %s twice in one run: a run's drives land together as it ends" p.pin_name
  | Drive (p, _) :: rest -> next 1 (p :: drove) rest
  | _ :: rest -> next 0 drove rest

(* Cycles from a bit's read to when the next bit is due (Lines: due): at
   its change if it is [ours], else at its read, on a line we clock at its
   first edge; at the shortest bits the timing and ~mins allow. None where
   a length has no ~min. *)
let room ~ours (l : line) =
  match l.timing with
  | Period { bit; sample; resync } ->
      (* read p/2 into a bit, or at ~sample; with Manchester 3/4, and the
         next read may come 3/4 bit after the last; a resync may shorten
         a bit by sjw *)
      let manchester = l.coding = Manchester in
      let read p = match sample with Some s -> constant "~sample" s | None -> if manchester then p * 3 / 4 else p / 2 in
      let sjw = Option.fold ~none:0 ~some:(constant "~resync") resync in
      let room p = (if ours then p - read p else if manchester then read p else p) - sjw in
      Option.map room (shortest 4 bit)
  | Clocked_by { min_period; t_hold; _ } ->
      (* each phase is at least p/2 - 1 cycles *)
      let p = constant "Timing.clocked_by ~min_period:" min_period in
      let h = constant "Timing.clocked_by ~t_hold:" t_hold in
      Some (if ours then (p / 2) - 1 + h else 2 * ((p / 2) - 1))
  | Clocked { sample; t_low; t_high; _ } ->
      (* A bit is its first phase, then the second; we read as the second
         starts. The next bit's first edge ends the second phase, and the
         clock makes it only if that bit's item is ready (isa.ml: else it
         is the release): ours or theirs, the next bit is due there. *)
      let _, second = Timing.phases ~sample ~t_low ~t_high in
      shortest 2 second
  | Pulses { zero; one; read } -> (
      (* without ~read, a bit is read where the symbols first differ *)
      let r = match read with Some t -> minimum t | None -> first_difference zero one in
      match symbol_length zero, symbol_length one, r with
      | Some a, Some b, Some r -> Some (if ours then min a b - r else min a b)
      | _ -> None)

(* Reads are in pin time (Lines: pin time). Where this side's own edge
   times a read ([timed]), the engine sees it [round_trip] cycles after it
   issued the edge, so the work after a bit this side reads ([read]) starts
   that much later; a next bit due at its read is seen as late, but one due
   at its change ([ours]) or at our clock's edge is due as the engine
   issues it. *)
let round_trip = latency_out + latency_in

let times_reads ~send (l : line) =
  match l.timing with
  | Clocked { clock; sample; _ } -> not (clock.kind = Open_drain && sample = Rise) (* a high phase starts when seen *)
  | Clocked_by _ -> false
  | Period _ | Pulses _ -> send

let room_after ~timed ~read ~ours l =
  let issued = ours || match l.timing with Clocked _ -> true | _ -> false in
  Option.map (fun s -> if timed && read && issued then s - round_trip else s) (room ~ours l)

(* Whether this side reads the last bit of [n] ([prev] if it has none):
   [reads], the receiver's side; [back], the sender's in a [monitored] or
   [arbitration]. Where branches differ, it does. *)
let rec read_last ~reads ~back prev n =
  let all ~reads ~back l = List.fold_left (read_last ~reads ~back) prev l in
  match n with
  | Field { into = Some _; _ } -> true
  | Field _ | Expect _ | Reserved _ | Stream _ | Crc _ | Chars _ -> reads || back
  | Skip _ -> false (* nobody drives it *)
  | Stuffed { over; _ } -> reads || back || all ~reads ~back over
  | By_receiver l -> all ~reads:(not reads) ~back:false l
  | Monitored { over; _ } | Arbitration { over; _ } -> all ~reads ~back:(back || not reads) over
  | Branch (_, a, b) -> all ~reads ~back a || all ~reads ~back b
  | _ -> prev

(* Whether this side reads the last bit of transfer [x]; after losing an
   arbitration, a sender reads. *)
let reads_end x =
  let arbitrated f = List.exists (exists_item (function Arbitration _ -> true | _ -> false)) f in
  match x with
  | Send (_, f) -> arbitrated f || List.fold_left (read_last ~reads:false ~back:false) false f
  | Receive (_, _, f) -> List.fold_left (read_last ~reads:true ~back:false) true f
  | _ -> false

(* A bit's work, [cost] cycles, must end before the bit is due. *)
let in_time ?(before = "") what cost room =
  match room with
  | None when cost > 0 -> err "%s: costs %d cycles%s, but a length of the line has no ~min to check it against" what cost before
  | Some s when cost >= s -> err "%s: costs %d cycles%s; the bit is due in %d" what cost before s
  | _ -> ()

(* The ~else_ step lists in a frame. *)
let rec elses n =
  let here =
    match n with
    | Expect (_, e) | Monitored { else_ = e; _ } -> [ e ]
    | Stuffed { else_; _ } | Chars { else_; _ } | Stream { else_; _ } -> Option.to_list else_
    | _ -> []
  in
  here @ List.concat_map elses (sub_items n)

let same_line (a : line) (b : line) =
  let wires = Option.map members in
  wires a.tx = wires b.tx && wires a.rx = wires b.rx && a.timing = b.timing
  && a.idle = b.idle && a.bit_order = b.bit_order && a.coding = b.coding

(* A run [cost] cycles long (its drives [drove]) from transfer [x] to the
   timed step [next]: where [next] continues [x]'s grid, a build error if
   it drives the line, or if its work is not done before its first bit is
   due. *)
let grid x cost drove next =
  match (x, next) with
  | (Send (a, _) | Receive (a, _, _)), Some ((Send (b, f) | Receive (b, _, f)) as n) when same_line a b -> (
      let sending = match n with Send _ -> true | _ -> false in
      let what = if sending then "a send" else "a receive" in
      if List.exists (fun p -> List.mem p (line_pins a)) drove then
        err "%s continues a bit grid, but a drive comes before it, while the line is busy" what;
      let timed = times_reads ~send:(match x with Send _ -> true | _ -> false) a in
      match first_ours ~sending f with
      | Some ours ->
          in_time (what ^ " continues a bit grid; the steps before it and its first bit's work") cost
            (room_after ~timed ~read:(reads_end x) ~ours a)
      | None -> ())
  | _ -> ()

(* The longest run of steps between two timed steps, and the costliest
   step; a build error where a transfer continuing a grid would start
   late. *)
let longest body =
  let open Stdlib in
  let run = ref 0 and step = ref 0 in
  let count ((r, s), _, _) = run := max !run r; step := max !step s in
  let from ?(start = 0) ?(fb = []) ctx x l =
    List.iter
      (fun (((r, _), drove, next) as path) ->
        count path;
        grid x r drove next)
      (runs ~fb ctx (start, start) [] l)
  in
  (* a frame's trailing work delays the run after it (a sender that may
     lose arbitration ends as a receiver) *)
  let ends f ~sending =
    let lost = sending && List.exists (exists_item (function Arbitration _ -> true | _ -> false)) f in
    max (trailing ~sending f) (if lost then trailing ~sending:false f else 0)
  in
  (* a push at the transfer's last bit: the cycle before the run after *)
  let pushed f ~sending = List.fold_left (fun fb ch -> fb_push fb ch (-1)) [] (last_pushes ~sending f) in
  (* a run after an event or a cut: any of the FIFOs may have been taken from in the cycle before *)
  let taken chans = List.fold_left (fun fb ch -> fb_take fb ch (-1)) [] (List.sort_uniq compare chans) in
  let rec visit ((states, outer) as ctx) k = function
    | [] -> ()
    | x :: rest ->
        let k' = rest @ k in
        (* after a transfer: the steps that follow, or an item's ~else_ *)
        let transfer f =
          let sending = match x with Send _ -> true | _ -> false in
          from ~start:(ends f ~sending) ~fb:(pushed f ~sending) ctx x k';
          let start = if sending then underrun_starts f else fun _ -> 0 in
          let fb = taken (List.concat_map node_chans f) in
          List.iter (fun e -> from ~start:(start e) ~fb ctx x e; visit ctx k' e) (List.concat_map elses f) in
        (match x with
        | Send (_, f) | Receive (_, None, f) -> transfer f
        | Receive (_, Some { else_ = e; _ }, f) -> transfer f; from ctx x (e @ k'); visit ctx k' e
        | Hold _ -> from ctx x k'
        | Wait (_, _, _, e) -> from ctx x k'; from ctx x (e @ k'); visit ctx k' e
        | Branch (_, a, b) -> visit ctx k' a; visit ctx k' b
        | Machine { states = inner; on; _ } ->
            let ctx' = (inner, (states, k', []) :: outer) in
            List.iter (fun (_, b) -> visit ctx' [] b) inner;
            (* a state an ~on goes to starts a run too (it cuts off any transfer,
               or a run whose last word may access a FIFO) *)
            let cut = taken (List.concat_map (fun (_, b) -> List.concat_map node_chans b) inner) in
            List.iter (fun (_, s) -> List.iter count (runs ~seen:[ s ] ~fb:cut ctx' (0, 0) [] (List.assoc s inner))) on
        | _ -> ());
        visit ctx k rest
  in
  List.iter count (runs ([], []) (0, 0) [] body);
  visit ([], []) [] body;
  (!run, !step)

(* ---------------- Checking a process ---------------- *)

type process = Ir.process
type transaction = Ir.transaction

module Errors = Set.Make (Int)

(* Everything a process touches. *)
type uses = {
  mutable pins : Ir.pin list;
  mutable reads : Ir.pin list; (* the pins it reads *)
  mutable regs : (reg * string * int * int) list; (* kind, name, id, width *)
  mutable chans : Ir.channel list;
  mutable errors : int; (* distinct errors that can reach the host *)
  mutable fails : Errors.t; (* those of the transaction being checked *)
  mutable timers : Ir.expr list; (* distinct stable conditions *)
  mutable steps : time list; (* hold and wait ~timeout lengths: the step timer's *)
  mutable elapsed : int; (* the widest wait ~elapsed *)
  mutable slots : Ir.expr list; (* distinct watched conditions that combine inputs *)
  mutable ons : Ir.node list; (* distinct machines with an ~on *)
  mutable lines : line list;
  mutable crcs : (int * int * int * int) list; (* CRC configurations wider than 1 bit *)
  mutable thresholds : (Ir.channel * Ir.expr) list; (* has_data / has_room ~words other than 1 *)
  mutable lengths : Ir.expr list; (* distinct run-time line lengths: the bit unit's copies *)
  mutable own : Ir.expr list; (* run-time lengths and ~within that take their own register words *)
  mutable contexts : (line * Ir.node list * Ir.expr option option * Ir.node option) list; (* distinct item contexts *)
  mutable scope : Ir.node option; (* the machine around the node being checked *)
}

let add_wire u (p : Ir.pin) = if not (List.exists (fun (q : Ir.pin) -> q.pin_id = p.pin_id) u.pins) then u.pins <- p :: u.pins
let add_pin u p = List.iter (add_wire u) (members p)
let add_read u p =
  add_pin u p;
  List.iter (fun (q : Ir.pin) -> if not (List.memq q u.reads) then u.reads <- q :: u.reads) (members p)
let add_chan u (c : Ir.channel) = if not (List.exists (fun (d : Ir.channel) -> d.chan_id = c.chan_id) u.chans) then u.chans <- c :: u.chans
let add_new l x = if List.mem x l then l else x :: l

(* A watched condition takes a slot of the condition unit unless it is one
   input (or its [~:]). *)
let add_condition u c =
  match (uninverted c).e with
  | Op (("&:" | "|:" | "^:"), _) -> u.slots <- add_new u.slots c
  | _ -> ()

(* isa.ml: ops read registers, so a value an op works out for another op
   waits in a temp (Chip.temps words, Chip.flag_temps flags) until it is
   read. [scratch x]: the most temps (words, flags) in use at once while x
   is worked out into its destination. A computed operand is worked out a
   word at a time with its user, holding 1 word (2 for a concatenation,
   select or log_shift, which take a word from two), but all its words if
   it is an add or subtract of more than 16 bits (one carry, CY) or a mux
   on a selector that is not a 1-bit var (one PR); a 1-bit one holds a
   flag; a mux's selector goes into PR. Selects and concatenations of
   registers inside a concatenation or select are its FSH pieces (no
   temp); its 1-bit parts are BSET into it one at a time, after its other
   parts. The operands are worked out in turn, the costliest first; a
   result may take an operand's temp, and a destination [x] does not read
   ([host] words) holds the first operand. *)
let rec moves x =
  ops x = 0 || match (uninverted x).e with Concat l -> List.for_all moves l | Select (a, _, _) -> moves a | _ -> false

let whole x =
  x.width > Chip.word_bits
  && match (uninverted x).e with Op (("+:" | "-:"), _) -> true | Mux (s, _) -> not (is_flag s) | _ -> false

let rec scratch ?(host = 0) x =
  let x = uninverted x in
  let window = match x.e with Concat _ | Select _ | Shift _ -> 2 | _ -> 1 in
  let held ~sel c =
    if ops c = 0 || (window = 2 && (match x.e with Shift _ -> false | _ -> true) && moves c) then (0, 0)
    else if c.width = 1 then (0, 1)
    else if sel then (0, 0)
    else if whole c then (chunks c.width, 0)
    else (min window (chunks c.width), 0)
  in
  let operands =
    match x.e with
    | Op (_, l) | Concat l -> List.map (fun c -> (c, false)) l
    | Mux (s, l) -> (s, true) :: List.map (fun c -> (c, false)) l
    | Shift (by, l) -> [ (by, false); (List.hd l (* shifted by 0: the operand *), false) ]
    | Select (a, _, _) -> [ (a, false) ]
    | _ -> []
  in
  let computed = List.filter (fun (c, _) -> ops c > 0) operands in
  let bset, held_parts =
    match x.e with Concat _ -> List.partition (fun (c, _) -> c.width = 1) computed | _ -> ([], computed)
  in
  let costs = List.map (fun (c, sel) -> (scratch c, held ~sel c)) held_parts in
  let costs = List.sort (fun ((a, b), (c, d)) ((e, f), (g, h)) -> compare (max e g + max f h) (max a c + max b d)) costs in
  let costs = match costs with (s, (cw, cf)) :: rest -> (s, (cw - min host cw, cf)) :: rest | [] -> [] in
  let step ((pw, pf), (hw, hf)) ((sw, sf), (cw, cf)) = ((max pw (hw + max sw cw), max pf (hf + max sf cf)), (hw + cw, hf + cf)) in
  let w, f = fst (List.fold_left step ((0, 0), (0, 0)) costs) in
  List.fold_left (fun (w, f) (c, _) -> let sw, sf = scratch c in (max w sw, max f (max sf 1))) (w, f) bset

(* Temps to work out [x] and hold its result ([words], [flag]) for the
   serializer or a push. *)
let check_temps ?host what x (rw, rf) (dw, df) =
  let sw, sf = scratch ?host x in
  let w = max sw rw + dw and f = max sf rf + df in
  if w > Chip.temps || f > Chip.flag_temps then
    err "%s: works out %d register words and %d flags at once; the engine keeps %d and %d temps (split it into steps)" what w f
      Chip.temps Chip.flag_temps

(* A run-time length, stable length or threshold: the engine works from a
   copy of its register (isa.ml CP), an expression's own register words. *)
let copied u x =
  u.lengths <- add_new u.lengths x;
  match x.e with Reg _ -> () | _ -> u.own <- add_new u.own x

(* A value worked out into a register the bit unit or a timer reads. *)
let temps_of what x = if ops x > 0 then check_temps (what ^ " " ^ show x) x (chunks x.width, 0) (0, 0)

let rec expr u x =
  match x.e with
  | Reg (k, n, i) -> if not (List.exists (fun (_, _, j, _) -> j = i) u.regs) then u.regs <- (k, n, i, x.width) :: u.regs
  | Is (p, _) | Rises p | Falls p -> add_read u p
  | Has_data (c, w) | Has_room (c, w) ->
      add_chan u c;
      if const_value w <> Some 1 then u.thresholds <- add_new u.thresholds (c, w);
      if not (is_const w) then copied u w;
      expr u w
  | Stable (c, t) ->
      u.timers <- add_new u.timers x;
      add_condition u c;
      expr u c;
      ignore (ops x) (* its run-time length: no multiply *);
      List.iter (fun y -> copied u y; temps_of "stable ~for_" y) (time_exprs t);
      List.iter (expr u) (time_exprs t)
  | Op (_, l) | Concat l -> List.iter (expr u) l
  | Mux (s, l) | Shift (s, l) -> List.iter (expr u) (s :: l)
  | Select (a, _, _) -> expr u a
  | Const _ -> ()

(* A run-time length is computed as in a step (so no multiply). *)
let time u t = List.iter (fun x -> temps_of "a run-time length" x; expr u x) (time_exprs t)

let timing u t =
  (match t with
  | Clocked_by { clock; _ } -> add_read u clock
  | Clocked { clock; _ } -> if clock.kind = Open_drain then add_read u clock else add_pin u clock (* stretching *)
  | _ -> ());
  List.iter (time u) (timing_times t)

let write u what x = destinations what x; expr u x

let rec jumps l = match List.rev l with (Fail _ | Goto _) :: _ -> true | Branch (_, a, b) :: _ -> jumps a && jumps b | _ -> false

(* The leaves of an expression: registers, pins, constants, [stable] ... *)
let rec leaves x =
  match x.e with
  | Op (_, l) | Concat l -> List.concat_map leaves l
  | Mux (s, l) | Shift (s, l) -> List.concat_map leaves (s :: l)
  | Select (a, _, _) -> leaves a
  | _ -> [ x ]

let rec reg_ids x =
  List.concat_map
    (fun y ->
      match y.e with
      | Reg (_, _, id) -> [ id ]
      | Stable (a, t) -> reg_ids a @ List.concat_map reg_ids (time_exprs t)
      | Has_data (_, w) | Has_room (_, w) -> reg_ids w
      | _ -> [])
    (leaves x)

let opt_ids = Option.fold ~none:[] ~some:reg_ids

(* The registers that this side ([reads]: the receiver's side) stores into
   in a frame. *)
let rec stored ~reads = function
  | Field { x; into; _ } -> if reads then reg_ids x else List.concat_map reg_ids (Option.to_list into)
  | Crc { ok; over; _ } -> (if reads then opt_ids ok else []) @ List.concat_map (stored ~reads) over
  | Chars { ok; over; _ } -> (if reads then opt_ids ok else []) @ List.concat_map (stored ~reads) over
  | Stream { count; _ } -> if reads then opt_ids count else []
  | By_receiver l -> List.concat_map (stored ~reads:(not reads)) l
  | n -> List.concat_map (stored ~reads) (sub_items n)

let is_bare x = match x.e with Reg _ -> true | _ -> false

(* The run-time stable lengths and thresholds a watched condition reads. *)
let rec watched_lengths x =
  match x.e with
  | Stable (c, t) -> time_exprs t @ watched_lengths c
  | Has_data (_, w) | Has_room (_, w) -> if is_const w then [] else [ w ]
  | Op (_, l) -> List.concat_map watched_lengths l
  | _ -> []

(* The registers [n] or a node inside it may store into, either side. *)
let rec node_writes n =
  (match n with
  | Assign (d, _) | Pop (_, d) | Wait (_, _, Some d, _) -> reg_ids d
  | Field { x; into; _ } -> reg_ids x @ opt_ids into
  | Crc { ok; _ } | Chars { ok; _ } -> opt_ids ok
  | Stream { count; _ } -> opt_ids count
  | Arbitration { won; _ } -> reg_ids won
  | _ -> [])
  @ List.concat_map node_writes (inside n)

(* Items that make the other side drive, or us read back. *)
let other_way ~sending =
  exists_item (function By_receiver _ -> true | Field { into = Some _; _ } | Monitored _ | Arbitration _ -> sending | _ -> false)

let arbitrates = exists_item (function Arbitration _ -> true | _ -> false)

(* Only CRC and stuffing may wrap a counted stream, the last item. *)
let rec until_last = function
  | [] | [ Stream { count = Some _; _ } ] -> ()
  | [ Crc { over; _ } ] | [ Stuffed { over; _ } ] -> until_last over
  | n :: rest ->
      if exists_item (function Stream { count = Some _; _ } -> true | _ -> false) n then
        err "stream ~count: must end the frame, inside only crc or stuffed";
      until_last rest

type ctx = {
  reads : bool; (* in a frame: this side reads the current item *)
  later : int list; (* in a frame: registers this side stores into later *)
  line : line option; (* in a frame: its line, whose room its work must fit *)
  at : int list option; (* in a chars: where the item starts in its character (mod 8) *)
  back : bool; (* in a frame: the sender reads back the current item *)
  timed : bool; (* in a frame: this side's own edges time its reads (Lines: pin time) *)
  read : bool; (* in a frame: this side reads the bit before the current item *)
  gap : gap ref; (* in a frame: the gap before the next bit (Lines: due) *)
}

let outside = { reads = false; later = []; line = None; at = None; back = false; timed = false; read = false; gap = ref frame_start }

(* Each item sees what the rest of the list stores later, where it starts
   in a character, and whether this side reads the bit before it. *)
let rec items check u c = function
  | [] -> ()
  | x :: rest ->
      check u { c with later = List.concat_map (stored ~reads:c.reads) rest @ c.later } x;
      let at = Option.bind c.at (fun from -> lengths ~from [ x ]) in
      items check u { c with at; read = read_last ~reads:c.reads ~back:c.back c.read x } rest

(* Lines: pin time. A bit this side reads back on its own timing must be
   seen before the next bit's change is issued. A [by_receiver] answer
   starts when its sender sees the other side's change, and reaches the
   pin [round_trip] cycles after it: it must be steady by the read. *)
let read_back what (l : line) f ~sending ~timed =
  let has p = List.exists (exists_item p) f in
  let own = sending && has (function Monitored _ | Arbitration _ -> true | _ -> false) in
  let answer = has (function By_receiver _ -> true | _ -> false) in
  let hold = match l.timing with Clocked { t_hold; _ } -> Option.value (minimum t_hold) ~default:0 | _ -> 0 in
  (match Option.map (( + ) hold) (room_after ~timed ~read:true ~ours:true l) with
  | Some s when own && timed && s < 1 ->
      err "%s: a bit read back is seen %d cycles after the edge that times it (%d out, %d in): not before the next bit's change (%d short)"
        what round_trip latency_out latency_in (1 - s)
  | _ -> ());
  match l.timing with
  | Period { bit; sample; _ } when answer -> (
      let read p = match sample with Some s -> constant "~sample" s | None -> if l.coding = Manchester then p * 3 / 4 else p / 2 in
      match shortest 4 bit with
      | Some p when read p < round_trip ->
          err "%s: a by_receiver bit is read %d cycles after its change; the answer reaches the pin %d cycles after it" what (read p)
            round_trip
      | _ -> ())
  | Pulses { zero; one; read = Some r } when answer ->
      let r = constant "~read" r in
      let steady symbol = r >= round_trip && List.for_all (fun d -> level_at symbol (r - d) = level_at symbol r) (List.init round_trip succ) in
      if not (steady zero && steady one) then
        err "%s: a symbol changes level in the %d cycles before ~read, where a by_receiver answer lands (%d to see the start, %d to drive it)"
          what round_trip latency_in latency_out
  | _ -> ()

(* The fewest cycles a bit of [l] takes, and its wires. *)
let bit_floor (l : line) =
  let at_least n t = Option.value (shortest n t) ~default:n in
  match l.timing with
  | Period { bit; _ } -> at_least 4 bit
  | Clocked { t_low; t_high; _ } -> at_least 2 t_low + at_least 2 t_high
  | Clocked_by { min_period; _ } -> 2 * ((constant "Timing.clocked_by ~min_period:" min_period / 2) - 1)
  | Pulses { zero; one; _ } ->
      let symbol l = List.fold_left (fun k (_, t) -> k + at_least 1 t) 0 l in
      min (symbol zero) (symbol one)

let lanes_of (l : line) =
  List.fold_left (fun m p -> max m (List.length (members p))) 1 (List.filter_map Fun.id [ l.tx; l.rx ])

(* The contexts (isa.ml section 6) a frame's items take: its line, the
   regions around each item (their parameters and handlers), for a START
   (an item that may be first, on any path) its won flag (Some None: none;
   None: not a START, so any), and the machine its handlers' gotos go to
   ([scope], if any has one). *)
let contexts ?scope (l : line) ~hunt f =
  let rec won_of = function Arbitration { won; _ } -> Some won | n -> List.find_map won_of (sub_items n) in
  let won = List.find_map won_of f in
  let keys = ref [] in
  let handlers = function
    | Stuffed { else_; _ } | Chars { else_; _ } -> Option.value else_ ~default:[]
    | Monitored { else_; _ } -> else_
    | _ -> []
  in
  let add ~first regions =
    let scope = if List.exists (fun r -> List.concat_map gotos (handlers r) <> []) regions then scope else None in
    let k = (l, regions, (if first then Some won else None), scope) in
    if not (List.mem k !keys) then keys.contents <- k :: !keys
  in
  let kind = function
    | Crc { width; _ } -> Some (if width > 1 then 0 else 1)
    | Stuffed _ -> Some 2
    | Chars _ -> Some 3
    | Monitored _ -> Some 4
    | Arbitration _ -> Some 5
    | _ -> None
  in
  let region = function
    | Crc r -> Crc { r with ok = None; over = [] }
    | Stuffed r -> Stuffed { r with over = [] }
    | Chars r -> Chars { r with over = [] }
    | Monitored r -> Monitored { r with over = [] }
    | Arbitration r -> Arbitration { r with over = [] }
    | n -> n
  in
  (* [first]: no item word before on some path; gives it after [items] *)
  let rec go regions first items =
    List.fold_left
      (fun first n ->
        let inner = region n :: regions in
        match n with
        | Crc { over; _ } -> ignore (go inner first over); add ~first:false inner (* its CRC bits *); false
        | Stuffed { over; _ } | Chars { over; _ } | Monitored { over; _ } | Arbitration { over; _ } -> go inner first over
        | By_receiver l -> go regions first l
        | Branch (_, a, b) -> let fa = go regions first a in let fb = go regions first b in fa || fb
        | Field _ | Expect _ | Reserved _ | Skip _ | Stream _ -> add ~first regions; false
        | _ -> first)
      first items
  in
  ignore kind;
  if hunt then add ~first:true [];
  ignore (go [] (not hunt) f);
  !keys

(* Contexts alike but for a handler, ~ok or won flag one of them leaves
   unused (the side that does not read the region's bits; an item not a
   START) are one. *)
let add_context l ((line, regions, won, scope) as k) =
  let either a b = if a = b || a = None || b = None then Some (if a = None then b else a) else None in
  let region a b =
    match a, b with
    | Monitored x, Monitored y ->
        if x.else_ = y.else_ || x.else_ = [] || y.else_ = [] then
          Some (Monitored { x with else_ = (if x.else_ = [] then y.else_ else x.else_) })
        else None
    | Stuffed x, Stuffed y when x.after = y.after && x.value = y.value ->
        Option.map (fun e -> Stuffed { x with else_ = e }) (either x.else_ y.else_)
    | Chars x, Chars y when x.parity = y.parity && x.stop = y.stop -> (
        match either x.else_ y.else_, either x.ok y.ok with
        | Some e, Some ok -> Some (Chars { x with else_ = e; ok })
        | _ -> None)
    | a, b -> if a = b then Some a else None
  in
  let merge (line', regions', won', scope') =
    if line' <> line || List.length regions' <> List.length regions then None
    else
      let m = List.map2 region regions regions' in
      match either won won', either scope scope' with
      | Some w, Some sc when List.for_all Option.is_some m -> Some (line, List.map Option.get m, w, sc)
      | _ -> None
  in
  let rec go = function
    | [] -> [ k ]
    | x :: rest -> ( match merge x with Some y -> y :: rest | None -> x :: go rest)
  in
  go l

let transfer check u (l : line) f ~sending ~timed =
  let what = if sending then "send" else "receive" in
  u.lines <- add_new u.lines l;
  (* run-time lengths come from copies of registers (isa.ml CP), an
     expression's from its own *)
  List.iter (copied u) (line_lengths l.timing);
  let written = List.concat_map (stored ~reads:(not sending)) f in
  List.iter
    (fun x ->
      if List.exists (fun i -> List.mem i written) (reg_ids x) then
        err "%s: the line's length %s is read in its own frame (the bit unit times the line from a copy of it); read into another var" what (show x))
    (line_lengths l.timing);
  (* a stream ~until's stable length that is an expression is worked out as the receive starts *)
  List.iter
    (fun x ->
      if (not (is_bare x)) && List.exists (fun i -> List.mem i written) (reg_ids x) then
        err "%s: the stable length %s is worked out as the receive starts, and its frame reads into it; watch a var" what (show x))
    (List.concat_map watched_lengths (List.concat_map untils f));
  (* a bit time carries a bit of each lane, all of one item (isa.ml LN) *)
  let ln = lanes_of l in
  (* and each var word's last bit ends a bit time: one write a bit time *)
  let aligned w = w mod ln = 0 && (w <= Chip.word_bits || Chip.word_bits mod ln = 0) in
  let rec whole = function
    | Crc { width; over; _ } ->
        if width = 1 then err "%s: a parity on a line of %d lanes (a bit time has %d bits)" what ln ln;
        if width mod ln <> 0 then err "%s: a crc of %d bits on a line of %d lanes; each item is a whole number of bit times" what width ln;
        List.iter whole over
    | Stuffed _ | Chars _ -> err "%s: stuffed or chars on a line of %d lanes (they add single bits)" what ln
    | (Field _ | Expect _ | Reserved _ | Stream _ | Skip _) as i -> (
        (match i with
        | Field { x; _ } ->
            if not (List.for_all (fun p -> aligned (width p)) (parts x)) then
              err "%s: field %s on a line of %d lanes: each part a multiple of %d bits (and of 16 over 16 bits): a bit time writes one var word" what
                (show x) ln ln
        | Stream { ch; _ } ->
            if not (aligned ch.chan_width) then
              err "%s: stream %s of %d-bit words on a line of %d lanes: words a multiple of %d bits" what ch.chan_name ch.chan_width ln ln
        | _ -> ());
        match lengths ~m:ln [ i ] with
        | Some ls when List.for_all (( = ) 0) ls -> ()
        | _ -> err "%s: an item on a line of %d lanes is not a multiple of %d bits (each item is a whole number of bit times)" what ln ln)
    | i -> List.iter whole (sub_items i)
  in
  if ln > 1 then List.iter whole f;
  (* a CRC unit steps once in Chip.crc_cycles *)
  if List.exists (exists_item (function Crc _ -> true | _ -> false)) f && bit_floor l < Chip.crc_cycles * lanes_of l then
    err "%s: a crc on a line of %d cycles a bit (%d lanes); a crc needs %d a bit per lane" what (bit_floor l) (lanes_of l) Chip.crc_cycles;
  read_back what l f ~sending ~timed;
  let own, other = if sending then (l.tx, l.rx) else (l.rx, l.tx) in
  (match own with
  | Some p -> if sending then add_pin u p else add_read u p
  | None -> err "%s on a line without ~%s" what (if sending then "tx" else "rx"));
  (* a ~resync transfer resyncs on rx *)
  if (match l.timing with Period { resync = Some _; _ } -> true | _ -> false) || List.exists (other_way ~sending) f then (
    match other with
    | Some p -> if sending then add_read u p else add_pin u p
    | None -> err "%s: field ~into, by_receiver, monitored and ~resync need a line with both ~tx and ~rx" what);
  (match l.timing with
  | Pulses { read = None; _ } when (not sending) || List.exists (other_way ~sending) f ->
      err "%s: this side reads the line (a receive, by_receiver, field ~into or monitored), so its Timing.pulses needs ~read" what
  | _ -> ());
  timing u l.timing;
  until_last f;
  items check u { outside with reads = not sending; line = Some l; timed; gap = ref frame_start } f

(* isa.ml section 9: [x := e] computes e's 16-bit words one after another,
   the last op of each writing x's words there; a word of x that an op for
   a later word still reads goes into a temp first. The register words and
   the flags of [d] that do, in the better order: low word first, or (with
   no carry or compare across words) high word first. *)
let temps_needed d x =
  let top = (x.width - 1) / 16 in
  let word lo w k = ((lo + (16 * k)) / 16, (lo + min w (16 * (k + 1)) - 1) / 16) in
  let parts lo l f = fst (List.fold_left (fun (acc, lo) p -> (acc @ f lo p, lo + p.width)) ([], lo) (List.rev l)) in
  (* each word of [d] ((id, k), flag), with the word of e that writes it *)
  let rec dest lo y =
    match y.e with
    | Concat l -> parts lo l dest
    | Reg (_, _, id) -> List.init (chunks y.width) (fun k -> (((id, k), y.width = 1), word lo y.width k))
    | _ -> []
  in
  let all y = List.concat_map (fun r -> match r.e with Reg (_, _, id) -> List.init (chunks r.width) (fun k -> (id, k)) | _ -> []) (leaves y) in
  (* each register word e reads, with the bits of e it is read for (None: any) *)
  let rec reads off y =
    match y.e with
    | Reg (_, _, id) -> List.init (chunks y.width) (fun k -> ((id, k), Some (off + (16 * k), off + min y.width (16 * (k + 1)) - 1)))
    | Select (a, hi, lo) ->
        List.filter_map
          (function
            | r, Some (i, j) -> if max i off > min j (off + hi - lo) then None else Some (r, Some (max i off, min j (off + hi - lo)))
            | r, None -> Some (r, None))
          (reads (off - lo) a)
    | Op (("&:" | "|:" | "^:" | "~:" | "+:" | "-:"), l) when y.width > 1 -> List.concat_map (reads off) l
    | Op (_, l) when y.width = 1 -> List.map (fun r -> (r, Some (off, off))) (List.concat_map all l)
    | Concat l -> parts off l reads
    | Mux (s, l) -> (if is_flag s then List.map (fun r -> (r, None)) (all s) else []) @ List.concat_map (reads off) l
    | Const _ -> []
    | _ -> List.map (fun r -> (r, None)) (all y)
  in
  let r =
    List.concat_map
      (function r, Some (i, j) -> List.init ((j / 16) - (i / 16) + 1) (fun k -> (r, Some ((i / 16) + k))) | r, None -> [ (r, None) ])
      (reads 0 x)
  in
  let count ~up =
    (* a word of d is written with the last of e's words it takes bits from *)
    let later ((key, _), (lo, hi)) =
      List.exists (fun (k', q) -> k' = key && match q with Some q -> if up then q > hi else q < lo | None -> if up then hi < top else lo > 0) r
    in
    let flags, words = List.partition (fun ((_, flag), _) -> flag) (List.filter later (dest 0 d)) in
    (List.length words, List.length flags)
  in
  let rec chained y =
    match y.e with
    | Op (("+:" | "-:" | "==:" | "<:"), l) when widest l > Chip.word_bits -> true
    | Op (_, l) | Concat l -> List.exists chained l
    | Mux (s, l) | Shift (s, l) -> List.exists chained (s :: l)
    | Select (a, _, _) -> chained a
    | _ -> false
  in
  let a = count ~up:true in
  if chained x then a else min a (count ~up:false)

let rec check u c n =
  let transfer = transfer check u in
  let steps l = List.iter (check u outside) l in
  let items = items check u in
  (* an item's ~else_ runs, and is checked, only on the side that reads it *)
  let between ~runs what l =
    if runs then (
      if not (jumps l) then err "%s ~else_ ends the transfer: end it with fail or goto" what;
      steps l)
  in
  (* Worked out in a frame, inside the bit before, as in a step: done
     before the bit is due (Lines: due). An item's first bit: the work in
     the gap before it ([c.gap]: the tests and items with no bits since
     the bit before) and its own, [own]. After it the gap starts again; an
     item that may have no bits leaves its work and its word in the gap.
     The bit is ours if we do not read it (nobody drives a skip). An item
     that starts a character is worked out before its start bit: never
     due for its sender, due at its fall for its reader. *)
  let due ?(c = c) ?(ours = not c.reads) ?(own = 0) what n =
    let g = !(c.gap) in
    let k = gap_cost g own in
    let in_time l ~ours =
      let room = room_after ~timed:c.timed ~read:c.read ~ours l in
      if k > 0 then
        let before =
          if k > own then Printf.sprintf " (%d of them for the tests and item words before it there)" (k - own) else ""
        in
        in_time (Printf.sprintf "%s, worked out inside the bit before" what) ~before k room
      else
        (* with no work the item is current as the bit before is read
           (isa.ml section 9: r <= D) *)
        match room with
        | Some s when s < 0 ->
            err "%s: due %d cycles before the engine sees the bit before read (Lines: pin time); lengthen the phase after the read"
              what (-s)
        | _ -> ()
    in
    (match c.line with
    | Some l when c.at <> Some [ 0 ] -> in_time l ~ours
    | Some l when c.reads -> in_time l ~ours:true
    | _ -> ());
    c.gap.contents <- after_item g n own
  in
  let uses what ~later x =
    expr u x;
    if List.exists (fun i -> List.mem i later) (reg_ids x) then
      err "%s %s: tests a var this side reads later in the frame" what (show x)
  in
  match n with
  | Field { x; bits; into } ->
      Option.iter (uses "field ~bits" ~later:(stored ~reads:c.reads n @ c.later)) bits;
      due ~own:(own_work ~sending:(not c.reads) n) ("field " ^ show x ^ Option.fold ~none:"" ~some:(fun b -> " ~bits:" ^ show b) bits) n;
      let rec storable x = match x.e with Reg ((Var | Result), _, _) -> true | Concat l -> List.for_all storable l | _ -> false in
      if c.reads && not (storable x) then
        err "field %s is read here, but it is a param or an expression; receive into a var, then compare with branch"
          (show x);
      (* a computed count waits in a temp for the item (isa.ml X) *)
      let count = match bits with Some b when ops b > 0 -> temps_of "field ~bits" b; 1 | _ -> 0 in
      if c.reads then write u "field" x
      else (
        expr u x;
        if ops x > 0 then
          check_temps ("field " ^ show x) x (if x.width = 1 then (0, 1) else (chunks x.width, 0)) (count, 0);
        Option.iter (write u "field ~into") into)
  | Expect (x, e) -> due ("expect " ^ show x) n; between ~runs:c.reads "expect" e
  | Reserved x -> due ("reserved " ^ show x) n
  | Skip k ->
      due ~ours:false ~own:(own_work ~sending:(not c.reads) n) ("skip " ^ show k) n;
      uses "skip" ~later:c.later k;
      temps_of "skip" k
  | Stream { ch; words; until; count; into; else_ } ->
      (* a sender that has lost arbitration reads, into [into] *)
      let ch = match into with Some d when c.reads -> d | _ -> ch in
      add_chan u ch;
      if ch.to_host <> c.reads then err "stream %s: the reader pushes a to_host FIFO, the sender pops a from_host one" ch.chan_name;
      Option.iter (uses "stream ~words" ~later:c.later) words;
      Option.iter (temps_of "stream ~words") words;
      due ~own:(own_work ~sending:(not c.reads) n)
        ("stream " ^ ch.chan_name ^ Option.fold ~none:"" ~some:(fun w -> " ~words:" ^ show w) words) n;
      Option.iter
        (fun count ->
          if not c.reads then err "stream %s ~count: only a reader counts words" ch.chan_name;
          (* watched, not computed: its stable lengths cost as the receive starts *)
          Option.iter (uses "stream ~until" ~later:(reg_ids count @ c.later)) until;
          Option.iter (add_condition u) until;
          write u "stream ~count" count)
        count;
      (* a frame buffer takes a word of k entries in k cycles, and must not stay busy (channel.ml) *)
      Option.iter
        (fun l ->
          let k = (ch.chan_width + lanes_of l - 1) / lanes_of l * bit_floor l in
          if frame_buffer ch && k < fb_entries ch + 1 then
            err "stream %s: a word of %d cycles; a frame-buffer FIFO's words of %d entries take at least %d" ch.chan_name k
              (fb_entries ch) (fb_entries ch + 1))
        c.line;
      Option.iter (between ~runs:true "stream") else_
  | Crc { width; poly; init; xor_out; ok; over } ->
      if width > 1 then u.crcs <- add_new u.crcs (width, poly, init, xor_out);
      if c.reads && ok = None then err "crc is read here: give ~ok to store whether it matched";
      let ok = if c.reads then ok else None in
      Option.iter (write u "crc ~ok") ok;
      items { c with later = opt_ids ok @ c.later } over;
      (* then the CRC's bits, after the items *)
      let at = Option.bind c.at (fun from -> lengths ~from over) in
      let read = List.fold_left (read_last ~reads:c.reads ~back:c.back) c.read over in
      due ~c:{ c with at; read } "the crc's bits" n
  | Stuffed { over; else_; value; _ } ->
      Option.iter (expr u) value;
      items c over;
      if c.reads && else_ = None then err "stuffed is read here: give ~else_";
      Option.iter (between ~runs:c.reads "stuffed") else_
  | Chars { over; ok; else_; _ } ->
      if c.reads && ok = None && else_ = None then err "chars is read here: give ~ok or ~else_";
      let ok = if c.reads then ok else None in
      Option.iter (write u "chars ~ok") ok;
      items { c with later = opt_ids ok @ c.later; at = Some [ 0 ] } over;
      Option.iter (between ~runs:c.reads "chars") else_
  | By_receiver l ->
      if List.exists (exists_item (function Monitored _ | Arbitration _ -> true | _ -> false)) l then
        err "by_receiver: monitored and arbitration are for the transmitter's bits";
      items { c with reads = not c.reads; back = false } l
  | Monitored { over; else_ } ->
      items { c with back = c.back || not c.reads } over;
      between ~runs:(not c.reads) "monitored" else_
  | Arbitration { won; over } -> write u "arbitration ~won" won; items { c with back = c.back || not c.reads } over
  | Branch (x, a, b) ->
      uses "branch" ~later:(stored ~reads:c.reads n @ c.later) x;
      if ops x > 0 then check_temps ("branch " ^ show x) x (0, 1) (0, 0);
      (* its test, then either arm's items: the gap goes on with the longer *)
      let before = after_test !(c.gap) x in
      c.gap.contents <- before;
      items c a;
      let a = !(c.gap) in
      c.gap.contents <- before;
      items c b;
      let b = !(c.gap) in
      c.gap.contents <- { work = max a.work b.work; words = max a.words b.words; queued = a.queued && b.queued }
  | Send (l, f) ->
      List.iter (fun k -> u.contexts <- add_context u.contexts k) (contexts ?scope:u.scope l ~hunt:false f);
      let timed = times_reads ~send:true l in
      transfer l f ~sending:true ~timed;
      (* after losing arbitration the sender reads the rest as a receiver *)
      if List.exists arbitrates f then transfer l f ~sending:false ~timed
  | Receive (l, h, f) ->
      if h <> None && lanes_of l > 1 then err "receive ~hunt on a line of %d lanes (a hunt reads single bits)" (lanes_of l);
      List.iter (fun k -> u.contexts <- add_context u.contexts k) (contexts ?scope:u.scope l ~hunt:(h <> None) f);
      Option.iter (fun h -> Option.iter (temps_of "receive ~within") h.within) h;
      Option.iter
        (fun n -> if (match const_value n with Some k -> k > Chip.within_constant | None -> not (is_bare n)) then u.own <- add_new u.own n)
        (Option.bind h (fun h -> h.within));
      transfer l f ~sending:false ~timed:(times_reads ~send:false l);
      Option.iter (fun h -> Option.iter (expr u) h.within; steps h.else_) h
  | Drive (p, _) -> add_pin u p
  | Assign (dst, x) ->
      write u ":=" dst;
      expr u x;
      let words, flags = temps_needed dst x in
      if words > Chip.temps || flags > Chip.flag_temps then
        err "%s := %s: %d register words and %d flags of it are read after they are written; the engine keeps %d and %d temps for them (split it)"
          (show dst) (show x) words flags Chip.temps Chip.flag_temps;
      let host = if List.exists (fun i -> List.mem i (reg_ids x)) (reg_ids dst) then 0 else chunks (width dst) in
      check_temps ~host (show dst ^ " := " ^ show x) x (0, 0) (words, flags)
  | Hold t -> u.steps <- t :: u.steps; time u t
  | Wait (x, t, elapsed, e) ->
      add_condition u x;
      expr u x;
      Option.iter (fun t -> u.steps <- t :: u.steps; time u t) t;
      Option.iter
        (fun d ->
          u.elapsed <- max u.elapsed (width d);
          write u "wait ~elapsed" d)
        elapsed;
      steps e
  | Fail e -> u.fails <- Errors.add e u.fails
  | Goto _ -> ()
  | Machine { states; on; _ } ->
      (* one machine built twice is one piece of shared code *)
      if on <> [] then u.ons <- add_new u.ons n;
      (* an ~on's stable length or threshold that is an expression is worked
         out into its own register as the machine starts (isa.ml section 9):
         a store into what it reads, inside, would not be seen *)
      let stored = List.concat_map (fun (_, b) -> List.concat_map node_writes b) states in
      List.iter
        (fun (x, _) ->
          List.iter
            (fun y ->
              if (not (is_bare y)) && List.exists (fun i -> List.mem i stored) (reg_ids y) then
                err "machine ~on: %s is worked out as the machine starts, and a step inside stores into it; watch a var (a var is followed)"
                  (show y))
            (watched_lengths x))
        on;
      List.iter (fun (x, _) -> add_condition u x; expr u x) on;
      let outer = u.scope in
      u.scope <- Some n;
      List.iter (fun (_, body) -> List.iter (check u c) body) states;
      u.scope <- outer
  | Pop (ch, into) -> add_chan u ch; write u "pop ~into" into
  | Push (ch, x) ->
      add_chan u ch;
      expr u x;
      if ops x > 0 then
        check_temps ("push " ^ show x) x (if x.width = 1 then (0, 1) else (1, 0)) (0, 0)

let uses_of (p : process) =
  let u = { pins = []; reads = []; regs = []; chans = []; errors = 0; fails = Errors.empty; timers = []; steps = []; elapsed = 0; slots = []; ons = []; lines = []; crcs = [];
            thresholds = []; lengths = []; own = []; contexts = []; scope = None } in
  List.iter
    (fun (t : transaction) ->
      u.fails <- Errors.empty;
      List.iter (check u outside) t.body;
      u.errors <- u.errors + Errors.cardinal u.fails)
    p.transactions;
  (* each lanes group is consecutive local pins in lane order (isa.ml LN) *)
  let groups =
    List.sort_uniq compare
      (List.concat_map
         (fun (l : line) ->
           List.filter_map
             (fun p -> match p with Some ({ kind = Lanes pins; _ } : Ir.pin) -> Some (List.map (fun (q : Ir.pin) -> q.pin_id) pins) | _ -> None)
             [ l.tx; l.rx ])
         u.lines)
  in
  (* groups may share pins if one order of local pins holds them all: each
     pin one successor and one predecessor at most, no cycle *)
  let edges = List.sort_uniq compare (List.concat_map (fun g -> List.combine (List.filteri (fun i _ -> i < List.length g - 1) g) (List.tl g)) groups) in
  let conflict =
    List.exists (fun (a, b) -> List.exists (fun (c, d) -> (a = c && b <> d) || (b = d && a <> c)) edges) edges
    ||
    let rec reaches seen a b = List.exists (fun (x, y) -> x = a && (y = b || ((not (List.mem y seen)) && reaches (y :: seen) y b))) edges in
    List.exists (fun (a, _) -> reaches [] a a) edges
  in
  if conflict then
    err "process %s: its lanes groups share pins in orders no one row of consecutive local pins gives (isa.ml LN)" p.p_name;
  (* a FIFO's one threshold (isa.ml channel THR0, or TR: a copy of a register) *)
  List.iter
    (fun ((ch : Ir.channel), _) ->
      let mine = List.sort_uniq compare (List.filter_map (fun ((d : Ir.channel), w) -> if d.chan_id = ch.chan_id then Some w else None) u.thresholds) in
      if List.length mine > Chip.thresholds then
        err "process %s: %s has ~words thresholds %s; a FIFO has %d (other than 1) in a process" p.p_name ch.chan_name
          (String.concat " and " (List.map show mine)) Chip.thresholds)
    u.thresholds;
  u

(* 16-bit register words (multi-bit params, results and vars, each whole
   words), and flags (1-bit ones: isa.ml's FL). *)
let registers u =
  let flags, words = List.partition (fun (_, _, _, w) -> w = 1) u.regs in
  (List.fold_left (fun s (_, _, _, w) -> s + chunks w) 0 words, List.length flags)

(* The distinct sets of armed ~on entries (isa.ml's set table): those of
   the machines with ~on around a step, the empty one included. *)
let armed_sets (p : process) =
  let sets = ref [ [] ] in
  let rec go chain n =
    match n with
    | Machine { on; states; _ } ->
        let chain = if on = [] then chain else List.sort_uniq compare (n :: chain) in
        if not (List.mem chain !sets) then sets.contents <- chain :: !sets;
        List.iter (fun (_, b) -> List.iter (go chain) b) states
    | n -> List.iter (go chain) (inside n)
  in
  List.iter (fun (t : transaction) -> List.iter (go []) t.body) p.transactions;
  List.length !sets

(* ---------------- Needs: what a process asks of an engine ---------------- *)

(* Bits to count to [k]. *)
let rec bits_for k = if k <= 0 then 0 else 1 + bits_for (k lsr 1)

(* Bits to count a length: a constant's, or a run-time one's width (or its ~min's). *)
let rec time_bits = function
  | Cycles k -> bits_for k
  | Cycles_of (x, bound) -> max (width x) (Option.fold ~none:0 ~some:time_bits bound)

let time_ops t = List.fold_left (fun k x -> k + ops x) 0 (time_exprs t)

(* A line slot's L0 and L1 (isa.ml section 10), timer_bits each. *)
let slot_times = function
  | Period { bit; sample; _ } -> bit :: Option.to_list sample
  | Clocked { t_low; t_high; _ } -> [ t_low; t_high ]
  | Clocked_by { min_period; _ } -> [ min_period ]
  | Pulses { read; _ } -> Option.to_list read

(* Program words for an expected or reserved constant (isa.ml CONST: a
   value of at most 16 bits, REPS times, at most 256): from the first bit,
   each word takes the most whole repeats of a pattern there. *)
let constant_words x =
  let words b =
    let n = String.length b in
    let rec go i =
      if i >= n then 0
      else
        let reps p =
          (* whole repeats of b[i, i + p) from i *)
          let rec k r = if r < 256 && i + ((r + 1) * p) <= n && String.sub b (i + (r * p)) p = String.sub b i p then k (r + 1) else r in
          k 1
        in
        let best = List.fold_left (fun m p -> if i + p <= n then max m (p * reps p) else m) 0 (List.init 16 succ) in
        1 + go (i + max 1 best)
    in
    go 0
  in
  match x.e with Const b -> words b | _ -> chunks (width x)

(* TIMED words for a step length: a constant longer than one TO chains
   words (isa.ml CONT), Chip.timed_bits each; a run-time one, 1. *)
let timed_words = function
  | Cycles k -> max 1 ((k + (1 lsl Chip.timed_bits) - 2) / ((1 lsl Chip.timed_bits) - 1))
  | Cycles_of _ -> 1

(* DATA items for a field (isa.ml section 9): per part (a computed value:
   one), pieces of at most 255 bits, 240 but the last. *)
let data_items x =
  let pieces w = if w <= 255 then 1 else 1 + ((w - 255 + 239) / 240) in
  if ops x > 0 then pieces x.width else List.fold_left (fun k p -> k + pieces p.width) 0 (parts x)

(* A branch's words (isa.ml section 9): its condition's ops, BR on the
   last (a compare's) unless that is a FOP or MUX, or there is none: then a
   NOP. *)
let branch_words c =
  let rec folds x = match x.e with Op ("~:", [ a ]) -> folds a | Op (("==:" | "<:"), _) -> true | _ -> false in
  if ops c > 0 && folds c then ops c else 1 + ops c

(* Whether a piece's first word can take a CALL in its NX (isa.ml section
   9: at a list's start, a copy of the called code's first word calls the
   rest): not a branch's, a goto's or a fail's. *)
let rec head_folds = function
  | (Branch _ | Goto _ | Fail _) :: _ | [] -> false
  | Machine { start; states; _ } :: _ -> head_folds (List.assoc start states)
  | (Send (_, f) | Receive (_, None, f)) :: _ -> head_folds f
  | _ :: _ -> true

(* Program words: an ESTIMATE from the IR (the sizing study's method, section
   1) until the microcode compiler exists, after isa.ml section 9's
   lowering: one word per cycle of ALU work (as the step costs count it;
   [x := e]: e's ops write x, a move per word without one; a branch's BR
   on its last op, a compare's), per DATA item, CONST word, other item
   (regions are contexts), timed step (a long constant one chains TIMED
   words), drive and goto; fails fold into the words beside them. A piece
   (steps or items one after another) of 4 or more words met more than
   once (a machine or helper built twice) is called code (isa.ml CALL, one
   level): its words once, and 1 word each other time (the word before,
   with the CALL in its NX; at a list's start, a copy of the piece's first
   word, if that can take it); called code has no CALL (the pieces inside
   it are its own words), and gotos and armed sets are absolute: a piece
   with a goto out of it is the same code only in the same machine, one
   with a machine with ~on in it only under the same machines with ~on. It
   runs high (the study found up to 2x hand counts). *)

let program_words (p : process) =
  let opt f = Option.fold ~none:0 ~some:f in
  let line_ops (l : line) = List.fold_left (fun k t -> k + time_ops t) 0 (timing_times l.timing) in
  let own = function
    | Field { x; bits; _ } -> data_items x + ops x + opt ops bits
    | Expect (x, _) | Reserved x -> constant_words x
    | Skip n -> 1 + ops n
    | Stream { words; count; _ } -> 1 + opt ops words + opt (fun _ -> 1) count (* its UNTIL header *)
    | Crc _ -> 1 (* its CHECK *)
    | Stuffed _ | Chars _ | Monitored _ | Arbitration _ -> 0 (* contexts *)
    | Branch (c, _, _) -> branch_words c
    | Send (l, _) -> line_ops l
    | Receive (l, h, _) -> line_ops l + opt (fun h -> 1 + opt ops h.within) h
    | Assign (d, x) -> max (stores d) (ops x)
    | Hold t -> timed_words t + time_ops t
    | Wait (c, t, _, _) -> opt timed_words t + (if t = None then 1 else 0) + timer_ops c + opt time_ops t
    | Pop (_, d) -> stores d
    | Push (_, x) -> chunks (width x) + ops x
    | Drive _ | Goto _ -> 1
    | By_receiver _ | Fail _ | Machine _ -> 0
  in
  let rec full_node n = own n + List.fold_left (fun s a -> s + full_list a) 0 (arms n)
  and full_list l = List.fold_left (fun s n -> s + full_node n) 0 l in
  (* a piece, with what its code depends on: the machine its gotos go to,
     the machines with ~on around it if it arms a set *)
  let arms_set = exists_item (function Machine { on = _ :: _; _ } -> true | _ -> false) in
  let rec arms_any n = arms_set n || List.exists arms_any (inside n) in
  let key nodes (machine, ons) =
    (nodes, (if List.concat_map gotos nodes <> [] then machine else None), if List.exists arms_any nodes then ons else [])
  in
  (* the pieces of a list: its runs of nodes, from [i], of [n] nodes *)
  let run l i n = List.filteri (fun k _ -> k >= i && k < i + n) l in
  let met = Hashtbl.create 64 in
  let meet k = Hashtbl.replace met k (1 + Option.value (Hashtbl.find_opt met k) ~default:0) in
  let under ((_, ons) as ctx) n =
    match n with Machine { on; _ } -> (Some n, if on = [] then ons else n :: ons) | _ -> ctx
  in
  let rec scan ctx l =
    let len = List.length l in
    List.iteri (fun i _ -> for n = 1 to len - i do meet (key (run l i n) ctx) done) l;
    List.iter (fun n -> List.iter (scan (under ctx n)) (arms n)) l
  in
  List.iter (fun (t : transaction) -> scan (None, []) t.body) p.transactions;
  (* from the outside in, left to right: the longest (or the shortest)
     piece met twice is called, else the node's own words and its lists are
     looked at; each is a layout, the fewer words is taken *)
  let layout longest =
  let called = Hashtbl.create 64 in
  let rec words ctx l =
    let len = List.length l in
    let rec from i =
      if i >= len then 0
      else
        let callee n = let r = run l i n in (i > 0 || head_folds r) && full_list r >= 4 && Hashtbl.find met (key r ctx) >= 2 in
        let sizes = List.init (len - i) (fun k -> if longest then len - i - k else k + 1) in
        match List.find_opt callee sizes with
        | Some n ->
            let k = key (run l i n) ctx in
            (if Hashtbl.mem called k then 1 else (Hashtbl.replace called k (); full_list (run l i n))) + from (i + n)
        | None ->
            let x = List.nth l i in
            own x + List.fold_left (fun s a -> s + words (under ctx x) a) 0 (arms x) + from (i + 1)
    in
    from 0
  in
  List.fold_left (fun s (t : transaction) -> s + words (None, []) t.body) 0 p.transactions
  in
  min (layout true) (layout false)

(* A process's needs, in an engine class's terms (named for the process). *)
type needs = Chip.engine_class

let needs (p : process) : needs =
  let u = uses_of p in
  let words, flags = registers u in
  let most f l = List.fold_left (fun m x -> max m (f x)) 0 l in
  let stable x = match x.e with Stable (_, t) -> time_bits t | _ -> 0 in
  let on_entries n = match n with Machine { on; _ } -> List.length on | _ -> 0 in
  {
    Chip.name = p.p_name;
    count = 1;
    rf_words = words + Chip.temps + List.fold_left (fun s x -> s + chunks (width x)) 0 u.own;
    flags = flags + Chip.flag_temps;
    stables = List.length u.timers;
    stable_bits = most stable u.timers;
    slots = List.length u.slots;
    on_entries = List.fold_left (fun s n -> s + on_entries n) 0 u.ons;
    on_sets = armed_sets p;
    lines = List.length u.lines;
    timer_bits = max (most time_bits u.steps) (most time_bits (List.concat_map (fun (l : line) -> slot_times l.timing) u.lines));
    elapsed_bits = u.elapsed;
    crc_bits = most (fun (w, _, _, _) -> w) u.crcs;
    crc_configs = List.length u.crcs;
    channels = List.length u.chans;
    channel_entries = List.fold_left (fun s (c : Ir.channel) -> s + entries c) 0 u.chans;
    program_words = program_words p;
    local_pins = List.length u.pins;
    copies = List.fold_left (fun s x -> s + chunks (width x)) 0 u.lengths;
    contexts = List.length u.contexts;
    transactions = List.length p.transactions;
  }

(* Each limit of [c] that [n] breaks. *)
let fits (c : Chip.engine_class) (n : needs) =
  List.filter_map
    (fun ((what, limit), (_, need)) -> if need > limit then Some (Printf.sprintf "%s %d > %d" what need limit) else None)
    (List.combine (Chip.limits c) (Chip.limits n))

(* Per class that [n] does not fit, the limits it breaks. *)
let broken (classes : Chip.chip) n =
  String.concat "; "
    (List.filter_map
       (fun (c : Chip.engine_class) ->
         match fits c n with [] -> None | l -> Some (c.Chip.name ^ ": " ^ String.concat ", " l))
       classes)

let show_needs (n : needs) =
  String.concat ", " (List.map (fun (what, k) -> Printf.sprintf "%s %d" what k) (Chip.limits n))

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
type copy = Ir.copy

let copy ?(inverted = false) ~from pin = { pin; from; inverted }

type chip = { instances : instance list; copies : copy list; engines : Chip.chip }

let chip ?(engines = Chip.default) ?(copies = []) instances = { instances; copies; engines }
let same_pin (p : Ir.pin) (q : Ir.pin) = p.pin_id = q.pin_id

let kind_name = function
  | Input -> "input"
  | Output -> "output"
  | Open_drain -> "open_drain"
  | Inout -> "inout"
  | Lanes _ -> "lanes"

let place ?on (p : process) pins =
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
      let read = List.exists (same_pin pn) u.reads in
      match (pn.kind, x) with
      | _, Uio _ | Input, Ui _ | Output, Uo _ -> ()
      | _, Uo _ when read -> err "place %s: %s is read, and %s cannot be read (a uo pin)" p.p_name pn.pin_name (phys_name x)
      | (Open_drain | Inout), Uo _ -> () (* only where the pin copies another: see program *)
      | _ -> err "place %s: %s (%s) cannot go on %s, an input" p.p_name pn.pin_name (kind_name pn.kind) (phys_name x))
    pins;
  { i_name = p.p_name; process = p; pins; on }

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

(* The engine pins on a physical pin that can drive it, with their instance. *)
let drivers instances x =
  List.concat_map
    (fun (i : instance) -> List.filter_map (fun ((p : Ir.pin), y) -> if y = x && p.kind <> Input then Some (i, p) else None) i.pins)
    instances

(* How the drivers of one physical pin combine, by their kind (proto.mli: Programs). *)
let check_drivers who x ds ~copied =
  let kinds = List.sort_uniq compare (List.map (fun (_, (p : Ir.pin)) -> p.kind) ds) in
  let open_drain = List.mem Open_drain kinds in
  (match x with
  | Uo _ when not copied ->
      List.iter
        (fun ((_, (p : Ir.pin)) as d) ->
          if p.kind <> Output then
            err "%s on %s: open_drain and inout need uio, or a uo pin that copies another" (who [ d ]) (phys_name x))
        ds
  | _ -> ());
  if open_drain && List.length kinds > 1 then
    err "%s: open-drain and push-pull drivers cannot share it: %s" (phys_name x) (who ds);
  if List.length ds > 1 && not open_drain then (
    (match x with
    | Uio _ -> ()
    | _ -> err "%s is driven by %s: push-pull drivers share only a uio pin (it has an enable)" (phys_name x) (who ds));
    List.iter
      (fun ((_, (p : Ir.pin)) as d) ->
        if p.kind = Output then
          err "%s is driven by %s: %s always drives; declare it inout to share the pin" (phys_name x) (who ds)
            (who [ d ]))
      ds)

let check_copy who instances copies (c : copy) =
  let copied x = List.exists (fun (d : copy) -> d.pin = x) copies in
  let at = "copy on " ^ phys_name c.pin in
  (match c.pin with Ui _ -> err "%s: an input pin; the chip cannot drive it" at | _ -> ());
  if c.from = c.pin then err "%s: from itself" at;
  if List.length (List.filter (fun (d : copy) -> d.pin = c.pin) copies) > 1 then err "%s: given twice" at;
  if copied c.from then err "%s: from %s, itself a copy; copy that one's source" at (phys_name c.from);
  (match c.from with
  | Uo _ when drivers instances c.from = [] -> err "%s: from %s, which nothing drives" at (phys_name c.from)
  | _ -> ());
  List.iter
    (fun ((_, (p : Ir.pin)) as d) ->
      if p.kind = Output then
        err "%s: %s always drives, so the copy never shows; declare it inout to override the copy" at
          (who [ d ]))
    (drivers instances c.pin)

let chip_name (engines : Chip.chip) =
  String.concat " + " (List.map (fun (c : Chip.engine_class) -> Printf.sprintf "%d %s" c.count c.name) engines)

(* Each instance goes on an engine: of the class [place ~on] names, else of
   the first class in the chip's order that it fits and has one free. Pinned
   instances go first, so the others do not take their engines. Gives each
   instance's name with its class's. *)
let assign prog (engines : Chip.chip) (instances : instance list) =
  let names = List.map (fun (c : Chip.engine_class) -> c.name) engines in
  if List.length (List.sort_uniq compare names) <> List.length names then
    err "program %s: two engine classes named alike in %s" prog (chip_name engines);
  let taken = Hashtbl.create 8 in (* class name -> the instances on its engines *)
  let on_it (c : Chip.engine_class) = List.rev (Hashtbl.find_all taken c.name) in
  let free (c : Chip.engine_class) = List.length (on_it c) < c.count in
  let why n (c : Chip.engine_class) =
    match fits c n with
    | [] -> Printf.sprintf "%s: its %d taken (%s)" c.name c.count (String.concat ", " (on_it c))
    | l -> c.name ^ ": " ^ String.concat ", " l
  in
  let put (i : instance) =
    let n = needs i.process in
    let classes =
      match i.on with
      | None -> engines
      | Some k -> (
          match List.filter (fun (c : Chip.engine_class) -> c.name = k) engines with
          | [] -> err "program %s: %s is placed ~on:%S, and the chip (%s) has none" prog i.i_name k (chip_name engines)
          | l -> l)
    in
    match List.find_opt (fun c -> free c && fits c n = []) classes with
    | Some c ->
        Hashtbl.add taken c.name i.i_name;
        (i.i_name, c.name)
    | None ->
        err "program %s: %s fits no free engine of the chip (%s): %s" prog i.i_name (chip_name engines)
          (String.concat "; " (List.map (why n) classes))
  in
  let pinned, others = List.partition (fun (i : instance) -> i.on <> None) instances in
  let first = List.map put pinned in
  let placed = first @ List.map put others in
  List.map (fun (i : instance) -> (i.i_name, List.assoc i.i_name placed)) instances

let program name { instances; copies; engines } =
  List.iteri
    (fun k (i : instance) ->
      if List.exists (fun j -> j == i) (List.filteri (fun j _ -> j < k) instances) then
        err "chip: one instance of %s is listed twice; call place again for a second engine" i.i_name)
    instances;
  (* name repeated instances name#1, name#2 *)
  let name_of (i : instance) =
    let same = List.filter (fun (j : instance) -> j.i_name = i.i_name) instances in
    match List.find_index (fun j -> j == i) same with
    | Some k when List.length same > 1 -> Printf.sprintf "%s#%d" i.i_name (k + 1)
    | _ -> i.i_name
  in
  let who ds =
    String.concat " and "
      (List.map (fun (i, (p : Ir.pin)) -> Printf.sprintf "%s's %s (%s)" (name_of i) p.pin_name (kind_name p.kind)) ds)
  in
  let uses = List.map (fun (i : instance) -> (i, uses_of i.process)) instances in
  let uses_of_inst i = List.assq i uses in
  owned "var or result"
    (fun i -> List.filter_map (fun (k, n, id, _) -> if k = Param then None else Some (id, n)) (uses_of_inst i).regs)
    instances;
  owned "FIFO" (fun i -> List.map (fun (c : Ir.channel) -> (c.chan_id, c.chan_name)) (uses_of_inst i).chans) instances;
  let all_phys = List.sort_uniq compare (List.concat_map (fun (i : instance) -> List.map snd i.pins) instances) in
  List.iter
    (fun x ->
      let copied = List.exists (fun (c : copy) -> c.pin = x) copies in
      check_drivers who x (drivers instances x) ~copied)
    all_phys;
  List.iter (check_copy who instances copies) copies;
  let instances = List.map (fun (i : instance) -> { i with i_name = name_of i }) instances in
  let placed = assign name engines instances in
  { prog_name = name; instances; copies; engines; placed }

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
    let ch = { chan_name = name; chan_id = fresh (); chan_width = w.n; chan_depth = Option.value w.depth ~default:(default_depth w.n); to_host } in
    if frame_buffer ch && w.n > Chip.fb_word_bits then
      err "%s: %d-bit words, %d deep, is a frame buffer (more than %d entries), whose words have at most %d bits"
        name w.n ch.chan_depth Chip.fifo_entries Chip.fb_word_bits;
    ch
  let from_host = chan false
  let to_host = chan true
  let transaction name body =
    let body = flat body in
    restarts body;
    ignore (longest body);
    { t_name = name; body }

  let process name ts =
    let p = { p_name = name; transactions = ts } in
    let n = needs p in
    if List.for_all (fun c -> fits c n <> []) Chip.classes then err "process %s fits no engine class: %s" name (broken Chip.classes n);
    p

  let program = program
end

let ir p = p

let summary (p : program) =
  let b = Buffer.create 256 in
  let pr fmt = Printf.bprintf b fmt in
  pr "program %s: %d engine(s), on a chip of %s\n" p.prog_name (List.length p.instances) (chip_name p.engines);
  List.iter
    (fun (i : instance) ->
      let u = uses_of i.process in
      let regs k = List.rev (List.filter_map (fun (k', n, _, _) -> if k = k' then Some n else None) u.regs) in
      pr "  %s (on %s%s): %s\n" i.i_name (List.assoc i.i_name p.placed) (if i.on <> None then ", as placed" else "")
        (String.concat ", " (List.map (fun ((p : Ir.pin), x) -> p.pin_name ^ " => " ^ phys_name x) i.pins));
      pr "    needs: %s\n" (show_needs (needs i.process));
      pr "    transactions: %s\n" (String.concat ", " (List.map (fun (t : transaction) -> t.t_name) i.process.transactions));
      let list name l = if l <> [] then pr "    %s: %s\n" name (String.concat ", " l) in
      list "params" (regs Param);
      list "results" (regs Result);
      let fifo (c : Ir.channel) =
        (if c.to_host then "to_host " else "from_host ") ^ c.chan_name
        ^
        if c.chan_depth <> default_depth c.chan_width then Printf.sprintf " (%d words, %d entries)" c.chan_depth (entries c)
        else ""
      in
      list "FIFOs" (List.rev_map fifo u.chans);
      let worst f = List.fold_left (fun m (t : transaction) -> max m (f (longest t.body))) 0 i.process.transactions in
      pr "    longest run of steps: %d cycles\n" (worst fst);
      pr "    costliest step: %d cycles\n" (worst snd);
      let words, flags = registers u in
      pr "    vars: %d; register words: %d; flags: %d; errors reaching the host: %d\n"
        (List.fold_left (fun s (k, _, _, _) -> if k = Var then s + 1 else s) 0 u.regs)
        words flags u.errors)
    p.instances;
  let all_phys = List.sort_uniq compare (List.concat_map (fun (i : instance) -> List.map snd i.pins) p.instances) in
  List.iter
    (fun x ->
      match drivers p.instances x with
      | (_, (d : Ir.pin)) :: _ :: _ ->
          pr "  shared pin: %s (%s)\n" (phys_name x) (if d.kind = Open_drain then "open drain" else "push-pull")
      | _ -> ())
    all_phys;
  List.iter
    (fun (c : copy) ->
      pr "  %s copies %s%s\n" (phys_name c.pin) (phys_name c.from) (if c.inverted then ", inverted" else ""))
    p.copies;
  Buffer.contents b

module Cost = struct
  let ops = ops
  let stores = stores
  let assign_ops = assign_ops
  let timer_ops = timer_ops
  let setup = setup
  let own_work = own_work

  type nonrec gap = gap = { work : int; words : int; queued : bool }

  let frame_start = frame_start
  let after_bit = after_bit
  let gap_cost = gap_cost
  let after_item = after_item
  let after_test = after_test
end
