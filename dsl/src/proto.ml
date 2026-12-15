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
  | Has_data c -> "has_data " ^ c.chan_name
  | Drive_value i -> i ^ ".value"
  | Drive_enable i -> i ^ ".enable"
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

type 'a shape = { make : (string -> int -> t) -> 'a }

let bits n = if n <= 0 then err "bits %d: a width is at least 1" n else { make = (fun leaf -> leaf "" n) }
let id = ref 0
let reg kind name w = incr id; mk (Reg (kind, name, !id)) w
let const_value x = match x.e with Const b -> Some (int_of_string ("0b" ^ b)) | _ -> None
let is_const x = match x.e with Const _ -> true | _ -> false
let one_bit what c = if width c <> 1 then err "%s: %s is %d bits, not 1" what (show c) (width c)
let const what c = if not (is_const c) then err "%s %s: not a constant" what (show c)

(* Structural equality, for machine states and errors. *)
let same what a b =
  try compare a b = 0 with Invalid_argument _ -> err "%s are compared with =, so they cannot hold functions" what

let uniq what l = List.fold_left (fun acc x -> if List.exists (same what x) acc then acc else acc @ [ x ]) [] l

(* ---------------- Time ---------------- *)

type time = Ir.time

let nonneg what n = if n < 0 then err "%s %d: a time is not negative" what n
let ns n = nonneg "ns" n; Ns n
let us n = nonneg "us" n; Ns (n * 1_000)
let ms n = nonneg "ms" n; Ns (n * 1_000_000)
let cycles n = nonneg "cycles" n; Cycles n

let cycles_of x =
  if const_value x = Some 0 then err "cycles_of %s: a length of 0" (show x);
  Cycles_of x

(* In 60 MHz engine cycles, rounded up, when known at build time. *)
let to_cycles = function Ns n -> Some ((n * 60 + 999) / 1000) | Cycles n -> Some n | _ -> None
let at_least n what t =
  match to_cycles t with Some k when k < n -> err "%s: %d cycles; at least %d" what k n | _ -> ()

let positive what t = at_least 1 what t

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
let is p l = mk (Is (p, l)) 1
let rises p = mk (Rises p) 1
let falls p = mk (Falls p) 1
let stable c ~for_ = one_bit "stable" c; positive "stable ~for_" for_; mk (Stable (c, for_)) 1

type 'dir channel = Ir.channel

let has_data ch = mk (Has_data ch) 1

(* ---------------- Walking nodes ---------------- *)

type ('k, 's, 'e) node = 'e Ir.node
type ('s, 'e) item = ([ `Item ], 's, 'e) node
type ('s, 'e) step = ([ `Step ], 's, 'e) node
type no_machine = |


(* The nodes directly inside [n]. *)
let inside = function
  | Field _ | Reserved _ | Hunt _ | Skip _ | Fail _ | Goto _ | Goto_pending _ | Drive _ | Assign _ | Hold _ | Stay
  | Pop _ | Push _ ->
      []
  | Expect (_, l) | By_receiver l | Seq l | Wait (_, _, l) | Stream { else_ = l; _ } -> l
  | Crc { over; _ } -> over
  | Stuffed { over; else_; _ } | Monitored { over; else_ } | Arbitration { over; else_ } -> over @ else_
  | Branch (_, a, b) -> a @ b
  | Send (_, f) | Receive (_, f) -> f
  | Machine { states; _ } -> List.concat states

(* The frame items directly inside an item (not its ~else_ steps). *)
let sub_items = function
  | By_receiver l | Crc { over = l; _ } | Stuffed { over = l; _ } | Monitored { over = l; _ } | Arbitration { over = l; _ } -> l
  | Branch (_, a, b) -> a @ b
  | _ -> []

let rec fails n = match n with Fail e -> [ e ] | n -> List.concat_map fails (inside n)

(* The states named by [goto]s not yet numbered by a machine. *)
let rec pending = function Goto_pending v -> [ v ] | Machine _ -> [] | n -> List.concat_map pending (inside n)

(* Number the pending gotos of [n] (not those of machines inside it). *)
let rec number index n =
  let l x = List.map (number index) x in
  match n with
  | Goto_pending v -> Goto (index v)
  | Expect (c, x) -> Expect (c, l x)
  | By_receiver x -> By_receiver (l x)
  | Seq x -> Seq (l x)
  | Wait (c, t, x) -> Wait (c, t, l x)
  | Stream r -> Stream { r with else_ = l r.else_ }
  | Crc r -> Crc { r with over = l r.over }
  | Stuffed r -> Stuffed { r with over = l r.over; else_ = l r.else_ }
  | Monitored r -> Monitored { over = l r.over; else_ = l r.else_ }
  | Arbitration r -> Arbitration { over = l r.over; else_ = l r.else_ }
  | Branch (c, a, b) -> Branch (c, l a, l b)
  | Send (ln, f) -> Send (ln, l f)
  | Receive (ln, f) -> Receive (ln, l f)
  | Field _ | Reserved _ | Hunt _ | Skip _ | Fail _ | Goto _ | Drive _ | Assign _ | Hold _ | Stay | Pop _ | Push _
  | Machine _ ->
      n

(* ---------------- Lines ---------------- *)

type bit_order = Ir.bit_order = Msb_first | Lsb_first
type byte_order = Ir.byte_order = Big_endian | Little_endian
type coding = Ir.coding = Nrz | Nrzi | Manchester
type edge = Ir.edge = Rise | Fall
type timing = Ir.line_timing
type line = Ir.line

module Timing = struct
  let period p = at_least 4 "Timing.period" p; Period p

  let quanta ~quantum ~segments:((sync, prop, p1, p2) as segments) ~sjw =
    at_least 2 "Timing.quanta ~quantum" quantum;
    if sync < 1 || prop < 1 || p1 < 1 || p2 < 1 then err "Timing.quanta: every segment is at least 1 quantum";
    if sjw < 1 || sjw > min p1 p2 then err "Timing.quanta: ~sjw:%d is not 1..min phase1 phase2" sjw;
    Quanta { quantum; segments; sjw }

  let clocked ~t_low ~t_high ~t_setup ~t_hold clock =
    at_least 2 "Timing.clocked ~t_low" t_low;
    at_least 2 "Timing.clocked ~t_high" t_high;
    (match (to_cycles t_low, to_cycles t_setup, to_cycles t_hold) with
    | Some l, Some s, Some h when s + h > l ->
        err "Timing.clocked: t_setup + t_hold (%d cycles) do not fit in t_low (%d cycles)" (s + h) l
    | _ -> ());
    Clocked { clock; t_low; t_high; t_setup; t_hold }

  let clocked_by ~sample clock = Clocked_by (clock, sample)
end

let bit_times (l : line) n =
  if n < 1 then err "bit_times %d: at least 1" n;
  match l.timing with
  | Period _ | Quanta _ -> Bit_times (l.timing, n)
  | Clocked _ | Clocked_by _ -> err "bit_times: a clocked line has no fixed bit period"


let line ?tx ?rx ?(bit_order = Msb_first) ?(byte_order = Big_endian) ?(coding = Nrz) timing =
  (match timing with
  | Clocked { clock; _ } | Clocked_by (clock, _) ->
      let is_clock = function Some p -> p == clock | None -> false in
      if is_clock tx || is_clock rx then err "line: the clock %s is also a data pin" clock.pin_name
  | _ -> ());
  { tx; rx; timing; bit_order; byte_order; coding }

(* ---------------- Items ---------------- *)

let field ?bytes x =
  if is_const x then err "field %s: a constant is not data; use expect or reserved" (show x);
  Option.iter
    (fun n ->
      if width x mod 8 <> 0 then err "field %s ~bytes: %d bits is not whole bytes" (show x) (width x);
      match const_value n with
      | Some k when k > width x / 8 -> err "field %s ~bytes:%d: the field has %d bytes" (show x) k (width x / 8)
      | _ -> ())
    bytes;
  Field { x; bytes }

let expect ~else_ c =
  const "expect" c;
  Expect (c, else_)
let reserved c = const "reserved" c; Reserved c
let hunt c = const "hunt" c; Hunt c
let skip n = if n < 1 then err "skip %d: at least 1 bit" n else Skip n

type length = Ir.length = Bytes of t | Until of t

let rec bits_for n = if n = 0 then 0 else 1 + bits_for (n lsr 1)

let stream ?count ?(else_ = []) ~max_bytes ch length =
  if ch.chan_width <> 8 then err "stream %s: a %d-bit FIFO; a stream moves bytes" ch.chan_name ch.chan_width;
  if max_bytes < 1 then err "stream %s ~max_bytes:%d: at least 1" ch.chan_name max_bytes;
  (match length with Until c -> one_bit "stream Until" c | Bytes _ -> ());
  Option.iter
    (fun c ->
      if width c < bits_for max_bytes then
        err "stream %s ~count:%s: %d bits cannot count to %d" ch.chan_name (show c) (width c) max_bytes)
    count;
  Stream { ch; length; max_bytes; count; else_ }

let crc ?bit_order ?(init = 0) ?(xor_out = 0) ~ok ~width ~poly over =
  if width < 1 || width > 32 then err "crc ~width:%d: 1..32" width;
  if poly = 0 then err "crc ~poly:0";
  if over = [] then err "crc over nothing";
  let rec has_skip n = (match n with Skip _ -> true | _ -> false) || List.exists has_skip (sub_items n) in
  if List.exists has_skip over then err "crc over a skip: nobody drives those bits";
  let rec until_inside n = (match n with Stream { length = Until _; _ } -> true | _ -> false) || List.exists until_inside (sub_items n) in
  (match List.rev over with
  | Stream { length = Until _; _ } :: rest ->
      if List.exists until_inside rest then err "crc: only its last item may be a stream (Until _)";
      if width mod 8 <> 0 then err "crc ~width:%d over a stream (Until _): the CRC must be whole bytes" width
  | l -> if List.exists until_inside l then err "crc: a stream (Until _) must be its last item");
  let fits what v = if v < 0 || v >= 1 lsl width then err "crc %s:0x%x: more than %d bits" what v width in
  fits "~poly" poly;
  fits "~init" init;
  fits "~xor_out" xor_out;
  one_bit "crc ~ok" ok;
  Crc { width; poly; init; xor_out; bit_order; ok; over }

type parity = Even | Odd

let parity ~ok kind over = crc ~ok ~width:1 ~poly:1 ~xor_out:(if kind = Odd then 1 else 0) over
let stuffed ~after ~else_ over = if after < 1 then err "stuffed ~after:%d: at least 1" after else Stuffed { after; over; else_ }
let by_receiver l = By_receiver l

let monitored ~else_ over = Monitored { over; else_ }
let arbitration ~else_ over = Arbitration { over; else_ }

(* ---------------- Items and steps ---------------- *)

let branch ?(else_ = []) c then_ = one_bit "branch" c; Branch (c, then_, else_)
let constant what v = if not (Obj.is_int (Obj.repr v)) then err "%s must be constant constructors (A | B), without arguments" what

let fail e = constant "errors" e; Fail e
let goto s = constant "machine states" s; Goto_pending (Obj.repr s)

(* ---------------- Steps ---------------- *)

let send l f = Send (l, f)
let receive l f = Receive (l, f)
let drive p l = Drive (p, l)
let hold t = Hold t

let wait ?timeout ?(else_ = []) c =
  one_bit "wait" c;
  (match (timeout, else_) with None, _ :: _ -> err "wait ~else_ needs ~timeout" | _ -> ());
  Option.iter (positive "wait ~timeout") timeout;
  if timeout = None && const_value c = Some 0 then err "wait gnd waits forever: use stay in a machine with ~on";
  Wait (c, timeout, else_)

let stay = Stay

let machine ?(on = []) start f =
  let states = ref [] (* reached, newest first *) and bodies = ref [] in
  let index v =
    let rec go i = function [] -> None | x :: r -> if same "machine states" x v then Some i else go (i + 1) r in
    go 0 (List.rev !states)
  in
  let rec visit v =
    match index v with
    | Some i -> i
    | None ->
        states.contents <- v :: !states;
        let i = List.length !states - 1 in
        let body = f (Obj.obj v) in
        bodies.contents <- (i, body) :: !bodies;
        List.iter (fun v -> ignore (visit v)) (List.concat_map pending body);
        i
  in
  constant "machine states" start;
  ignore (visit (Obj.repr start));
  let on = List.map (fun (c, s) -> one_bit "machine ~on" c; (c, visit (Obj.repr s))) on in
  let number_state i = List.map (number (fun v -> Option.get (index v))) (List.assoc i !bodies) in
  Machine { states = List.init (List.length !states) number_state; on }

let seq l = Seq l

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
  Pop (ch, into)

let push ch x =
  if width x <> ch.chan_width then err "push %s: %d bits into a %d-bit FIFO" (show x) (width x) ch.chan_width;
  Push (ch, x)

let ( := ) dst x =
  destinations ":=" dst;
  if width dst <> width x then err "%s := %s: %d bits := %d bits" (show dst) (show x) (width dst) (width x);
  Assign (dst, x)

(* ---------------- Checking a process ---------------- *)

type 'e process = 'e Ir.process
type 'e transaction = 'e Ir.transaction

(* Everything a process touches. *)
type uses = {
  mutable pins : Ir.pin list;
  mutable regs : (reg * string * int) list;
  mutable chans : Ir.channel list;
  mutable errors : int; (* distinct errors that can reach the host *)
}

let addq x l = if List.memq x l then l else x :: l
let add_pin u p = u.pins <- addq p u.pins
let add_chan u c = u.chans <- addq c u.chans

let rec expr u x =
  match x.e with
  | Reg (k, n, i) -> if not (List.mem (k, n, i) u.regs) then u.regs <- (k, n, i) :: u.regs
  | Is (p, _) | Rises p | Falls p -> add_pin u p
  | Has_data c -> add_chan u c
  | Stable (c, t) -> expr u c; time u t
  | Op (_, l) | Concat l -> List.iter (expr u) l
  | Mux (s, l) -> List.iter (expr u) (s :: l)
  | Select (a, _, _) -> expr u a
  | Const _ -> ()
  | Drive_value _ | Drive_enable _ | Pin_in _ -> err "pin_in is for a program's custom share, not a process"

and time u = function Ns _ | Cycles _ -> () | Bit_times (tm, _) -> timing u tm | Cycles_of x -> expr u x

and timing u = function
  | Period t -> time u t
  | Quanta { quantum; _ } -> time u quantum
  | Clocked { clock; t_low; t_high; t_setup; t_hold } ->
      add_pin u clock;
      List.iter (time u) [ t_low; t_high; t_setup; t_hold ]
  | Clocked_by (clock, _) -> add_pin u clock

let write u what x = destinations what x; expr u x

(* Steps that take time. *)
let rec timed = function
  | Send _ | Receive _ | Hold _ | Wait _ | Stay | Machine _ | Pop _ -> true
  | Seq l -> List.exists timed l
  | Branch (_, a, b) -> List.exists timed (a @ b)
  | _ -> false

let rec jumps l = match List.rev l with (Fail _ | Goto _ | Goto_pending _) :: _ -> true | Branch (_, a, b) :: _ -> jumps a && jumps b | _ -> false

type ctx = {
  frame : [ `Send | `Receive ] option; (* inside a send / receive *)
  reads : bool; (* this side reads the current item *)
  pauses : bool; (* we drive the bit clock, so the frame can wait *)
  last : bool; (* nothing of the frame comes after this item *)
  machine : [ `None | `Plain | `On ]; (* the enclosing machine, and whether it has ~on *)
  unread : int list ref; (* registers a received frame stores into later *)
}

let rec reg_ids x =
  match x.e with
  | Reg (_, _, id) -> [ id ]
  | Op (_, l) | Concat l -> List.concat_map reg_ids l
  | Mux (s, l) -> List.concat_map reg_ids (s :: l)
  | Select (a, _, _) | Stable (a, _) -> reg_ids a
  | _ -> []

(* The registers that the items of a received frame store into. *)
let rec stored = function
  | Field { x; _ } -> reg_ids x
  | Crc { ok; over; _ } -> reg_ids ok @ List.concat_map stored over
  | Stream { count = Some c; _ } -> reg_ids c
  | n -> List.concat_map stored (sub_items n)

let mark_read c x = c.unread.contents <- List.filter (fun i -> not (List.mem i (reg_ids x))) !(c.unread)

(* Items that make the other side drive, or us read back. *)
let rec other_way ~sending = function
  | By_receiver _ -> true
  | (Monitored _ | Arbitration _) when sending -> true
  | n -> List.exists (other_way ~sending) (sub_items n)

let rec arbitrates n = (match n with Arbitration _ -> true | _ -> false) || List.exists arbitrates (sub_items n)

let rec check u c n =
  let steps l = List.iter (check u { c with frame = None; reads = false; last = false; unread = ref [] }) l in
  let items l = List.iteri (fun i x -> check u { c with last = c.last && i = List.length l - 1 } x) l in
  let in_frame what = if c.frame = None then err "%s is a frame item: use it inside send or receive" what in
  (* an item's ~else_ runs between two bits, on the side that reads *)
  let between ~runs what l =
    if runs then (
      if (not c.pauses) && (not c.last) && List.exists timed l && not (jumps l) then
        err "%s ~else_ takes time between two bits, but the bit clock does not wait; end it with fail or goto" what;
      steps l)
  in
  match n with
  | Field { x; bytes } ->
      in_frame "field";
      Option.iter (expr u) bytes;
      let rec storable x = match x.e with Reg ((Var | Result), _, _) -> true | Concat l -> List.for_all storable l | _ -> false in
      if c.reads && not (storable x) then
        err "field %s is read here, but it is a param or an expression; receive into a var, then compare with branch"
          (show x);
      if c.reads then (write u "field" x; mark_read c x) else expr u x
  | Expect (_, e) -> in_frame "expect"; between ~runs:c.reads "expect" e
  | Reserved _ -> in_frame "reserved"
  | Hunt _ -> err "hunt: only as the first item of a send or receive"
  | Crc { ok; over; _ } -> in_frame "crc / parity"; write u "crc / parity ~ok" ok; items over; mark_read c ok
  | Stuffed { over; else_; _ } -> in_frame "stuffed"; items over; between ~runs:c.reads "stuffed" else_
  | By_receiver l -> in_frame "by_receiver"; List.iter (check u { c with reads = c.frame = Some `Send }) l
  | Monitored { over; else_ } -> in_frame "monitored"; items over; between ~runs:(not c.reads) "monitored" else_
  | Arbitration { over; else_ } -> in_frame "arbitration"; items over; between ~runs:(not c.reads) "arbitration" else_
  | Skip _ -> in_frame "skip"
  | Stream { ch; length; count; else_; _ } ->
      in_frame "stream";
      add_chan u ch;
      if ch.to_host <> c.reads then
        err "stream %s: the reader pushes a to_host FIFO, the sender pops a from_host one" ch.chan_name;
      (match length with
      | Bytes x -> expr u x
      | Until x -> if not c.reads then err "stream %s (Until _): only a reader stops on a condition" ch.chan_name; expr u x);
      if c.reads then Option.iter (fun n -> write u "stream ~count" n; mark_read c n) count;
      between ~runs:c.reads "stream" else_
  | Branch (x, a, b) ->
      expr u x;
      if List.exists (fun i -> List.mem i !(c.unread)) (reg_ids x) then
        err "branch %s: tests a field this frame reads only later" (show x);
      items a;
      items b
  | Fail _ | Goto _ -> ()
  | Goto_pending _ -> err "goto outside a machine"
  | Send (l, f) ->
      transfer u c l f ~sending:true;
      (* after losing arbitration the sender reads the rest as a receiver *)
      if List.exists arbitrates f then transfer u c l f ~sending:false
  | Receive (l, f) -> transfer u c l f ~sending:false
  | Drive (p, _) -> add_pin u p
  | Assign (dst, x) -> write u ":=" dst; expr u x
  | Hold t -> time u t
  | Wait (x, t, e) -> expr u x; Option.iter (time u) t; steps e
  | Stay -> if c.machine <> `On then err "stay waits for a machine's ~on, and there is none"
  | Machine { states; on } ->
      List.iter (fun (x, _) -> expr u x) on;
      let c = { c with frame = None; reads = false; machine = (if on = [] && c.machine <> `On then `Plain else `On) } in
      List.iter (List.iter (check u c)) states
  | Seq l -> steps l
  | Pop (ch, into) -> add_chan u ch; write u "pop ~into" into
  | Push (ch, x) -> add_chan u ch; expr u x

and transfer u c (l : line) f ~sending =
  let what = if sending then "send" else "receive" in
  let own, other = if sending then (l.tx, l.rx) else (l.rx, l.tx) in
  (match own with
  | Some p -> add_pin u p
  | None -> err "%s on a line without ~%s" what (if sending then "tx" else "rx"));
  if List.exists (other_way ~sending) f then (
    match other with
    | Some p -> add_pin u p
    | None -> err "%s: by_receiver and monitored need a line with both ~tx and ~rx" what);
  timing u l.timing;
  let f = match f with Hunt _ :: rest -> rest | f -> f in
  let pauses = match l.timing with Clocked _ -> true | _ -> false in
  let unread = ref (if sending then [] else List.concat_map stored f) in
  List.iteri
    (fun i x ->
      check u
        { c with frame = Some (if sending then `Send else `Receive); reads = not sending; pauses; last = i = List.length f - 1; unread }
        x)
    f

let uses_of (p : _ process) =
  let u = { pins = []; regs = []; chans = []; errors = 0 } in
  List.iter
    (fun (t : _ transaction) ->
      List.iter (check u { frame = None; reads = false; pauses = true; last = false; machine = `None; unread = ref [] }) t.body;
      u.errors <- u.errors + List.length (uniq "errors" (List.concat_map fails t.body)))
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
type signals = { value : t; enable : t; conflict : t }
type share = (instance -> signals) -> instance list -> signals

let any_ l = List.fold_left ( |: ) gnd l

let wired_and : share = fun d ds -> { value = gnd; enable = any_ (List.map (fun i -> (d i).enable) ds); conflict = gnd }

let tri_state : share =
 fun d ds ->
  let ds = List.map d ds in
  let rec pick = function [] -> gnd | x :: r -> mux2 x.enable x.value (pick r) in
  let rec two = function [] -> gnd | x :: r -> (x &: any_ r) |: two r in
  let enables = List.map (fun x -> x.enable) ds in
  { value = pick ds; enable = any_ enables; conflict = two enables }

let custom f : share = fun d _ -> f d
let pin_in x = match x with Uo _ -> err "pin_in (%s): an output pin" (phys_name x) | _ -> mk (Pin_in x) 1

type chip = { instances : instance list; share : (phys * share) list }

let chip ?(share = []) instances = { instances; share }

let place p pins =
  let u = uses_of p in
  List.iter
    (fun (pn : Ir.pin) ->
      match List.filter (fun (q, _) -> q == pn) pins with
      | [] -> err "place %s: pin %s is not placed" p.p_name pn.pin_name
      | [ _ ] -> ()
      | _ -> err "place %s: pin %s is placed twice" p.p_name pn.pin_name)
    u.pins;
  List.iter
    (fun ((pn : Ir.pin), x) ->
      if not (List.memq pn u.pins) then err "place %s: %s is placed but not used" p.p_name pn.pin_name;
      (match List.find_opt (fun ((q : Ir.pin), y) -> y = x && q != pn) pins with
      | Some (q, _) -> err "place %s: %s and %s are both on %s" p.p_name pn.pin_name q.pin_name (phys_name x)
      | None -> ());
      let ok = match (pn.kind, x) with _, Uio _ | Input, Ui _ | Output, Uo _ -> true | _ -> false in
      if not ok then
        err "place %s: %s cannot go on %s (open_drain and inout need uio)" p.p_name pn.pin_name (phys_name x))
    pins;
  Instance { i_name = p.p_name; process = p; pins }

(* Things a process owns: no other process may use them. *)
let owned what ~same (key : 'a -> string) (items : instance -> 'a list) instances =
  let owners = ref [] in
  List.iter
    (fun (Instance i as inst) ->
      List.iter
        (fun x ->
          match List.find_opt (fun (y, _) -> same y x) !owners with
          | Some (_, p) when p != Obj.repr i.process ->
              err "%s %s is used by two processes; processes talk through host FIFOs" what (key x)
          | Some _ -> ()
          | None -> owners.contents <- (x, Obj.repr i.process) :: !owners)
        (items inst))
    instances

let program name { instances; share } =
  List.iteri
    (fun k inst ->
      if List.exists (fun j -> j == inst) (List.filteri (fun j _ -> j < k) instances) then
        let (Instance i) = inst in
        err "chip: one instance of %s is listed twice; call place again for a second engine" i.i_name)
    instances;
  (* name repeated instances name#1, name#2 *)
  let name_of inst =
    let (Instance i) = inst in
    let same = List.filter (fun (Instance j) -> j.i_name = i.i_name) instances in
    if List.length same = 1 then i.i_name
    else
      let rec idx n = function [] -> n | x :: r -> if x == inst then n else idx (n + 1) r in
      Printf.sprintf "%s#%d" i.i_name (idx 1 same)
  in
  let uses = List.map (fun (Instance i as inst) -> (inst, uses_of i.process)) instances in
  let uses_of_inst inst = List.assq inst uses in
  owned "var or result" ~same:( = ) (fun (_, n, _) -> n)
    (fun inst -> List.filter (fun (k, _, _) -> k <> Param) (uses_of_inst inst).regs)
    instances;
  owned "FIFO" ~same:( == ) (fun (c : Ir.channel) -> c.chan_name) (fun inst -> (uses_of_inst inst).chans) instances;
  let pins_on x (Instance i) = List.filter (fun (_, y) -> y = x) i.pins in
  let drivers x =
    List.filter (fun inst -> List.exists (fun ((p : Ir.pin), _) -> p.kind <> Input) (pins_on x inst)) instances
  in
  let open_drain_only x =
    List.for_all (fun inst -> List.for_all (fun ((p : Ir.pin), _) -> p.kind = Open_drain || p.kind = Input) (pins_on x inst))
  in
  let resolve x (policy : share) ds =
    if policy == wired_and && not (open_drain_only x ds) then
      err "share on %s: wired_and needs open_drain pins (a driver here drives high)" (phys_name x);
    let d inst =
      if not (List.memq inst ds) then err "share on %s: %s does not drive it" (phys_name x) (name_of inst);
      let n = name_of inst ^ "@" ^ phys_name x in
      { value = mk (Drive_value n) 1; enable = mk (Drive_enable n) 1; conflict = gnd }
    in
    let r = policy d ds in
    let leaves = ref [] in
    let rec go y =
      match y.e with
      | Pin_in z when z = x -> err "share on %s: it reads its own pin (a loop)" (phys_name x)
      | Drive_value _ | Drive_enable _ | Pin_in _ ->
          if not (List.mem y.e !leaves) then leaves.contents <- y.e :: !leaves
      | Const _ -> ()
      | Op (_, l) | Concat l -> List.iter go l
      | Mux (s, l) -> List.iter go (s :: l)
      | Select (a, _, _) -> go a
      | _ -> err "share on %s: %s is not a driver's signal, a pin_in or a constant" (phys_name x) (show y)
    in
    List.iter
      (fun (what, y) -> one_bit ("share on " ^ phys_name x ^ ": " ^ what) y; go y)
      [ ("value", r.value); ("enable", r.enable); ("conflict", r.conflict) ];
    (match (x, r.enable.e) with
    | Uo _, Const "1" | (Ui _ | Uio _), _ -> ()
    | Uo _, _ -> err "share on %s: a uo pin is always driven; its enable must be vdd" (phys_name x));
    if List.length !leaves > 4 then
      err "share on %s needs %d signals; a pin combines at most 4" (phys_name x) (List.length !leaves);
    (x, { Ir.value = r.value; enable = r.enable; conflict = r.conflict })
  in
  List.iter
    (fun (x, _) ->
      (match x with Ui _ -> err "share on %s: an input pin; nothing drives it" (phys_name x) | _ -> ());
      if List.length (List.filter (fun (y, _) -> y = x) share) > 1 then err "share on %s: given twice" (phys_name x);
      if drivers x = [] then err "share on %s: no placed process drives it" (phys_name x))
    share;
  let all_phys = List.sort_uniq compare (List.concat_map (fun (Instance i) -> List.map snd i.pins) instances) in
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
  let instances = List.map (fun (Instance i as inst) -> Instance { i with i_name = name_of inst }) instances in
  { prog_name = name; instances; shares }

(* ---------------- Declarations ---------------- *)

type program = Ir.program

module Declare = struct
  let pin name kind = { pin_name = name; kind }
  let decl kind name sh = sh.make (fun sub w -> reg kind (name ^ sub) w)
  let param name sh = decl Param name sh
  let result name sh = decl Result name sh
  let var name sh = decl Var name sh
  let chan to_host name sh = { chan_name = name; chan_width = width (sh.make (fun _ w -> zero w)); to_host }
  let from_host = chan false
  let to_host = chan true
  let fields build = { make = (fun leaf -> build (fun f sh -> sh.make (fun sub w -> leaf ("." ^ f ^ sub) w))) }
  let transaction name body = { t_name = name; body }

  let process name ts =
    let p = { p_name = name; transactions = ts } in
    ignore (uses_of p);
    p

  let program = program
end

let ir p = p

let summary (p : program) =
  let b = Buffer.create 256 in
  let pr fmt = Printf.bprintf b fmt in
  pr "program %s: %d engine(s)\n" p.prog_name (List.length p.instances);
  List.iter
    (fun (Instance i) ->
      let u = uses_of i.process in
      let regs k = List.rev (List.filter_map (fun (k', n, _) -> if k = k' then Some n else None) u.regs) in
      pr "  %s: %s\n" i.i_name
        (String.concat ", " (List.map (fun ((p : Ir.pin), x) -> p.pin_name ^ " => " ^ phys_name x) i.pins));
      pr "    transactions: %s\n" (String.concat ", " (List.map (fun (t : _ transaction) -> t.t_name) i.process.transactions));
      let list name l = if l <> [] then pr "    %s: %s\n" name (String.concat ", " l) in
      list "params" (regs Param);
      list "results" (regs Result);
      list "FIFOs" (List.rev_map (fun c -> (if c.to_host then "to_host " else "from_host ") ^ c.chan_name) u.chans);
      pr "    vars: %d; errors reaching the host: %d\n"
        (List.fold_left (fun s (k, _, _) -> if k = Var then s + 1 else s) 0 u.regs)
        u.errors)
    p.instances;
  List.iter (fun (x, _) -> pr "  shared pin: %s\n" (phys_name x)) p.shares;
  Buffer.contents b
