(* The IR that [Proto] builds: plain data, for the backends (IR -> Hardcaml
   reference circuit, IR -> barrel image). Times are in 60 MHz cycles;
   errors and machine states are numbers (their constructor's index).
   Interface version [version] (docs/flow.md): bump it with any change a
   backend must follow (a node, a field, a meaning).

   Version 3 (docs/studies/lang-ext.md) adds the language extensions; a
   program that uses none of them builds exactly the IR of version 2 (new
   record fields at their defaults), and [extensions] lists the ones a
   process uses, for a backend that does not lower them yet. *)

let version = 3

type pin_kind = Input | Output | Open_drain | Inout | Lanes of pin list (* first wire first *)

(* [min_gap]: the other side's promise, the shortest time in cycles between
   two edges of the pin (None: no promise). *)
and pin = { pin_name : string; pin_id : int; kind : pin_kind; min_gap : int option }
type level = Low | High | Released
type phys = Ui of int | Uo of int | Uio of int (* Tiny Tapeout pin banks *)
type channel = { chan_name : string; chan_id : int; chan_width : int; chan_depth : int (* words *); to_host : bool }
type reg = Param | Result | Var | Shared (* a program-wide var: one process writes it, any read it *)

type time = Cycles of int | Cycles_of of expr * time option (* expression and lower bound *)

and expr = { e : expr_node; width : int }

and expr_node =
  | Reg of reg * string * int (* kind, name, unique id *)
  | Const of string (* binary, MSB first *)
  | Op of string * expr list (* a Hardcaml primitive: "&:", "+:", "==:", ... *)
  | Mux of expr * expr list
  | Select of expr * int * int
  | Concat of expr list (* MSB first *)
  | Shift of expr * expr list (* log_shift: by the run-time amount, the value shifted by 0, 1, ... (the first is the value; an amount past the list: 0s) *)
  | Is of pin * level
  | Rises of pin
  | Falls of pin
  | Stable of expr * time (* has held for the last [time], continuously *)
  | Has_data of channel * expr (* at least this many words *)
  | Has_room of channel * expr
  | Index of table * expr (* an element; an index past the end reads 0 *)

(* An array of [len] elements of [elt] bits: a constant table, a var (0 at
   reset) or a param (the host writes it while idle). *)
and table = { tbl_name : string; tbl_id : int; elt : int; len : int; tkind : [ `Const of string list (* binary, MSB first *) | `Var | `Param ] }

type edge = Rise | Fall | Both (* Both: a bit per clock edge *)

(* The bit clock of a line. *)
type line_timing =
  | Period of { bit : time; sample : time option; resync : time option (* CAN's, by at most this *) }
  (* [read]: rx is read this long after the bit's first edge (None: at its sample edge) *)
  | Clocked of { clock : pin; sample : edge; idle : level; t_low : time; t_high : time; t_hold : time; read : time option; stretch : int option }
  (* [stretch] (r4-fit): cycles; each phase of the clock lasts at least its
     t_low / t_high and may last up to this when the engine is not ready
     (proto.mli Timing.clocked ~stretch); None: exactly *)
  (* [preload]: a fresh send drives its first bit as it starts, to the first change edge; [release_at_edge]:
     tx driven in a transfer's last bit releases only at the next change edge *)
  | Clocked_by of { clock : pin; sample : edge; t_hold : time; min_period : time; preload : bool; release_at_edge : bool }
  | Pulses of { zero : (level * time) list; one : (level * time) list; read : time option }
  (* An alphabet of symbols: [zero] and [one] carry data bits, [others] are
     sent and read by [Sym] items; symbols may start at either level. With
     [tol] (cycles), a reader matches each segment's length within +-tol
     (and [read] is unused); without, it reads at [read] as Pulses does. *)
  | Symbols of { zero : (level * time) list; one : (level * time) list; others : (level * time) list list; tol : int option; read : time option }

type bit_order = Msb_first | Lsb_first

(* A cell coding: each bit is [n] cells of a bit time / n. [enc.(2 * state
   + bit)] is the bit's cells (first first, true = high) and the state
   after; a reader decodes with the same table (a pattern that is in no
   entry of its state is a code violation). *)
type cells = { n : int; states : int; enc : (bool list * int) array }

type coding = Nrz | Nrzi | Manchester | Cells of cells

(* [inverted]: every level on tx and rx is the other one on the wire (idle,
   start and stop bits, data, symbols; released stays released). [de]: a
   driver enable, high from a transfer's first bit this side drives until
   tx releases, else low. *)
type line = {
  tx : pin option;
  rx : pin option;
  idle : level;
  bit_order : bit_order;
  coding : coding;
  timing : line_timing;
  inverted : bool;
  de : pin option;
}

(* A checksum accumulator: its state is the var [reg]. Fed bits in wire
   order (data bits only: before coding, framing and stuffing). Crc as
   [Crc] (value: reg xor xor_out); Sum: every [unit] bits fed (in the
   line's bit order) are a word added into reg, mod 2^width ([`Add]), with
   the carry added back in ([`Add_carry]), or xored ([`Xor]). *)
type acc_kind =
  | Crc_acc of { width : int; poly : int; init : int; xor_out : int }
  | Sum_acc of { width : int; unit : int; op : [ `Add | `Add_carry | `Xor ]; init : int }

type acc = { acc_name : string; acc_id : int; reg : expr; akind : acc_kind }

(* A named point in time: the start of the timed step it marks. *)
type anchor = { anc_name : string; anc_id : int (* 0: the end of the timed step before *) }

(* Where a Period line reads its bit, [p] cycles long, with no ~sample:
   half way, Manchester 3/4 (in its second half). The one definition:
   the checker, the interpreter, the compiler and the spec layer read it. *)
let read_point coding p = if coding = Manchester then p * 3 / 4 else p / 2

(* Frame items and steps share one type, so [branch] serves both. *)
type node =
  (* items *)
  | Field of { x : expr; bits : expr option; into : expr option; order : bit_order option (* None: the line's *) }
  | Expect of expr * node list
  | Reserved of expr
  | Skip of expr
  (* [words], or (a reader) words until [until] holds, counted into [count];
     [into]: where a sender that loses arbitration pushes what it reads *)
  | Stream of {
      ch : channel;
      words : expr option;
      until : expr option;
      count : expr option;
      into : channel option;
      else_ : node list option;
      keep : bool; (* a sender leaves the words it read in the FIFO until a [Commit] *)
    }
  (* CRC sees data before stuffing, character framing and line coding. *)
  | Crc of { width : int; poly : int; init : int; xor_out : int; ok : expr option; over : node list }
  | Stuffed of { after : int; value : expr option; over : node list; else_ : node list option }
  | Chars of { parity : [ `Even | `Odd ] option; stop : int; ok : expr option; over : node list; else_ : node list option; data : int (* bits a character *) }
  | By_receiver of node list
  | Monitored of { over : node list; else_ : node list }
  | Arbitration of { won : expr; over : node list }
  (* Cells sent as given, bypassing the line's coding (true = high); read
     and compared ([else_] on a difference). *)
  | Raw of { cells : bool list; else_ : node list option }
  (* One symbol of the line's alphabet: sent, the one [into] indexes in
     [syms] (or the only one); read, the first of [syms] that matches,
     its index into [into]; none matches: [else_]. *)
  | Sym of { syms : (level * time) list list; into : expr option; else_ : node list option }
  (* A code violation in these items' bits (a cell pattern in no entry of
     the coding's state, a symbol that matches none within ~tol): [else_] *)
  | Coded of { over : node list; else_ : node list }
  | Feed of { acc : acc; over : node list } (* the items, fed to the accumulator *)
  (* The accumulator's value: sent; read and compared, into [ok] and/or
     [else_] on a difference *)
  | Acc_check of { acc : acc; ok : expr option; else_ : node list option }
  | Park of expr (* constant bits, each driven only until its read (a line we clock: its sample edge) *)
  (* both *)
  | Branch of expr * node list * node list
  (* steps *)
  | Send of line * node list
  | Receive of line * hunt option * node list
  | Drive of pin * level
  | Assign of expr * expr
  | Hold of time
  | Wait of expr * time option * expr option * node list (* condition, timeout, elapsed, timeout steps *)
  | Fail of int
  | Goto of int (* a state of the nearest machine *)
  | Machine of { start : int; states : (int * node list) list; on : (expr * int) list }
  | Pop of channel * expr
  | Push of channel * expr
  (* A timed step with its anchoring: [mark] names its start; [from] the
     anchor its time counts from (a hold's end, a wait's timeout, [at]); [at]
     the window its first bit starts in; [on_edge] a receive's first bit
     starts where the engine sees the condition; [else_]: a receive whose
     first bit the other side starts, when none starts in [at]. *)
  | Timed of { step : node; mark : anchor option; from : anchor option; at : (time * time) option; on_edge : expr option; else_ : node list }
  | Peek of channel * expr * expr (* the word [index] places after the oldest not removed, as [Pop] waits for it *)
  | Commit of channel (* removes the words kept streams read *)
  | Repeat of { count : expr; index : expr option; body : node list } (* body count times, index 0, 1, ... *)
  | Store of table * expr * expr (* table.(index) <- value; past the end: nothing *)

(* Skip bits until the last ones read are [pattern]; not by the [within]th: [else_]. *)
and hunt = { pattern : expr; within : expr option; else_ : node list }

type transaction = { t_name : string; body : node list }
type process = { p_name : string; transactions : transaction list }
type instance = { i_name : string; process : process; pins : (pin * phys) list }

(* [pin] drives what [from] does (inverted if asked) wherever no engine drives [pin]:
   the chip's drive of [from] if an engine can drive it there, else its level. *)
type copy = { pin : phys; from : phys; inverted : bool }
type program = {
  prog_name : string;
  instances : instance list;
  copies : copy list;
}

(* ---------------- Version 2: what a process uses ---------------- *)

let rec expr_ext (x : expr) =
  match x.e with
  | Reg (Shared, n, _) -> [ "shared var " ^ n ]
  | Index (t, i) -> ("table " ^ t.tbl_name) :: expr_ext i
  | Reg _ | Const _ | Is _ | Rises _ | Falls _ -> []
  | Op (_, l) | Concat l -> List.concat_map expr_ext l
  | Mux (s, l) | Shift (s, l) -> List.concat_map expr_ext (s :: l)
  | Select (a, _, _) -> expr_ext a
  | Stable (c, t) -> expr_ext c @ time_ext t
  | Has_data (_, w) | Has_room (_, w) -> expr_ext w

and time_ext = function Cycles _ -> [] | Cycles_of (x, m) -> expr_ext x @ Option.fold ~none:[] ~some:time_ext m

let pin_ext (p : pin) = match p.min_gap with Some _ -> [ "pin ~min_gap " ^ p.pin_name ] | None -> []

let line_ext (l : line) =
  (match l.timing with
  | Clocked { read = Some _; _ } -> [ "Timing.clocked ~read" ]
  | Clocked_by { preload = true; _ } -> [ "Timing.clocked_by ~preload" ]
  | Clocked_by { release_at_edge = true; _ } -> [ "Timing.clocked_by ~release_at_edge" ]
  | Symbols _ -> [ "Timing.pulses symbols (other levels, ~others, ~tol)" ]
  | _ -> [])
  @ (match l.timing with Clocked { sample = Both; _ } | Clocked_by { sample = Both; _ } -> [ "~sample:Both" ] | _ -> [])
  @ (match l.coding with Cells _ -> [ "Coding.cells" ] | _ -> [])
  @ (if l.inverted then [ "line ~inverted" ] else [])
  @ (match l.de with Some _ -> [ "line ~de" ] | None -> [])
  @ List.concat_map pin_ext (Option.to_list l.tx @ Option.to_list l.rx)

let rec node_ext (n : node) =
  let l = List.concat_map node_ext in
  let o = Option.fold ~none:[] ~some:l in
  let ex = Option.fold ~none:[] ~some:expr_ext in
  match n with
  | Field { x; bits; into; order } -> (match order with Some _ -> [ "field ~order" ] | None -> []) @ expr_ext x @ ex bits @ ex into
  | Expect (c, el) -> expr_ext c @ l el
  | Reserved c | Skip c -> expr_ext c
  | Stream { words; until; count; else_; keep; _ } -> (if keep then [ "stream ~keep" ] else []) @ ex words @ ex until @ ex count @ o else_
  | Crc { ok; over; _ } -> ex ok @ l over
  | Stuffed { value; over; else_; _ } -> ex value @ l over @ o else_
  | Chars { ok; over; else_; data; _ } -> (if data <> 8 then [ "chars ~data" ] else []) @ ex ok @ l over @ o else_
  | By_receiver o' -> l o'
  | Monitored { over; else_ } -> l over @ l else_
  | Arbitration { won; over } -> expr_ext won @ l over
  | Raw { else_; _ } -> "cells" :: o else_
  | Sym { into; else_; _ } -> "sym" :: (ex into @ o else_)
  | Coded { over; else_ } -> "coded" :: (l over @ l else_)
  | Feed { over; _ } -> "feed" :: l over
  | Acc_check { ok; else_; _ } -> "checksum" :: (ex ok @ o else_)
  | Park c -> "park" :: expr_ext c
  | Branch (c, a, b) -> expr_ext c @ l a @ l b
  | Send (ln, f) -> line_ext ln @ l f
  | Receive (ln, h, f) -> line_ext ln @ l f @ (match h with Some { pattern; within; else_ } -> expr_ext pattern @ ex within @ l else_ | None -> [])
  | Drive (p, _) -> pin_ext p
  | Assign (d, x) -> expr_ext d @ expr_ext x
  | Hold t -> time_ext t
  | Wait (c, t, el, s) -> expr_ext c @ Option.fold ~none:[] ~some:time_ext t @ ex el @ l s
  | Fail _ | Goto _ -> []
  | Machine { states; on; _ } -> List.concat_map (fun (c, _) -> expr_ext c) on @ List.concat_map (fun (_, b) -> l b) states
  | Pop (_, d) -> expr_ext d
  | Push (_, x) -> expr_ext x
  | Timed { step; mark; from; at; on_edge; else_ } ->
      (match mark with Some _ -> [ "~mark" ] | None -> [])
      @ (match from with Some _ -> [ "~from" ] | None -> [])
      @ (match at with Some _ -> [ "~at" ] | None -> [])
      @ (match on_edge with Some c -> "~on_edge" :: expr_ext c | None -> [])
      @ node_ext step @ l else_
  | Peek (_, d, i) -> ("peek" :: expr_ext d) @ expr_ext i
  | Commit _ -> [ "commit" ]
  | Repeat { count; index; body } -> ("repeat" :: expr_ext count) @ ex index @ l body
  | Store (t, i, v) -> ("table store " ^ t.tbl_name) :: (expr_ext i @ expr_ext v)

(* The version 2 constructs a process uses (each once), for a backend that
   does not lower them yet: an empty list is a version 1 process. *)
let extensions (p : process) =
  List.sort_uniq compare (List.concat_map (fun t -> List.concat_map node_ext t.body) p.transactions)
