(* The DSL core (study, docs/studies/dsl-core.md): 15 statements over
   16-bit words, co-designed with the barrel machine so that each
   statement lowers to a fixed ISA A op pattern (lower.ml). Everything
   protocol-shaped (frames, fields, CRCs, stuffing, chars, ACK slots,
   arbitration, anchors, timeouts, stable, hunt, streams) is OCaml
   library code (lib.ml) that builds these statements.

   ==== Semantics (the reference; target-independent) ====

   Time is in 60 MHz cycles. A thread's statements take ZERO logical
   time, except the blocking ones (Put on a full port, Get, Wait, Pop on
   an empty / Push on a full channel, Config on a busy port), which end
   at the cycle of the event they wait for. The thread's logical time
   [now] is the cycle at which its last blocking statement ended (the
   transaction's start at first).

   Pins change only through ports. A port is a queue of items on one pin
   (or a lanes group) under its line coder (Config). An item has a start
   and an end; its bits (or segment level) are placed by the coder from
   its start. Each item starts:
   - [Queue]: at the end of the item before it, if that one has not
     ended when this one is put (the grid continues); if it has ended
     the port went idle at its end (an underrun unless that item had
     [last]): the item starts as an idle one does;
   - on an idle port: at [now] (window: [now, +inf), the target's
     latency; the certifying validator checks a refinement, certify.md
     section 2), or exactly at time t with [At t], or at the coder's
     start event ([start_on] edge, [hunt] pattern) after [now];
   - a Word ends after its n bits (+ stuff bits the coder inserts), a
     repeating Word ([rep]) never, until Abort or the coder's end
     condition ([until]); a Seg after its length.
   The port holds one item running and one queued: a Put when both are
   taken blocks until the running one ends. A read Word's value (the
   bits read at the coder's read points) is the port's result, taken by
   Get in order; a result not taken before the next one is deposited is
   an overrun (port flag over, the new one dropped). Port flags (under,
   over, mis = readback / code / stuff error, lost = arbitration lost,
   ended = the coder's [until] ended a word) are events.

   Conditions are the chip's condition unit entries (Cond): 2 sources
   and their previous values through a LUT, a filter of n cycles, and a
   mode (plain, held for t, count, count to n), each a 0/1 level; [Fired]
   is its rise (sticky until Abort or Stamp take it), with its exact
   cycle ([Stamp]). Every time value is a Stamp plus constants: a rise's
   is exact; [`Now] is some cycle >= now (a window), exact for what is
   timed from it (At).

   Wait blocks until one of its events holds; [deadline] (an exact time,
   or [Within d]: window [now + d, +inf)) ends it on the timeout path.
   On arms preemption entries (at most 4; On [] disarms all): when an
   armed entry's event happens, the entry disarms, the statement
   running is cut off at that cycle (items already put stay queued
   unless the handler Aborts them) and control goes to its label. A
   state machine with ~on is a library pattern: each handler re-arms.

   The only loops are Goto (each must pass a blocking statement); there
   is no other control. A transaction ends at End (Done or Fail e).

   ==== Target (barrel, lower.ml / ctime.ml) ====

   The target's only job beyond 1:1 lowering is to show that the real
   machine's latency fits every slack the semantics leaves: each Put
   reaches its port before the item before ends (less 2 cycles), each
   Get before the next deposit, each [At] 5 cycles ahead. That is a
   schedule check over the port timelines (ctime.ml), not a model of the
   language. *)

type level = Low | High | Released
type edge = Rise | Fall | Both

(* [`Soft]: a 1-bit var the condition unit also sees (a soft flag: Set
   lowers to SFLG), so [stable] / ~on over a var are conditions too *)
type reg = { r_name : string; r_id : int; r_width : int (* 1..16 *); r_kind : [ `Var | `Param | `Result | `Soft of int ] }
type chan = { c_name : string; c_id : int; to_host : bool; depth : int (* words of 16 bits *) }
type pin = { p_name : string; p_id : int }
type table = { t_name : string; t_id : int; t_len : int; t_init : int array option (* constant *) }

(* Expressions: 16-bit words, the ALU's ops (Bisa section 3). *)
type src = Spin of pin | Sentry of int (* another entry's out *) | Sflag of int (* soft flag *)

type cmode = Plain | Held of int (* cycles *) | Count | Count_to of int

type cond = { k : int; a : src; b : src; lut : int (* 16 bits over b' b a' a *); filter : int; mode : cmode }

type event =
  | Fired of cond (* its rise *)
  | Level of cond (* it is high *)
  | Taken of pin (* the port took the queued item *)
  | Result of pin (* the port holds a result *)
  | Flag of pin (* a sticky port flag is set (cleared by Abort) *)
  | Data of chan
  | Room of chan

type expr =
  | K of int
  | R of reg
  | Op of op2 * expr * expr
  | Ext of expr * int * int (* value, lsb, length *)
  | Par of expr (* xor of the bits *)
  | Rev of expr * int (* the low n bits reversed *)
  | Idx of table * expr
  | Pin of pin (* its synchronised level *)
  | Ev of event (* an event's level now (a port's Flag: a sticky flag is set) *)

and op2 = Add | Sub | And | Or | Xor | Andn | Shl | Shr | Eq | Ne | Ltu | Geu

(* ---- the line coder: a port's configuration (tport mode, a, b, ext) ---- *)

type timing =
  | Rate of { a : expr; b : expr } (* a bit: change, read a later, next change b later; a run-time a or b reads a reg *)
  | Clock_in of { clock : pin; sample : edge; hold : int; min_period : int (* the other side's promise *) }
  | Clock_out of { clock : pin; a : int; b : int; cpol : bool; cpha : bool; od_clock : bool; pause : int option (* None: exact; Some m: an item up to m late pauses the clock *) }

type code =
  | Nrz
  | Manchester
  | Table of string (* a line-code table (Tport.Code / r4-linecode): the name of its constant *)

type coder = {
  timing : timing;
  code : code;
  od : bool; (* open drain *)
  idle : level; (* the pin between items *)
  msb : bool; (* words go MSB first (W reverses them) *)
  start_on : edge option; (* read words from idle start at this edge of the pin (tport es) *)
  resync : int option; (* edges re-time bits by at most this (tport rsy; CAN's SJW) *)
  hunt : bool; (* a read word from idle first hunts its own value (tport hs) *)
  read_from : pin option; (* reads sample this pin (tport rnet) *)
  stuff : (int * bool) option; (* hardware stuffing: after k ones (false) or k equal bits (true); r4-usbfs F2 *)
  until : int option; (* a read word ends when cond entry k is high (r4-usbfs lend, F2) *)
}

(* ---- port items ---- *)

type item =
  | Word of {
      v : expr; (* the bits sent; for a hunting read word, the pattern *)
      n : expr; (* 1..16 bits: a constant, or a reg read as the item is put (OUT nr) *)
      drive : bool; (* this side drives the bits *)
      read : bool; (* the bits read are a result *)
      check : [ `No | `Mon | `Arb ]; (* readback: mis on a difference; arb: a 1 read as 0 is lost *)
      rep : bool; (* repeats until something is queued (stream reads) *)
      last : bool; (* the port may go idle after it (no underrun) *)
    }
  | Seg of { level : level; len : expr (* cycles *) }

(* ---- time ---- *)

type time =
  | At_t of reg (* an exact cycle (16-bit, mod 2^16) held in a reg *)
  | Within of int (* window [now + d, +inf) *)

type label = string

type stmt =
  | Set of reg * expr (* 1 *)
  | Store of table * expr * expr (* 2 *)
  | Crc of reg * crc * expr * int (* 3: state := crc step over the low n bits of e *)
  | If of expr * stmt list * stmt list (* 4 *)
  | Goto of label (* 5 *)
  | Config of pin * coder (* 6: blocks while the port is busy *)
  | Put of pin * item * reg option (* 7: Some t: starts exactly at the cycle in t *)
  | Get of pin * reg * int (* 8: the oldest result, a read word of n bits *)
  | Abort of [ `Port of pin | `Cond of cond ] (* 9: a port: drops the running and queued items, a held result and its flags; a cond: clears its Fired *)
  | Wait of (event * label option) list * (time * label) option (* 10: the first event's label (None: go on); the timeout's ("": go on) *)
  | On of (event * label) list (* 11: arm (replacing the armed set); [] disarms *)
  | Push of chan * expr (* 12: blocks while full *)
  | Pop of chan * reg (* 13: blocks while empty *)
  | Stamp of reg * [ `Rise of cond | `Now ] (* 14: an entry's last rise, exactly (blocks until Fired; takes it); or a cycle >= now (window), exact for what is timed from it *)
  | End of int option (* Done / Fail e *)

and crc = { width : int; poly : int; lsb : bool }

type block = { name : label; body : stmt list }
type transaction = { tr_name : string; blocks : block list (* the first is the entry *) }

type process = {
  pr_name : string;
  regs : reg list;
  chans : chan list;
  pins : (pin * [ `In | `Out | `Od | `Io ] * int (* chip port *)) list;
  conds : cond list; (* configured at load (image), like the program *)
  tables : table list;
  transactions : transaction list;
}

let count_stmts p =
  let rec n = function
    | If (_, a, b) -> 1 + ns a + ns b
    | _ -> 1
  and ns l = List.fold_left (fun s x -> s + n x) 0 l in
  List.fold_left (fun s t -> List.fold_left (fun s b -> s + ns b.body) s t.blocks) 0 p.transactions
