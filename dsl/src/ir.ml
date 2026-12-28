(* The IR that [Proto] builds: plain data, for the backends (IR -> Hardcaml
   reference circuit, IR -> engine microcode). Times are in 60 MHz cycles;
   errors and machine states are numbers (their constructor's index).
   Interface version [version] (docs/flow.md): bump it with any change a
   backend must follow (a node, a field, a meaning). *)

let version = 1

type pin_kind = Input | Output | Open_drain | Inout | Lanes of pin list (* first wire first *)
and pin = { pin_name : string; pin_id : int; kind : pin_kind }
type level = Low | High | Released
type phys = Ui of int | Uo of int | Uio of int (* Tiny Tapeout pin banks *)
type channel = { chan_name : string; chan_id : int; chan_width : int; chan_depth : int (* words *); to_host : bool }
type reg = Param | Result | Var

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

type edge = Rise | Fall

(* The bit clock of a line. *)
type line_timing =
  | Period of { bit : time; sample : time option; resync : time option (* CAN's, by at most this *) }
  | Clocked of { clock : pin; sample : edge; idle : level; t_low : time; t_high : time; t_hold : time }
  | Clocked_by of { clock : pin; sample : edge; t_hold : time; min_period : time }
  | Pulses of { zero : (level * time) list; one : (level * time) list; read : time option }

type bit_order = Msb_first | Lsb_first
type coding = Nrz | Nrzi | Manchester
type line = { tx : pin option; rx : pin option; idle : level; bit_order : bit_order; coding : coding; timing : line_timing }

(* Where a Period line reads its bit, [p] cycles long, with no ~sample:
   half way, Manchester 3/4 (in its second half). The one definition:
   the checker, the interpreter, the compiler and the spec layer read it. *)
let read_point coding p = if coding = Manchester then p * 3 / 4 else p / 2

(* Frame items and steps share one type, so [branch] serves both. *)
type node =
  (* items *)
  | Field of { x : expr; bits : expr option; into : expr option }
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
    }
  (* CRC sees data before stuffing, character framing and line coding. *)
  | Crc of { width : int; poly : int; init : int; xor_out : int; ok : expr option; over : node list }
  | Stuffed of { after : int; value : expr option; over : node list; else_ : node list option }
  | Chars of { parity : [ `Even | `Odd ] option; stop : int; ok : expr option; over : node list; else_ : node list option }
  | By_receiver of node list
  | Monitored of { over : node list; else_ : node list }
  | Arbitration of { won : expr; over : node list }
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

(* Skip bits until the last ones read are [pattern]; not by the [within]th: [else_]. *)
and hunt = { pattern : expr; within : expr option; else_ : node list }

type transaction = { t_name : string; body : node list }
type process = { p_name : string; transactions : transaction list }
type instance = { i_name : string; process : process; pins : (pin * phys) list; on : string option (* the engine class asked for *) }

(* [pin] drives what [from] does (inverted if asked) wherever no engine drives [pin]:
   the chip's drive of [from] if an engine can drive it there, else its level. *)
type copy = { pin : phys; from : phys; inverted : bool }
type program = {
  prog_name : string;
  instances : instance list;
  copies : copy list;
  engines : Chip.chip;
  placed : (string * string) list; (* each instance's name, and the class of the engine it runs on *)
}
