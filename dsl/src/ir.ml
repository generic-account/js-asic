(* The IR that [Proto] builds: plain data, for the backends (IR -> Hardcaml
   reference circuit, IR -> engine microcode). Times are in 60 MHz cycles;
   errors and machine states are numbers (their constructor's index). *)

type pin_kind = Input | Output | Open_drain | Inout
type pin = { pin_name : string; pin_id : int; kind : pin_kind }
type level = Low | High | Released
type phys = Ui of int | Uo of int | Uio of int (* Tiny Tapeout pin banks *)
type channel = { chan_name : string; chan_id : int; chan_width : int; to_host : bool }
type reg = Param | Result | Var

type time = Cycles of int | Cycles_of of expr

and expr = { e : expr_node; width : int }

and expr_node =
  | Reg of reg * string * int (* kind, name, unique id *)
  | Const of string (* binary, MSB first *)
  | Op of string * expr list (* a Hardcaml primitive: "&:", "+:", "==:", ... *)
  | Mux of expr * expr list
  | Select of expr * int * int
  | Concat of expr list (* MSB first *)
  | Is of pin * level
  | Rises of pin
  | Falls of pin
  | Stable of expr * time (* has held for the last [time], continuously *)
  | Has_data of channel
  (* program level only: pin sharing *)
  | Drive_value of int (* of the driver: its index in [program.instances] *)
  | Drive_enable of int
  | Pin_in of phys

type edge = Rise | Fall

(* The bit clock of a line. *)
type line_timing =
  | Period of time
  | Quanta of { quantum : time; before : int; after : int; sjw : int } (* 1 sync quantum, then before, sample, after *)
  | Clocked of { clock : pin; t_low : time; t_high : time; t_hold : time }
  | Clocked_by of { clock : pin; sample : edge; t_hold : time }

type bit_order = Msb_first | Lsb_first
type byte_order = Big_endian | Little_endian
type coding = Nrz | Manchester
type line = { tx : pin option; rx : pin option; bit_order : bit_order; byte_order : byte_order; coding : coding; timing : line_timing }

(* Frame items and steps share one type, so [branch] serves both. *)
type node =
  (* items *)
  | Field of { x : expr; bytes : expr option }
  | Expect of expr * node list
  | Reserved of expr
  | Skip of int
  | Stream of { ch : channel; bytes : expr }
  | Stream_until of { ch : channel; until : expr; max_bytes : int; count : expr; else_ : node list }
  | Crc of { width : int; poly : int; init : int; xor_out : int; ok : expr option; over : node list }
  | Stuffed of { after : int; over : node list; else_ : node list }
  | By_receiver of node list
  | Monitored of { over : node list; else_ : node list }
  | Arbitration of { won : expr; over : node list }
  (* both *)
  | Branch of expr * node list * node list
  (* steps *)
  | Send of line * node list
  | Receive of line * expr option * node list (* the optional hunt pattern *)
  | Drive of pin * level
  | Assign of expr * expr
  | Hold of time
  | Wait of expr * time option * node list
  | Stay
  | Fail of int
  | Goto of int (* a state of the nearest machine *)
  | Machine of { start : int; states : (int * node list) list; on : (expr * int) list }
  | Pop of channel * expr
  | Push of channel * expr

type transaction = { t_name : string; body : node list }
type process = { p_name : string; transactions : transaction list }
type instance = { i_name : string; process : process; pins : (pin * phys) list }
type resolved = { value : expr; enable : expr }
type program = { prog_name : string; instances : instance list; shares : (phys * resolved) list }
