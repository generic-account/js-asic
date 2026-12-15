(* The IR that [Proto] builds. Plain data: backends (IR -> Hardcaml reference
   circuit, IR -> engine microcode) consume it. *)

type pin_kind = Input | Output | Open_drain | Inout
type pin = { pin_name : string; kind : pin_kind }
type level = Low | High | Released
type phys = Ui of int | Uo of int | Uio of int (* Tiny Tapeout pin banks *)
type channel = { chan_name : string; chan_width : int; to_host : bool }
type reg = Param | Result | Var

type time = Ns of int | Cycles of int | Bit_times of line_timing * int | Cycles_of of expr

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
  | Drive_value of string
  | Drive_enable of string
  | Pin_in of phys

(* The bit clock of a line. *)
and line_timing =
  | Period of time
  | Quanta of { quantum : time; segments : int * int * int * int; sjw : int }
  | Clocked of { clock : pin; t_low : time; t_high : time; t_setup : time; t_hold : time }
  | Clocked_by of pin * edge

and edge = Rise | Fall

type bit_order = Msb_first | Lsb_first
type byte_order = Big_endian | Little_endian
type coding = Nrz | Nrzi | Manchester
type length = Bytes of expr | Until of expr

(* Frame items and steps share one type, so [branch], [fail] and [goto] serve both. *)
type +'e line = {
  tx : pin option;
  rx : pin option;
  bit_order : bit_order;
  byte_order : byte_order;
  coding : coding;
  timing : line_timing;
  stretch : (time * 'e node list) option; (* Clocked with an open-drain clock *)
}

and +'e node =
  (* items *)
  | Field of { x : expr; bytes : expr option }
  | Expect of expr * 'e node list
  | Reserved of expr
  | Hunt of expr
  | Crc of { width : int; poly : int; init : int; xor_out : int; bit_order : bit_order option; ok : expr; over : 'e node list }
  | Stuffed of { after : int; over : 'e node list; else_ : 'e node list }
  | By_receiver of 'e node list
  | Monitored of { over : 'e node list; else_ : 'e node list }
  | Arbitration of { over : 'e node list; else_ : 'e node list }
  | Skip of int
  | Stream of { ch : channel; length : length; max_bytes : int; count : expr option; else_ : 'e node list }
  (* both *)
  | Branch of expr * 'e node list * 'e node list
  | Fail of 'e
  | Goto of int (* a state of the nearest machine *)
  | Goto_pending of Obj.t (* before its machine numbers it *)
  (* steps *)
  | Send of 'e line * 'e node list
  | Receive of 'e line * 'e node list
  | Drive of pin * level
  | Assign of expr * expr
  | Hold of time
  | Wait of expr * time option * 'e node list
  | Stay
  | Machine of { states : 'e node list list; on : (expr * int) list } (* starts in state 0 *)
  | Seq of 'e node list
  | Pop of channel * expr
  | Push of channel * expr

type +'e transaction = { t_name : string; body : 'e node list }
type +'e process = { p_name : string; transactions : 'e transaction list }
type instance = Instance : { i_name : string; process : 'e process; pins : (pin * phys) list } -> instance
type resolved = { value : expr; enable : expr; conflict : expr }
type program = { prog_name : string; instances : instance list; shares : (phys * resolved) list }
