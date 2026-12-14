(* The IR that [Proto] builds. Plain data: backends (IR -> Hardcaml reference
   circuit, IR -> engine microcode) consume it. *)

type pin_kind = Input | Output | Open_drain | Inout
type pin = { pin_name : string; kind : pin_kind }
type level = Low | High | Released
type phys = Ui of int | Uo of int | Uio of int (* Tiny Tapeout pin banks *)
type channel = { chan_name : string; chan_width : int; to_host : bool }
type reg = Param | Result | Var

type time = Ns of int | Cycles of int | Bit_times of int | Cycles_of of expr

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
  | Stable of expr * time
  | Has_data of channel
  (* program level only: pin sharing *)
  | Drive_value of string
  | Drive_enable of string
  | Pin_in of phys

type bit_order = Msb_first | Lsb_first
type byte_order = Big_endian | Little_endian
type coding = Nrz | Nrzi | Manchester
type sample = Middle | Clock_rise | Clock_fall
type parity = Even | Odd
type on_loss = Stop | Listen
type start = Falling_edge | Rising_edge | Immediately | After of expr

type attrs = {
  bit_order : bit_order option;
  byte_order : byte_order option;
  coding : coding option;
  sample : sample option;
}


(* Frame items and steps share one type so [branch] and [choose] serve both. *)
type 'e timing =
  | Bit_period of time
  | Bit_timing of { quantum : time; segments : int * int * int * int; sjw : int }
  | Clocked of {
      clock : pin;
      period : time option;
      low : time;
      high : time;
      setup : time;
      hold : time;
      stretch : (time * 'e node list) option;
    }
  | Clocked_by of pin

and 'e line = { tx : pin option; rx : pin option; start : start; line_attrs : attrs; timing : 'e timing }

and 'e node =
  (* items *)
  | Field of { x : expr; attrs : attrs; bytes : expr option; max_bytes : int option; else_ : 'e node list option }
  | Reserved of expr
  | Frame of attrs * 'e node list
  | Parity of { kind : parity; ok : expr option; over : 'e node list }
  | Crc of { width : int; poly : int; init : int; xor_out : int; attrs : attrs; ok : expr option; over : 'e node list }
  | Stuffed of { after : int; over : 'e node list; else_ : 'e node list }
  | By_receiver of 'e node
  | Monitored of { on_loss : on_loss; over : 'e node list; else_ : 'e node list }
  | Skip of int
  | Stream of {
      ch : channel;
      attrs : attrs;
      bytes : expr option;
      max_bytes : int;
      until : expr option;
      count : expr option;
      else_ : 'e node list;
    }
  (* both *)
  | Branch of expr * 'e node list * 'e node list
  | Choose of expr * (expr * 'e node list) list * 'e node list
  (* steps *)
  | Send of 'e line * 'e node list
  | Receive of 'e line * 'e node list * 'e node list option
  | Drive of pin * level
  | Assign of expr * expr
  | Hold of time
  | Wait of expr * time option * 'e node list
  | Check of expr * 'e node list
  | Fail of 'e
  | While of expr * 'e node list
  | Forever of 'e node list
  | Catch of 'e node list * ('e -> 'e node list)
  | Seq of 'e node list
  | Pop of channel * expr
  | Push of channel * expr

type 'e transaction = { t_name : string; body : 'e node list }
type 'e process = { p_name : string; transactions : 'e transaction list }
type instance = Instance : { i_name : string; process : 'e process; pins : (pin * phys) list } -> instance
type resolved = { value : expr; enable : expr; conflict : expr }
type program = { prog_name : string; instances : instance list; shares : (phys * resolved) list }
