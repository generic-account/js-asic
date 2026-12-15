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
type on_loss = Stop | Listen
type attrs = { bit_order : bit_order option; byte_order : byte_order option; coding : coding option }
type length = Bytes of expr | Until of expr

(* Frame items and steps share one type, so [branch], [fail] and [goto] serve both. *)
type +'e line = {
  tx : pin option;
  rx : pin option;
  line_attrs : attrs;
  timing : line_timing;
  stretch : (time * 'e node list) option; (* Clocked with an open-drain clock *)
}

and +'e node =
  (* items *)
  | Field : { x : expr; bytes : expr option } -> 'e node
  | Expect : expr * 'e node list -> 'e node
  | Reserved : expr -> 'e node
  | Hunt : expr -> 'e node
  | Frame : attrs * 'e node list -> 'e node
  | Crc : {
      width : int;
      poly : int;
      init : int;
      xor_out : int;
      attrs : attrs;
      ok : expr;
      over : 'e node list;
    }
      -> 'e node
  | Stuffed : { after : int; over : 'e node list; else_ : 'e node list } -> 'e node
  | By_receiver : 'e node list -> 'e node
  | Monitored : { on_loss : on_loss; over : 'e node list; else_ : 'e node list } -> 'e node
  | Skip : int -> 'e node
  | Stream : {
      ch : channel;
      length : length;
      max_bytes : int;
      count : expr option;
      else_ : 'e node list;
    }
      -> 'e node
  (* both *)
  | Branch : expr * 'e node list * 'e node list -> 'e node
  | Fail : 'e -> 'e node
  | Goto : int -> 'e node (* a state of the nearest machine *)
  | Goto_pending : Obj.t -> 'e node (* before its machine numbers it *)
  (* steps *)
  | Send : 'e line * 'e node list -> 'e node
  | Receive : 'e line * 'e node list -> 'e node
  | Drive : pin * level -> 'e node
  | Assign : expr * expr -> 'e node
  | Hold : time -> 'e node
  | Wait : expr * time option * 'e node list -> 'e node
  | Stay : 'e node
  | Machine : { states : 'e node list list; on : (expr * int) list } -> 'e node (* starts in state 0 *)
  | Catch : 'a node list * ('a -> 'e node list) -> 'e node
  | Seq : 'e node list -> 'e node
  | Pop : channel * expr -> 'e node
  | Push : channel * expr -> 'e node

type +'e transaction = { t_name : string; body : 'e node list }
type +'e process = { p_name : string; transactions : 'e transaction list }
type instance = Instance : { i_name : string; process : 'e process; pins : (pin * phys) list } -> instance
type resolved = { value : expr; enable : expr; conflict : expr }
type program = { prog_name : string; instances : instance list; shares : (phys * resolved) list }
