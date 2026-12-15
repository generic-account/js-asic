(** Protocol descriptions, v5. Start a file with [open Protodsl.Proto].

    {b Declare, then use.} Everything with a name is a top-level [let%kind]:
    {v
      let%pin sda = open_drain                 (* input | output | open_drain | inout *)
      let%param device = bits 7                (* host -> chip, read-only here *)
      let%result value = bits 8                (* chip -> host, the transaction's answer *)
      let%var rx_byte = bits 8 and n = bits 4  (* a register; keeps its value until assigned *)
      let%from_host tx_data = bits 8           (* host FIFOs *)
      let%to_host rx_data = bits 9
      let%fields can = { id = bits 11; dlc = bits 4 }  (* a record of widths; then: *)
      let%var rx = can                         (* rx.id, rx.dlc are vars *)
      let%transaction read = [ <steps> ]       (* the host starts it *)
      let%process controller = [ read; write ] (* one engine; one transaction at a time *)
      let%program board = chip [ place controller [ sda => uio 0; scl => uio 1 ] ]
    v}

    {b Expressions} are Hardcaml's: this module includes [Hardcaml.Comb.S]
    ([==:], [+:], [@:], [mux2], [of_int ~width], [.:[hi, lo]], ...) with
    Hardcaml's meaning, built by [Comb.Make] over our IR.

    {b Steps} take time and run in order; an assignment is visible to the
    next step. Control flow is [branch], [machine] / [goto] (the only way to
    loop), and [catch] / [fail] for errors.

    {b Errors} are any OCaml type: [type rx_error = Parity | Framing].
    Each [catch] handles the error type of the steps inside it.

    {b Build errors.} Mistakes OCaml's types cannot see raise
    [Invalid_argument] when the declaration is built, which [dune build]
    runs: e.g. a param in a received frame, two programs driving a pin
    without [~share], a width mismatch. *)

(** {1 Expressions} *)

type t = Ir.expr

include Hardcaml.Comb.S with type t := t

type 'a shape
(** What a declaration's width looks like: [bits n], or a [let%fields] record. *)

val bits : int -> t shape

(** {1 Time} *)

type time

val ns : int -> time
val us : int -> time
val ms : int -> time
val cycles : int -> time (** 60 MHz engine cycles *)

val cycles_of : t -> time (** a run-time length, e.g. a baud divisor *)

(** {1 Pins and levels} A pin's type lists what it can do. *)

type +'can pin
type 'can pin_kind

val input : [ `Read ] pin_kind
val output : [ `Low | `High ] pin_kind
val open_drain : [ `Read | `Low | `Released ] pin_kind
val inout : [ `Read | `Low | `High | `Released ] pin_kind

type +'can level

val low : [> `Low ] level
val high : [> `High ] level
val released : [> `Released ] level

(** {1 Conditions} 1-bit expressions; combine with [&:], [|:], [~:]. *)

val is : [> `Read ] pin -> [< `Low | `High ] level -> t
val rises : [> `Read ] pin -> t
val falls : [> `Read ] pin -> t

val stable : t -> for_:time -> t
(** Has held without a break for the last [for_]. *)

(** {1 Host FIFOs} *)

type +'dir channel

val has_data : [ `From_host ] channel -> t

(** {1 Lines} Pins, a bit clock, and the bit order, byte order and coding
    of every frame sent on it (default MSB first, big-endian, NRZ).
    [byte_order] orders the bytes of a field wider than 8 bits; [bit_order]
    the bits inside each byte, or of the whole field if it is not whole
    bytes. The idle (recessive) level is 1. *)

type bit_order = Ir.bit_order = Msb_first | Lsb_first
type byte_order = Ir.byte_order = Big_endian | Little_endian
type coding = Ir.coding = Nrz | Nrzi | Manchester (** IEEE 802.3: 1 = low-to-high *)

type edge = Ir.edge = Rise | Fall

type (+'k, +'s, +'e) node
(** A frame item (['k = [`Item]]) or a step (['k = [`Step]]), in a machine
    whose states are ['s], that can fail with ['e]. *)

type ('s, 'e) item = ([ `Item ], 's, 'e) node
type ('s, 'e) step = ([ `Step ], 's, 'e) node
type timing

module Timing : sig
  val period : time -> timing
  (** A free-running bit clock (UART, Manchester). A [receive] starts at
      once and reads each bit in its middle. *)

  val quanta : quantum:time -> segments:int * int * int * int -> sjw:int -> timing
  (** CAN: [(sync, prop, phase1, phase2)] quanta per bit, read at the end of
      phase1. A [receive] hard-syncs to the moment it starts, then resyncs
      by up to [sjw] quanta on recessive-to-dominant edges. *)

  val clocked : t_low:time -> t_high:time -> t_setup:time -> t_hold:time -> [> `Low ] pin -> timing
  (** We drive this clock (datasheet names). Each bit: clock low for
      [t_low]; our data changes [t_hold] after the fall and is stable
      [t_setup] before the rise; then high for [t_high]. We read the other
      side's bits on the rise. A frame ends with the clock low. *)

  val clocked_by : sample:edge -> [> `Read ] pin -> timing
  (** Someone else drives this clock (we are a target): we read at the
      [sample] edge and change our data at the other one. *)
end

type +'e line

val line :
  ?tx:[> `Low ] pin -> ?rx:[> `Read ] pin -> ?bit_order:bit_order -> ?byte_order:byte_order -> ?coding:coding ->
  ?stretch:time -> ?else_:('s, 'e) step list -> timing -> 'e line
(** [~stretch:limit ~else_:steps], for [Timing.clocked] with an open-drain
    clock: a target may hold the clock low; after [limit], run [steps]. *)

val bit_times : 'e line -> int -> time (** bit periods of this line *)

(** {1 Frame items}

    A frame lists every bit of a transfer, whoever drives it. [send] runs
    it as the transmitter, [receive] as the receiver. Items belong to the
    transmitter unless inside [by_receiver]. The side that READS an item
    stores it, checks it or ignores it, by its word:

    - [field x]: data. Sent from [x]; read into the var [x] (a param or an
      expression cannot be read: build error; a constant is not data: use
      [expect] or [reserved]).
    - [expect c ~else_]: a fixed value. Sent as [c]; read and compared, and
      [else_] runs on a difference.
    - [reserved c]: a fixed value. Sent as [c]; read and ignored.

    Steps in an item's [~else_] run between two bits; unless they [fail]
    or [goto], the frame then goes on. *)

val field : ?bytes:t -> t -> ('s, 'e) item
(** With [~bytes:n], only the first n bytes (in byte order) go on the
    wire; a reader zeroes the rest. *)

val expect : else_:('s, 'e) step list -> t -> ('s, 'e) item
val reserved : t -> ('s, 'e) item

val hunt : t -> ('s, 'e) item
(** Only first in a frame. The reader skips bits until the last ones read
    equal this constant (in the line's bit and byte order), e.g.
    Ethernet's preamble and SFD. The sender sends it. *)

val frame : ?bit_order:bit_order -> ?byte_order:byte_order -> ?coding:coding -> ('s, 'e) item list -> ('s, 'e) item
(** A group of items, to give them attributes. *)

val skip : int -> ('s, 'e) item
(** Bit periods where nobody drives or reads (a bus turnaround). *)

type length = Bytes of t | Until of t

val stream :
  ?count:t -> ?else_:('s, 'e) step list -> max_bytes:int -> _ channel -> length -> ('s, 'e) item
(** Bytes straight from / to a host FIFO of bytes: the sender pops a
    [from_host] FIFO, the reader pushes a [to_host] one. The reader stores
    the number of bytes into the var [count] and runs [else_] if more than
    [max_bytes] arrive. *)

type parity = Even | Odd

val parity : ok:t -> parity -> ('s, 'e) item list -> ('s, 'e) item
(** The items, then their parity bit. The reader stores whether it matched
    into the 1-bit var [ok], the sender stores 1; test it with [branch]. *)

val crc :
  ?bit_order:bit_order -> ?init:int -> ?xor_out:int -> ok:t -> width:int -> poly:int -> ('s, 'e) item list ->
  ('s, 'e) item
(** The items, then their CRC, like [parity]. The register shifts the
    items' bits in wire order (MSB of [poly] = x^(width-1)); [bit_order] is
    the order of the CRC's own bits. If the items end in a
    [stream (Until _)], the reader takes the last [width] bits as the CRC. *)

val stuffed : after:int -> else_:('s, 'e) step list -> ('s, 'e) item list -> ('s, 'e) item
(** A complement bit after [after] equal bits; the reader drops it and
    runs [else_] on [after + 1] equal bits. *)

val by_receiver : ('s, 'e) item list -> ('s, 'e) item
(** Driven by the receiver (an ACK slot): the transmitter releases and
    reads. Not covered by [monitored]. *)

type on_loss = Ir.on_loss = Stop | Listen

val monitored : ?on_loss:on_loss -> else_:('s, 'e) step list -> ('s, 'e) item list -> ('s, 'e) item
(** The transmitter reads back every bit it drives here and runs [else_]
    on a difference (the innermost [monitored] wins). [Stop]: at once.
    [Listen]: stop driving, read the rest of the frame as a receiver
    would, then run [else_]. *)

(** {1 Items and steps} *)

val branch : ?else_:('k, 's, 'e) node list -> t -> ('k, 's, 'e) node list -> ('k, 's, 'e) node
(** [branch c [..] ~else_:[..]]. In a frame, [c] may test fields read
    earlier in that frame. *)

val fail : 'e -> ('k, 's, 'e) node
(** Leave the nearest [catch] with this error. Outside every [catch]: end
    the transaction and report the error to the host. *)

val goto : 's -> ('k, 's, 'e) node (** go to a state of the enclosing [machine] *)

(** {1 Steps} *)

val send : 'e line -> ('s, 'e) item list -> ('s, 'e) step
val receive : 'e line -> ('s, 'e) item list -> ('s, 'e) step (** starts now *)

val drive : 'l pin -> 'l level -> ('s, 'e) step

val ( := ) : t -> t -> ('s, 'e) step
(** Into a var, a result, or a concatenation of them; the next step sees it. *)

val hold : time -> ('s, 'e) step (** exactly this long *)

val wait : ?timeout:time -> ?else_:('s, 'e) step list -> t -> ('s, 'e) step
(** Until the condition holds; after [timeout], run [else_] instead. *)

val stay : ('s, 'e) step (** until an [~on] of the machine fires *)

val machine : ?on:(t * 's) list -> 's -> ('s -> ('s, 'e) step list) -> ('s0, 'e) step
(** [machine ~on start (function A -> [ ..; goto B ] | B -> ..)]. Runs the
    start state's steps; [goto s] runs state [s] next. A state that ends
    without [goto] ends the machine. Whenever a condition of [~on] becomes
    true, in any state and at any bit, the machine drops what it is doing
    and goes to that state (the first listed wins). The function is called
    at build time, once for each state reached. *)

val catch : on_error:('e -> ('s, 'f) step list) -> ('s, 'e) step list -> ('s, 'f) step
(** Run the steps; on [fail e] run [on_error e] instead, then go on after
    the [catch]. [on_error] is called at build time once per error that
    can reach it, so every [fail] compiles to a jump. *)

val seq : ('s, 'e) step list -> ('s, 'e) step (** a group of steps, to name it *)

val pop : [ `From_host ] channel -> into:t -> ('s, 'e) step (** waits for a word *)

val push : [ `To_host ] channel -> t -> ('s, 'e) step

(** {1 Programs} What is loaded onto the chip: placed processes, each on its
    own engine, with its pins on physical pins. When a transaction ends,
    its open-drain and inout pins are released; outputs keep their level. *)

type phys = Ir.phys

val ui : int -> phys (** dedicated inputs 0..7 *)

val uo : int -> phys (** dedicated outputs 0..7 *)

val uio : int -> phys (** bidirectional 0..7; open_drain and inout need these *)

type placement

val ( => ) : _ pin -> phys -> placement

type +'e process
type instance

val place : _ process -> placement list -> instance
(** Every pin the process uses is placed exactly once. Placing a process
    twice gives two engines with their own registers and FIFOs. *)

(** Two instances driving one physical pin need a [share]; open-drain pins
    share as [wired_and] unless told otherwise. The chip combines up to 4
    signals per pin (drivers' values and enables, input pins). *)
type share

type signals = Ir.resolved = { value : t; enable : t; conflict : t }

val wired_and : share (** anyone pulling low wins *)

val tri_state : share (** the enabled driver wins; two enabled = conflict *)

val custom : ((instance -> signals) -> signals) -> share
(** E.g. fault injection: [custom (fun d -> { value = pin_in (ui 0) ^: (d glitch).value;
    enable = vdd; conflict = gnd })]. A driver's [conflict] is [gnd]. *)

val pin_in : phys -> t (** an input pin's level, for [custom] *)

type chip

val chip : ?share:(phys * share) list -> instance list -> chip

(** {1 Declarations} What the [let%kind] ppx calls. *)

type +'e transaction
type program

module Declare : sig
  val pin : string -> 'c pin_kind -> 'c pin
  val param : string -> 'a shape -> 'a
  val result : string -> 'a shape -> 'a
  val var : string -> 'a shape -> 'a
  val from_host : string -> t shape -> [ `From_host ] channel
  val to_host : string -> t shape -> [ `To_host ] channel
  val fields : ((string -> t shape -> t) -> 'r) -> 'r shape
  val transaction : string -> ('s, 'e) step list -> 'e transaction
  val process : string -> 'e transaction list -> 'e process (** checks the process *)

  val program : string -> chip -> program (** checks pins and sharing *)
end

val ir : program -> Ir.program (** for backends *)

val summary : program -> string (** engines, pins, and per process its params, results, FIFOs *)
