(** Protocol descriptions, v4. Start a file with [open Protodsl.Proto].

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
      let%transaction read = [ <steps> ]       (* the host starts it; runs once *)
      let%process controller = [ read; write ] (* one engine; one transaction at a time *)
      let%program board = chip [ place controller [ sda => uio 0; scl => uio 1 ] ]
    v}

    {b Expressions} are Hardcaml's: this module includes [Hardcaml.Comb.S]
    ([==:], [+:], [@:], [mux2], [of_int ~width], [.:[hi, lo]], ...) with
    Hardcaml's meaning, built by [Comb.Make] over our IR. Widths are checked
    when the expression is built, as in Hardcaml.

    {b Steps} take time and run in order; an assignment is visible to the
    next step. They do not reuse Hardcaml's [Always] names, because they
    mean something different.

    {b Build errors.} Mistakes OCaml's types cannot see raise
    [Invalid_argument] when the [let%process] or [let%program] is built,
    which [dune build] runs: e.g. a param in a received frame, two programs
    driving a pin without [~share], a width mismatch. *)

(** {1 Expressions} *)

type t = Ir.expr

include Hardcaml.Comb.S with type t := t

type 'a shape
(** What a declaration's width looks like: [bits n], or a [let%fields] record. *)

val bits : int -> t shape

(** {1 Time} Never a bare int. *)

type time = Ir.time

val ns : int -> time
val us : int -> time
val ms : int -> time
val cycles : int -> time (** 60 MHz engine cycles *)

val bit_times : int -> time (** bit periods of the line in use *)

val cycles_of : t -> time (** run-time length, e.g. a baud divisor *)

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
val all : t list -> t
val any : t list -> t

val stable : t -> for_:time -> t
(** Has held without a break for [for_], counted from the start of the
    [wait] or [check] that uses it. *)

(** {1 Host FIFOs} *)

type +'dir channel

val has_data : [ `From_host ] channel -> t

(** {1 Lines} Pins + timing + how a received frame starts + default
    attributes. [bit_order], [byte_order], [coding] and [sample] are
    accepted by [Line.create], [frame], [field], [crc] and [stream]; the
    innermost one wins. Defaults: [Msb_first], [Big_endian], [Nrz], [Middle].
    [byte_order] orders the bytes of a field wider than 8 bits; [bit_order]
    the bits inside each byte (or the whole field, if not whole bytes). *)

type bit_order = Ir.bit_order = Msb_first | Lsb_first
type byte_order = Ir.byte_order = Big_endian | Little_endian
type coding = Ir.coding = Nrz | Nrzi | Manchester (** IEEE 802.3: 1 = low-to-high *)

type sample = Ir.sample =
  | Middle (** of the bit, or of the clock-high phase on a clocked line *)
  | Clock_rise
  | Clock_fall

(** How [receive] finds the start of a frame. [send] just starts. *)
type start =
  | Falling_edge (** rx falls: hard-sync to it (UART, CAN) *)
  | Rising_edge
  | Immediately (** we drive the clock: the frame starts now *)
  | After of t (** after the last [width] bits read equal this constant *)

type (+'kind, 'e) node
type 'e item = ([ `Item ], 'e) node
type 'e step = ([ `Step ], 'e) node
type 'e timing
type 'e line

module Timing : sig
  val bit_period : time -> 'e timing
  (** Free-running bit clock (UART, Manchester). *)

  val bit_timing : quantum:time -> segments:int * int * int * int -> sjw:int -> 'e timing
  (** CAN: [(sync, prop, phase1, phase2)] quanta; sample at the end of
      phase1; resync by up to [sjw] quanta on recessive-to-dominant edges. *)

  val clocked :
    ?period:time -> low:time -> high:time -> setup:time -> hold:time ->
    ?stretch:time * 'e step list -> [> `Low ] pin -> 'e timing
  (** We drive this clock. Each bit: clock low for at least [low]; data
      changes [hold] after the fall and is stable [setup] before the rise;
      then high for [high]. An open-drain clock is released and must read
      high before [high] starts: [~stretch:(limit, steps)] runs [steps]
      when a target holds it low longer than [limit]. A frame ends with the
      clock low. *)

  val clocked_by : [> `Read ] pin -> 'e timing
  (** Someone else drives this clock (we are a target): data is read at
      the line's [sample] edge ([Clock_rise] or [Clock_fall]) and changed
      at the other one. *)
end

module Line : sig
  val create :
    ?tx:[> `Low ] pin -> ?rx:[> `Read ] pin -> start:start ->
    ?bit_order:bit_order -> ?byte_order:byte_order -> ?coding:coding -> ?sample:sample ->
    'e timing -> 'e line
  (** The idle (recessive) level is 1: tx high or released. *)
end

(** {1 Frame items}

    A frame lists every bit of a transfer, whoever drives it. [send] runs
    it as the transmitter, [receive] as the receiver. Items belong to the
    transmitter unless wrapped in [by_receiver]. The side that READS an
    item stores or checks it. *)

val field :
  ?bit_order:bit_order -> ?byte_order:byte_order -> ?coding:coding -> ?sample:sample ->
  ?bytes:t -> ?max_bytes:int -> ?else_:'e step list -> t -> 'e item
(** Its bits. The reader stores them into a var (or a [let%fields] var's
    field). A constant is checked instead: on a difference the reader runs
    [else_], or else the [~else_] of the [receive]. Anything else (a param,
    an expression) cannot be read: build error. With [~bytes:n] only
    min(n, max_bytes) bytes go on the wire; [max_bytes] defaults to
    width / 8. *)

val reserved : t -> 'e item
(** Sent as this constant; the reader accepts any value. *)

val frame :
  ?bit_order:bit_order -> ?byte_order:byte_order -> ?coding:coding -> ?sample:sample ->
  'e item list -> 'e item
(** A group of items, e.g. to give them attributes. *)

val skip : int -> 'e item
(** Bit periods where nobody drives or reads (a bus turnaround). *)

val stream :
  ?bit_order:bit_order -> ?byte_order:byte_order -> ?coding:coding ->
  ?bytes:t -> max_bytes:int -> ?until:t -> ?count:t -> ?else_:'e step list -> _ channel -> 'e item
(** Bytes straight from / to a host FIFO: the writer pops a [from_host]
    FIFO, the reader pushes a [to_host] one. Length: [~bytes:n], or
    [~until:cond] (e.g. carrier lost). The reader stores the number of
    bytes into the var [count], and runs [else_] if more than [max_bytes]
    arrive. *)

type parity = Ir.parity = Even | Odd

val parity : ?ok:t -> parity -> 'e item list -> 'e item
(** The items, then their parity bit. The reader stores whether it matched
    into the 1-bit var [ok] (required when reading); test it with [check]. *)

val crc :
  ?bit_order:bit_order -> ?byte_order:byte_order -> ?init:int -> ?xor_out:int ->
  ?ok:t -> width:int -> poly:int -> 'e item list -> 'e item
(** The items, then their CRC, as [parity]. The register shifts the items'
    bits in wire order (MSB of [poly] = x^(width-1)); the CRC itself is
    then sent with the attributes given. If the items end in a
    [stream ~until], the reader takes the last [width] bits as the CRC. *)

val stuffed : after:int -> else_:'e step list -> 'e item list -> 'e item
(** A complement bit after [after] equal bits; the reader drops it and
    runs [else_] on [after + 1] equal bits. *)

val by_receiver : 'e item -> 'e item
(** Driven by the receiver (an ACK slot): the transmitter releases and reads. *)

type on_loss = Ir.on_loss = Stop | Listen

val monitored : ?on_loss:on_loss -> else_:'e step list -> 'e item list -> 'e item
(** The transmitter reads back every bit it drives here and runs [else_]
    on a difference. [Stop]: at once. [Listen]: stop driving, follow the
    frame to its end as a receiver would, then run [else_]. *)

(** {1 Both items and steps} *)

val branch : ?else_:('k, 'e) node list -> t -> ('k, 'e) node list -> ('k, 'e) node
(** [branch c [..] ~else_:[..]]. In a frame, [c] may test fields read
    earlier in that frame. *)

val check : else_:'e step list -> t -> ('k, 'e) node
(** Run [else_] unless the condition holds. Takes no time; in a frame it
    runs between two bits (e.g. a CRC verdict after a delimiter). *)

type ('k, 'e) case

val case : int -> ('k, 'e) node list -> ('k, 'e) case

val choose : ?else_:('k, 'e) node list -> t -> ('k, 'e) case list -> ('k, 'e) node
(** [choose x [ case 1 [..]; case 2 [..] ] ~else_:[..]]: the case equal to [x]. *)

(** {1 Steps} *)

val send : 'e line -> 'e item list -> 'e step

val receive : ?else_:'e step list -> 'e line -> 'e item list -> 'e step
(** Waits for the line's [start], then reads the frame. [else_] runs when a
    checked constant differs and the field has no [~else_] of its own. *)

val drive : 'l pin -> 'l level -> 'e step
val ( := ) : t -> t -> 'e step
(** Into a var, a result, or a concatenation of them ([a @: b := x]);
    the next step sees it. *)

val hold : time -> 'e step (** exactly this long *)

val wait : ?timeout:time -> ?else_:'e step list -> t -> 'e step
(** Until the condition holds; after [timeout], run [else_] (or just go on). *)


val fail : 'e -> 'e step
(** Leave the nearest [catch] with this error, at the end of the current
    bit. Outside every [catch]: end the transaction and report the error
    to the host. *)

val catch : on_error:('e -> 'e step list) -> 'e step list -> 'e step
(** Run the steps; on [fail e] run [on_error e] instead, then go on after
    the [catch]. [on_error] is called at build time once per error that can
    reach it, so an OCaml [function] is checked for exhaustiveness and
    every [fail] compiles to a jump. *)

val while_ : t -> 'e step list -> 'e step (** test, run, repeat *)

val forever : 'e step list -> 'e step
val seq : 'e step list -> 'e step (** a group of steps, to name it *)

val pop : [ `From_host ] channel -> into:t -> 'e step (** waits for a word *)

val push : [ `To_host ] channel -> t -> 'e step

(** {1 Programs} What is loaded onto the chip: placed processes, each on its
    own engine, with its pins on physical pins. *)

type phys = Ir.phys

val ui : int -> phys (** dedicated inputs 0..7 *)

val uo : int -> phys (** dedicated outputs 0..7 *)

val uio : int -> phys (** bidirectional 0..7; open_drain and inout need these *)

type placement

val ( => ) : _ pin -> phys -> placement

type 'e process
type instance

val place : 'e process -> placement list -> instance
(** Every pin the process uses must be placed. Placing a process twice
    gives two engines with their own registers. *)

(** Two instances driving one physical pin need a [share]; open-drain pins
    share as [wired_and] unless told otherwise. The chip combines up to 4
    signals per pin (drivers' values and enables, input pins). *)
type share

type drive = { value : t; enable : t }
type resolved = Ir.resolved = { value : t; enable : t; conflict : t }

val wired_and : share (** anyone pulling low wins *)

val tri_state : share (** the enabled driver wins; two enabled = conflict *)

val custom : ((instance -> drive) -> resolved) -> share
(** E.g. fault injection: [custom (fun d -> { value = (d uart).value ^: (d glitch).value;
    enable = vdd; conflict = gnd })]. *)

val pin_in : phys -> t (** an input pin's level, for [custom] (pass-through) *)

type chip

val chip : ?share:(phys * share) list -> instance list -> chip

(** {1 Declarations} What the [let%kind] ppx calls. *)

type 'e transaction
type program

module Declare : sig
  val pin : string -> 'c pin_kind -> 'c pin
  val param : string -> 'a shape -> 'a
  val result : string -> 'a shape -> 'a
  val var : string -> 'a shape -> 'a
  val from_host : string -> t shape -> [ `From_host ] channel
  val to_host : string -> t shape -> [ `To_host ] channel
  val fields : ((string -> t shape -> t) -> 'r) -> 'r shape
  val transaction : string -> 'e step list -> 'e transaction
  val process : string -> 'e transaction list -> 'e process (** checks the process *)

  val program : string -> chip -> program (** checks pins and sharing *)
end

val ir : program -> Ir.program (** for backends *)

val summary : program -> string (** engines, pins, and per transaction its params, results, FIFOs *)
