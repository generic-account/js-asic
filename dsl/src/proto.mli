(** Protocol descriptions, v6. Start a file with [open Protodsl.Proto].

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
    next step. Control flow is [branch] and [machine] / [goto] (the only
    loop). [fail e] ends the transaction and reports [e] to the host;
    to recover instead, [goto] a state.

    {b Build errors.} Mistakes OCaml's types cannot see raise
    [Invalid_argument] when the declaration is built, which [dune build]
    runs: e.g. a param in a received frame, two programs driving a pin
    without [~share], a width mismatch.

    {b Equality.} Machine states and errors are compared with [compare],
    so they are plain values (variants, ints), never functions. *)

(** {1 Expressions} *)

type t = private Ir.expr

include Hardcaml.Comb.S with type t := t

type 'a shape
(** What a declaration's width looks like: [bits n], or a [let%fields] record. *)

val bits : int -> t shape

(** {1 Time} Lengths are counted in 60 MHz cycles, rounded up. Steps that
    do not wait take a few cycles; the timing below holds to within 2
    cycles. *)

type time

val ns : int -> time
val us : int -> time
val ms : int -> time
val cycles : int -> time (** 60 MHz engine cycles *)

val cycles_of : t -> time (** a run-time length, e.g. a baud divisor; 0 counts as 1 *)

(** {1 Pins and levels} A pin's type lists what it can do. At reset an
    output is low, and open-drain and inout pins are released. *)

type 'can pin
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
(** Has held without a break for the last [for_] (false until [for_] has
    passed since reset). *)

(** {1 Host FIFOs} [push] into a full FIFO drops the word and sets the
    FIFO's overflow flag, which the host reads. *)

type +'dir channel

val has_data : [ `From_host ] channel -> t

(** {1 Nodes} *)

type (+'k, +'s, +'e) node
(** A frame item (['k = [`Item]]) or a step (['k = [`Step]]), in a machine
    whose states are ['s], that can fail with ['e]. *)

type ('s, 'e) item = ([ `Item ], 's, 'e) node
type ('s, 'e) step = ([ `Step ], 's, 'e) node

type no_machine
(** The states outside every machine: there are none, so [goto] there is a
    type error. *)

(** {1 Lines} Pins, a bit clock, and the bit order, byte order and coding
    of every frame sent on it (default MSB first, big-endian, NRZ).
    [byte_order] orders the bytes of a field wider than 8 bits; [bit_order]
    the bits inside each byte, or of the whole field if it is not whole
    bytes. A bit 1 is the idle (recessive) level: high, or released for an
    open-drain pin. NRZI: a 0 toggles the line (USB). Manchester (IEEE
    802.3): 1 = low then high; the reader resyncs on every mid-bit
    transition.

    {b When a transfer starts, reads and ends:}
    - [Timing.period p] (at least 4 cycles): starts at once; each bit
      lasts [p]; the reader reads in the middle; ends [p] after its last
      bit began.
    - [Timing.quanta]: as [period], read at the end of phase1.
    - [Timing.clocked]: we drive the clock, so the frame waits for us:
      between frames, and while an item's [~else_] runs. Ends with the
      clock low. On an open-drain clock we release it and wait until it is
      high, so a target can stretch it and controllers synchronise.
    - [Timing.clocked_by]: ends at the clock edge after the last read (the
      edge where the next bit would change), so the next transfer drives
      its first bit there; a send that does not follow a transfer drives
      its first bit at once (SPI mode 0).

    When a transfer is cut off (by [fail], [goto] or [~on]) or ends, its
    open-drain and inout pins are released and outputs keep their level. *)

type timing
type edge = Ir.edge = Rise | Fall

module Timing : sig
  val period : time -> timing (** a free-running bit clock (UART, Manchester) *)

  val quanta : quantum:time -> segments:int * int * int * int -> sjw:int -> timing
  (** CAN: [(sync, prop, phase1, phase2)] quanta per bit. A [receive]
      hard-syncs to the moment it starts, then resyncs by up to [sjw]
      quanta on recessive-to-dominant edges. *)

  val clocked : t_low:time -> t_high:time -> t_setup:time -> t_hold:time -> [> `Low ] pin -> timing
  (** We drive this clock (datasheet names). Each bit: clock low for
      [t_low]; our data changes [t_hold] after the fall and is stable
      [t_setup] before the rise; then high for [t_high]. We read the other
      side's bits on the rise. *)

  val clocked_by : sample:edge -> [> `Read ] pin -> timing
  (** Someone else drives this clock (we are a target): we read at the
      [sample] edge and change our data at the other one. *)
end

type bit_order = Ir.bit_order = Msb_first | Lsb_first
type byte_order = Ir.byte_order = Big_endian | Little_endian
type coding = Ir.coding = Nrz | Nrzi | Manchester
type line

val line :
  ?tx:[> `Low ] pin -> ?rx:[> `Read ] pin -> ?bit_order:bit_order -> ?byte_order:byte_order -> ?coding:coding ->
  timing -> line

val bit_times : line -> int -> time (** bit periods of a [period] or [quanta] line *)

(** {1 Frame items}

    A frame lists every bit of a transfer, whoever drives it. [send] runs
    it as the transmitter, [receive] as the receiver. Items belong to the
    transmitter unless inside [by_receiver]. The side that READS an item
    stores it, checks it or ignores it, by its word:

    - [field x]: data. Sent from [x]; read into the var [x], which is
      written when its last bit is read (a param or an expression cannot
      be read: build error; a constant is not data: use [expect] or
      [reserved]).
    - [expect c ~else_]: a fixed value. Sent as [c]; read and compared, and
      [else_] runs on a difference.
    - [reserved c]: a fixed value. Sent as [c]; read and ignored.

    An item's [~else_] runs after the bit that set it off was read, and
    only on the side that reads. Unless it ends in [fail] or [goto], the
    frame then goes on; if the bit clock does not wait for us (all but
    [Timing.clocked]) its steps must take no time, or the item must be the
    frame's last. In a stuffed region the stuff bits are driven, read and
    monitored like the others. *)

val field : ?bytes:t -> t -> ('s, 'e) item
(** With [~bytes:n], only the first n bytes (in byte order) go on the
    wire (a larger n means all of them); a reader zeroes the rest. *)

val expect : else_:('s, 'e) step list -> t -> ('s, 'e) item
val reserved : t -> ('s, 'e) item

val hunt : t -> ('s, 'e) item
(** Only first in a frame. The reader skips bits until the last ones read
    equal this constant (in the line's bit and byte order), e.g.
    Ethernet's SFD. The sender sends it. *)

val skip : int -> ('s, 'e) item
(** Bit periods where no data pin is driven or read (a bus turnaround):
    open-drain and inout pins are released, an output keeps its level, a
    clock we drive keeps running. *)

type length = Bytes of t | Until of t

val stream : ?count:t -> ?else_:('s, 'e) step list -> max_bytes:int -> _ channel -> length -> ('s, 'e) item
(** Bytes straight from / to a host FIFO of bytes: the sender pops a
    [from_host] FIFO, each byte when its first bit is due (empty: it sends
    0s and sets the FIFO's underrun flag), at most [max_bytes]; the reader
    pushes a [to_host] one. [Until c] (receive only): bytes until [c],
    tested at every bit; a partial last byte is dropped. The reader stores
    the number of bytes into the var [count] and runs [else_] if more than
    [max_bytes] arrive. *)

type parity = Even | Odd

val parity : ok:t -> parity -> ('s, 'e) item list -> ('s, 'e) item
(** The items, then their parity bit. The reader stores whether it matched
    into the 1-bit var [ok], the sender stores 1; test it with [branch]. *)

val crc :
  ?bit_order:bit_order -> ?init:int -> ?xor_out:int -> ok:t -> width:int -> poly:int -> ('s, 'e) item list ->
  ('s, 'e) item
(** The items, then their CRC, like [parity]. For each bit [b] in wire
    order: [f = b xor reg[width-1]; reg = (reg << 1) xor (f ? poly : 0)],
    starting from [reg = init]. The CRC sent is [reg xor xor_out], x^(width-1)
    first unless [bit_order] says otherwise. If the items end in a
    [stream (Until _)], the last [width] bits read are the CRC: they are
    neither pushed nor counted. *)

val stuffed : after:int -> else_:('s, 'e) step list -> ('s, 'e) item list -> ('s, 'e) item
(** A complement bit after [after] equal bits, also after the region's
    last bit; it starts the next run. The reader drops it and runs [else_]
    on [after + 1] equal bits. *)

val by_receiver : ('s, 'e) item list -> ('s, 'e) item
(** Driven by the receiver (an ACK slot): the transmitter releases and
    reads. Not covered by [monitored] or [arbitration]. *)

val monitored : else_:('s, 'e) step list -> ('s, 'e) item list -> ('s, 'e) item
(** Whoever drives these bits reads them back and runs [else_] at the
    first difference. *)

val arbitration : else_:('s, 'e) step list -> ('s, 'e) item list -> ('s, 'e) item
(** Like [monitored], but only a 1 sent and a 0 read loses (another
    transmitter won); the opposite difference is left to an enclosing
    [monitored]. After losing, the transmitter stops driving and reads the
    rest of the frame as a receiver would, then runs [else_]. So a frame
    with [arbitration] must also be valid as a received frame. *)

(** {1 Items and steps} *)

val branch : ?else_:('k, 's, 'e) node list -> t -> ('k, 's, 'e) node list -> ('k, 's, 'e) node
(** [branch c [..] ~else_:[..]]. In a received frame, [c] may test fields
    read earlier in that frame, not later ones. *)

val fail : 'e -> ('k, 's, 'e) node
(** End the transaction and report the error to the host, as the index of
    its constructor. Errors are constant constructors ([type e = A | B]).
    The host can also stop a running transaction. *)

val goto : 's -> ('k, 's, 'e) node (** go to a state of the enclosing [machine] *)

(** {1 Steps} *)

val send : line -> ('s, 'e) item list -> ('s, 'e) step
val receive : line -> ('s, 'e) item list -> ('s, 'e) step (** starts now *)

val drive : 'l pin -> 'l level -> ('s, 'e) step

val ( := ) : t -> t -> ('s, 'e) step
(** Into a var, a result, or a concatenation of distinct ones; the next
    step sees it. *)

val hold : time -> ('s, 'e) step (** exactly this long *)

val wait : ?timeout:time -> ?else_:('s, 'e) step list -> t -> ('s, 'e) step
(** Until the condition holds; after [timeout], run [else_] instead. *)

val stay : ('s, 'e) step (** until an [~on] of the machine fires *)

val machine : ?on:(t * 's) list -> 's -> ('s -> ('s, 'e) step list) -> ('s0, 'e) step
(** [machine ~on start (function A -> [ ..; goto B ] | B -> ..)]. Runs the
    start state's steps; [goto s] runs state [s] next. A state that ends
    without [goto] ends the machine. States are constant constructors
    ([type state = A | B]). When a condition of [~on] goes from 0 to 1
    (checked every cycle, also mid-bit and inside inner machines; not one
    already true when the machine starts), the machine drops what it is
    doing and goes to that state: a step it cuts off has no effect, apart
    from bytes already moved. The first listed wins, an outer machine's
    before an inner one's. The function is called at build time, once
    for each state reached. *)

val seq : ('s, 'e) step list -> ('s, 'e) step (** a group of steps, to name it *)

val pop : [ `From_host ] channel -> into:t -> ('s, 'e) step (** waits for a word *)

val push : [ `To_host ] channel -> t -> ('s, 'e) step

(** {1 Programs} What is loaded onto the chip: placed processes, each on its
    own engine, with its pins on physical pins. *)

type phys = Ir.phys

val ui : int -> phys (** dedicated inputs 0..7 *)

val uo : int -> phys (** dedicated outputs 0..7: always driven *)

val uio : int -> phys (** bidirectional 0..7; open_drain and inout need these *)

type placement

val ( => ) : _ pin -> phys -> placement

type +'e process
type instance

val place : _ process -> placement list -> instance
(** Every pin the process uses goes on its own physical pin, once. Placing
    a process twice gives two engines with their own registers and FIFOs. *)

(** Two instances driving one physical pin need a [share]; open-drain pins
    share as [wired_and] unless told otherwise. The chip combines up to 4
    signals per pin (drivers' values and enables, input pins). *)
type share

type signals = { value : t; enable : t; conflict : t }

val wired_and : share (** open-drain drivers: anyone pulling low wins *)

val tri_state : share (** the enabled driver wins; two enabled = conflict; uio only *)

val custom : ((instance -> signals) -> signals) -> share
(** E.g. fault injection: [custom (fun d -> { value = pin_in (ui 0) ^: (d glitch).value;
    enable = vdd; conflict = gnd })]. A driver's [conflict] is [gnd]. *)

val pin_in : phys -> t (** another input pin's level, for [custom] *)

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
  val transaction : string -> (no_machine, 'e) step list -> 'e transaction
  val process : string -> 'e transaction list -> 'e process (** checks the process *)

  val program : string -> chip -> program (** checks pins and sharing *)
end

val ir : program -> Ir.program (** for backends *)

val summary : program -> string (** engines, pins, and per process its params, results, FIFOs *)
