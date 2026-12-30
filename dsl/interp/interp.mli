(** The reference interpreter: a cycle-accurate simulation of a built
    program's IR ([Protodsl.Proto.ir]), the golden model for the compiled
    microcode and the engine RTL.

    One [step] is one 60 MHz cycle of the whole chip: every placed process
    instance (one engine each), its registers, host FIFOs and pins, the pin
    sharing and the copies. Timing is the language's (proto.mli: Time,
    Lines, Timings); step costs are the checker's own ([Proto.Cost]).

    Physical pins are numbered [ui 0..7] = 0..7, [uo 0..7] = 8..15, [uio
    0..7] = 16..23 ([index]). Instances are named as in the program ([name],
    or [name#k] for one placed twice); params, results, vars and FIFOs by
    their declared names. *)

open Protodsl

type t

type out = { value : bool; enable : bool }
(** What the chip does to a pin in a cycle: drive [value], or (enable
    false) leave it to the wire. A [uo] pin is always enabled. *)

exception Unsupported of string
(** A construct the interpreter does not simulate: an operator outside
    the language, a sent bit read back on [lanes]. Frame-buffer spacing
    and the other build checks are not re-checked (the checker rejects
    what breaks them). *)

exception Timing_violation of string
(** A step that the run before made late: an anchored step past its time
    (proto.mli Anchors), a transfer continuing a bit grid whose first bit
    is late (Lines: due), or an input's edges closer than its [~min_gap].
    At engine costs the checker rules the first two out; under [~jitter]
    they show a program that is right only at those costs. *)

val create : ?jitter:int * int -> Ir.program -> t
(** [~jitter:(seed, extra)] (default: [!default_jitter], else none):
    every run step takes its checker cost plus a random 0..extra cycles,
    as a target whose runs differ would (proto.mli Time). *)

val default_jitter : (int * int) option ref
(** The jitter of a [create] without [~jitter]: set by a bench's main
    (dsl/heldout test_heldout.exe -jitter SEED:EXTRA). *)

val jitter_of_string : string -> int * int
(** "SEED:EXTRA" *)

val pins : int (** 24 *)

val index : Ir.phys -> int

val cycle : t -> int
(** The cycle the next [step] simulates (0 after [create]). *)

val outputs : t -> out array
(** The chip's outputs in that cycle; they depend only on the cycles
    before, so a test can wire chips together before stepping them. *)

val step : t -> bool array -> out array
(** [step t wire]: [wire.(i)] is pin [i]'s level in this cycle (the
    resolved net, which includes the chip's own drive). Runs the cycle and
    returns the outputs of the next one. *)

val resolve : ?pull:bool -> out list -> bool
(** A net's level: low if any driver drives low, else high if one drives
    high, else [pull] (default true, a pull-up). *)

(** r5-w8b: the board tests' closed-loop peers (dsl/interp/test/harness.ml
    [peer], [twin]). A machine with sides of its own (e2e/interp.ml: the
    RTL and its closed-loop reference) gives each side its own copy of a
    peer; here, and on every machine whose bench is its only side, they
    do nothing (the bench's copy is the only one). [closed chip ~nets]:
    the nets (the chip's pins on each) closed in the chip's sides; [peer
    chip make]: a model there ([make]: its tick); [twin chip other]:
    [other]'s program there, [other]'s calls made there too. *)
val closed : 'a -> nets:(string * int list) list -> unit

val peer : 'a -> (lvl:(string -> bool) -> pin:(string -> bool option ref) -> outs:(unit -> out array) -> now:(unit -> int) -> unit -> unit) -> unit
val twin : 'a -> 'b -> nets:(string * int list) list -> others:(int list * (unit -> bool)) list -> unit

(** {1 Host side} *)

type status = Idle | Busy | Done | Failed of int (** the error's index *) | Stopped

val start : t -> string -> string -> unit
(** [start t instance transaction], idle only: it begins in the next cycle stepped. *)

val stop : t -> string -> unit
val status : t -> string -> status
val write : t -> string -> string -> Hardcaml.Bits.t -> unit (** a param, idle only *)

val read : t -> string -> string -> Hardcaml.Bits.t (** a param, result, var or shared var *)

val write_elt : t -> string -> string -> int -> Hardcaml.Bits.t -> unit
(** [write_elt t instance array i v]: element [i] of an [array ~host:true],
    idle only. *)

val read_elt : t -> string -> string -> int -> Hardcaml.Bits.t
(** Element [i] of a table or array (var arrays as the process stored them). *)

val push : t -> string -> string -> Hardcaml.Bits.t -> bool
(** Into a from_host FIFO; false (and nothing pushed) if it is full. *)

val pop : t -> string -> string -> Hardcaml.Bits.t option (** from a to_host FIFO *)

val level : t -> string -> string -> int (** words in a FIFO *)

val fifo_flags : t -> string -> string -> bool * bool (** overflow, underrun *)

val clear_fifo_flags : t -> string -> string -> unit
val conflict : t -> Ir.phys -> bool (** a push-pull bus conflict on the pin (sticky) *)

val clear_conflict : t -> Ir.phys -> unit

(** {1 The interpreter over a domain}

    The interpreter is one definition, [Make], over a domain of values,
    bits, times and pin levels; the functions above are [Make (Concrete)],
    the cycle-accurate simulation. A symbolic domain (verif/cert) runs the
    same code with terms: a branch on a term is a fork of the path, a wait
    a jump to its cycle, and the wire, the other side's edges, the host's
    words and a run's length are inputs (docs/studies/certify.md). *)

(** What a run shows the outside: a pin's level issued at [t] ([bit]: by
    the bit layer, a bit's own), a bit read at [t], a hunt for the other
    side's start edge (from [from], found at [at]), a word pushed to the
    host ([dropped]: the FIFO was full), a word popped. *)
type ('bit, 'time, 'v, 'level) obs =
  | O_drive of { pin : Ir.pin; lv : 'level; t : 'time; bit : bool }
  | O_read of { pin : Ir.pin; v : 'bit; t : 'time }
  | O_hunt of { pin : Ir.pin; from : 'time; at : 'time }
  | O_push of { ch : Ir.channel; v : 'v; dropped : 'bit }
  | O_pop of { ch : Ir.channel; v : 'v; t : 'time }

module type DOMAIN = sig
  val symbolic : bool

  module V : Hardcaml.Comb.S

  type bit

  val of_bool : bool -> bit
  val bnot : bit -> bit
  val band : bit -> bit -> bit
  val bor : bit -> bit -> bit
  val bxor : bit -> bit -> bit
  val decide : bit -> bool
  val bit_of_v : V.t -> bit
  val v_of_bit : bit -> V.t
  val int_of_v : V.t -> int

  type time

  val tc : int -> time
  val int_of_time : time -> int
  val tadd : time -> time -> time
  val tsub : time -> time -> time
  val tmul : time -> int -> time
  val tdiv : time -> int -> time
  val tlt : time -> time -> bit
  val tle : time -> time -> bit
  val teq : time -> time -> bit
  val tmax : time -> time -> time
  val tmin : time -> time -> time
  val time_of_v : V.t -> time
  val v_of_time : int -> time -> V.t

  type level

  val lv : Ir.level -> level
  val lv_bit : bit -> level
  val lv_is : level -> Ir.level -> bit
  val lv_flip : level -> level
  val lv_od : level -> level
  val lv_ir : level -> Ir.level
  val log : (bit, time, V.t, level) obs -> unit
  val read : Ir.pin -> time -> bit
  val edge : Ir.pin -> [ `Fall | `Rise ] -> from:time -> time
  val host_word : Ir.channel -> int -> V.t * time
  val delay : unit -> time
end

module Make (D : DOMAIN) : sig
  type engine

  type grid = {
    gline : Ir.line;
    mutable fresh : bool;
    mutable next : D.time;
    mutable scan : D.time;
    mutable nrzi : D.bit;
    mutable last_read : D.bit;
    mutable c_seen : D.time;
    mutable r_seen : D.time;
    mutable resynced : bool;
    mutable dominant : D.bit;
    mutable hi : D.time;
    mutable tx_driven : bool;
    mutable mid : D.time;
    mutable on_edge : Ir.expr option;
    mutable cst : int;
  }

  type release = Rel_at of D.time | Rel_by of (D.time -> bool)
  type seg_end = S_state of int | S_done | S_fail of int | S_violation of string

  val segment :
    Ir.program -> Ir.instance -> from:[ `Entry of int | `State of int * int ] -> now:D.time -> init:(engine -> unit) -> engine * seg_end

  val engine_now : engine -> D.time
  val reg_exprs : engine -> Ir.expr list
  val get_var : engine -> int -> int -> D.V.t
  val set_var : engine -> int -> D.V.t -> unit
  val get_grid : engine -> grid option
  val set_grid : engine -> grid option -> unit
  val get_release : engine -> (release * (Ir.pin * Ir.level) list) option
  val set_release : engine -> (release * (Ir.pin * Ir.level) list) option -> unit
  val get_line_out : engine -> (Ir.pin * Ir.level) list
  val set_line_out : engine -> (Ir.pin * Ir.level) list -> unit
  val out_levels : engine -> (int * D.level) list
  val set_out : engine -> int -> D.level -> unit
  val fifo_levels : engine -> (int * int * int) list (** channel id, words, taken *)

  val line_times : engine -> Ir.line -> D.time * D.time (** a line's bit time and read point (period) *)
end
