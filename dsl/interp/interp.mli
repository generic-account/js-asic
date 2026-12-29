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
