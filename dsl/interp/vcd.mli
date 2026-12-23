(** A waveform dump (VCD) for debugging: 1-bit signals sampled once a
    cycle (60 MHz: a cycle is 16667 ps); only changes are written. *)

type t

val create : string -> string list -> t (** a file, the signals' names *)

val sample : t -> int -> bool list -> unit (** a cycle, the signals' values in order *)

val close : t -> unit

val pins : ?prefix:string -> ?names:(int * string) list -> string -> t
(** The 24 physical pins (ui0.., uo0.., uio0..) and their enables, named
    [prefix ^ name] ([names] renames pins by index). Sample with
    [sample_pins]. *)

val sample_pins : t -> int -> bool array -> Interp.out array -> unit
(** a cycle, the wire levels and the chip's outputs in it *)
