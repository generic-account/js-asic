(* The timed port's contract (hw/src/tport.ml section 3), the one
   executable definition: written once over Comb.S, it is
   - at Signal, part of the ghost of hw/src/tport_props.ml (its txr, flags,
     loss and the timer's phase lengths) and of the timing checks there,
     so make formal proves the RTL against it;
   - at Bits / Smt_comb, the port model of the ISA-level provers
     (verif/tv/isa_exec.ml: readback, loss, PSTAT; verif/cert/cv.ml: the
     event times), and Bisa_step's PSTAT word.

   Times are values of one width: absolute cycles (cv, unsigned) or
   cycles relative to now (the props: an event k cycles ago is -k,
   signed). [later] is the max in that order. Durations are values of any
   width (resized). The closed forms (bit j at start + j bt, read at
   + a) are the props' recurrences (change -> read: a; read -> change: b)
   summed; the props check each step. *)
open! Base

(* an item written to an idle port has its E_change this many cycles
   later (the first in which it is eligible). Its one source is
   hw/pkg/pkg.ml, which Barrel_model (the compiler's and checker's
   timing) reads too; the props prove it of the RTL *)
let accept = Chip_pkg.Pkg.port_accept

module Make
    (C : Hardcaml.Comb.S)
    (O : sig
       val signed : bool (* times relative to now: signed; absolute: unsigned *)
     end) =
struct
  open C

  let lt a b = if O.signed then a <+ b else a <: b
  let later a b = mux2 (lt a b) b a
  let after t d = t +: uresize d (width t)
  let after_n t k = t +: of_int ~width:(width t) k

  (* ---- durations ---- *)

  (* a phase of count c (the w-bit a, b or a segment's count; 0 means
     2^w) at the tick select tsel (x8): c u cycles, u = 1, 2^(tick/2),
     2^tick, 2^tick; [tick] the port's prescaler width (0: none) *)
  let phase ~w ~tick ?tsel c =
    let c = sel_bottom c w in
    let ext = mux2 (c ==:. 0) (of_int ~width:(w + 1) (1 lsl w)) (uresize c (w + 1)) in
    let ext = uresize ext (w + 1 + tick) in
    match tsel with
    | None -> ext
    | Some s -> mux s (List.map [ 0; tick / 2; tick; tick ] ~f:(fun k -> sll ext k))
  ;;

  (* a bit of a word: its E_read a after its E_change, the next E_change
     b after the read *)
  let bit_time ~a ~b =
    let n = 1 + max (width a) (width b) in
    uresize a n +: uresize b n
  ;;

  let times j d = List.fold (List.init j ~f:Fn.id) ~init:(zero (width d)) ~f:(fun acc _ -> acc +: d)

  (* ---- event times ---- *)

  (* E_read of a bit whose E_change is [change] *)
  let read ~change ~a = after change a

  (* the next E_change after a bit read at [read] *)
  let next_change ~read ~b = after read b

  (* a word started at [start]: bit j's E_change, its E_read *)
  let change_j ~start ~bt j = after start (times j bt)

  let read_j ~start ~a ~bt j =
    let tj = times j bt in
    let n = 1 + max (width a) (width tj) in
    after start (uresize a n +: uresize tj n)
  ;;

  (* an item written in cycle [write] to an idle port starts at *)
  let start_idle ~write = after_n write accept

  (* ... to a port whose next E_change is due at [due] (the last read of
     the item before + b): the later (a late item: the port idles at due) *)
  let start ~due ~write = later due (start_idle ~write)

  (* the item written in [write] leaves the buffer (becomes the head) at
     the later of write + 1 and the last pop of the head before it (a
     word's last read, a segment's start); txr is 1 from the cycle after
     (unless [txr] below says no) *)
  let left ~write ~pop = later (after_n write 1) pop

  let ready ~left = after_n left 1

  (* an es RX word hunts its first selected edge from: after an RX word,
     the cycle after that word's last read; from idle, its start *)
  let hunt_from ~last_read = after_n last_read 1

  (* a result: deposited at the word's last read, valid (rxv) from the
     cycle after; it must be taken by the next deposit (that cycle counts) *)
  let deposit ~last_read = last_read
  let valid_from ~deposit = after_n deposit 1

  (* the time reading of [over]: a result held until [take] (rd) is lost
     to a deposit before it *)
  let overrun ~deposit ~take = lt deposit take

  (* ---- per cycle ---- *)

  (* an item is accepted this cycle (txr): none in the buffer (pending, or
     the head written last cycle), no result held, no keep word in its
     last bit *)
  let txr ~in_buffer ~held ~keep_last = ~:in_buffer &: ~:held &: ~:keep_last

  (* a deposit while a result is held and not taken this cycle: over,
     the new word dropped *)
  let over ~deposit ~held ~taken = deposit &: held &: ~:taken

  (* readback at an E_read of a driven TX word: arb, a driven 1 read as
     0, loses; mon (or arb otherwise) a different level is a mismatch *)
  let lost ~arb ~tx ~drv ~lvl ~rx = arb &: tx &: drv &: lvl &: ~:rx
  let mis ~mon ~tx ~drv ~lvl ~rx ~arb = mon &: tx &: drv &: (rx ^: lvl) &: ~:(arb &: lvl &: ~:rx)

  (* after a loss: the word is a repeating RX word, kept, not last; the
     pending item is dropped *)
  type kind =
    { tx : C.t
    ; keep : C.t
    ; rep : C.t
    ; last : C.t
    }

  let after_loss ~lost k =
    { tx = k.tx &: ~:lost; keep = k.keep |: lost; rep = k.rep |: lost; last = k.last &: ~:lost }
  ;;

  let pending_kept ~lost pending = pending &: ~:lost

  (* PSTAT rd, p: {late 7, busy 6, rxv 5, txr 4, flags[3:0]} (flags: 0
     under, 1 over, 2 mis, 3 lost; Tport.fl_* ) *)
  let pstat ~late ~busy ~rxv ~txr ~flags = uresize (late @: busy @: rxv @: txr @: sel_bottom flags 4) 16
end
