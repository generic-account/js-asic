(* Synchronous FIFO of [depth] words of [width] bits, built on flops, with
   a take cursor for streams.
   Parameters (functor [Make]): [width] 1..256, [depth] 2..16. A word is
   k = ceil(width / 16) entries of [entry_width] = min(width, 16) bits,
   entry j its bits 16j .. 16j + 15.

   Inputs
     push     add entry [data_in] to the word being written: a word's k
              entries come in order, entry 0 first; the word is visible
              (counted, readable) from the cycle after its last entry,
              all of it at once
     take     take the word at the cursor (peek: [data_out])
     commit   remove the words taken (with [take], that one too)
     rewind   untake them all: the cursor goes back to the oldest word;
              wins over [commit], and undoes a [take] with it
   A pop is [take] with [commit].
   Outputs (from the registers)
     data_out   the word at the cursor: the oldest not taken, valid
                while [available] <> 0
     level      words held (visible, not removed; taken ones count)
     available  level - words taken
     room       depth - level - (1 while a word is being written)
     has_data   level <> 0
     has_room   room <> 0

   Each cycle, from the state before the edge (results show in the
   next cycle):
     - a word's entry 0 is accepted iff [room] <> 0; if not, the word is
       dropped: its other entries are ignored (an overflow);
     - a [take] is done iff [available] <> 0;
     - commit and rewind as above; a word completed in the cycle is not
       taken or removed by it.
   [clear] empties the FIFO (and ends a word being written).

   Implementation: a circular buffer of [depth] slots; head (oldest),
   cursor, tail (being written) pointers modulo depth, and counts of
   words held and taken. Entries are written in place in the tail slot. *)
open! Base
open Hardcaml
open Signal

(* Internal state, for the properties. *)
type monitor =
  { slots : Signal.t list (* by slot index *)
  ; head : Signal.t
  ; cursor : Signal.t
  ; tail : Signal.t
  ; wj : Signal.t (* the next entry of the word being written *)
  ; drop : Signal.t (* that word is dropped *)
  }

module type Config = sig
  val width : int
  val depth : int
end

module Make (Config : Config) = struct
  let width = Config.width
  let depth = Config.depth

  let () =
    if width < 1 || width > 256
    then raise_s [%message "Fifo: width must be 1..256" (width : int)];
    if depth < 2 || depth > 16
    then raise_s [%message "Fifo: depth must be 2..16" (depth : int)]
  ;;

  let entries = (width + 15) / 16
  let entry_width = Int.min width 16
  let level_bits = num_bits_to_represent depth
  let ptr_bits = num_bits_to_represent (depth - 1)
  let j_bits = Int.max 1 (num_bits_to_represent (entries - 1))

  module I = struct
    type 'a t =
      { clock : 'a
      ; clear : 'a
      ; push : 'a
      ; data_in : 'a [@bits entry_width]
      ; take : 'a
      ; commit : 'a
      ; rewind : 'a
      }
    [@@deriving hardcaml]
  end

  module O = struct
    type 'a t =
      { data_out : 'a [@bits width]
      ; level : 'a [@bits level_bits]
      ; available : 'a [@bits level_bits]
      ; room : 'a [@bits level_bits]
      ; has_data : 'a
      ; has_room : 'a
      }
    [@@deriving hardcaml]
  end

  (* The entries of a word: entry j's width. *)
  let entry_bits j = Int.min 16 (width - (16 * j))

  let create_with_monitor (i : _ I.t) =
    let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
    let inc p = mux2 (p ==:. depth - 1) (zero ptr_bits) (p +:. 1) in
    let head = wire ptr_bits and cursor = wire ptr_bits and tail = wire ptr_bits in
    let level = wire level_bits and taken = wire level_bits in
    let wj = wire j_bits and drop = wire 1 in
    (* the writer *)
    let first = wj ==:. 0 in
    let open_ = ~:first &: ~:drop in
    let room = of_int ~width:level_bits depth -: level -: uresize open_ level_bits in
    let accept = i.push &: mux2 first (room <>:. 0) ~:drop in
    let last = wj ==:. entries - 1 in
    let complete = accept &: last in
    if entries > 1
    then (
      wj <== reg spec ~enable:i.push (mux2 last (zero j_bits) (wj +:. 1));
      drop <== reg spec ~enable:(i.push &: first) ~:accept)
    else (
      wj <== zero j_bits;
      drop <== gnd);
    (* the reader *)
    let available = level -: taken in
    let do_take = i.take &: (available <>:. 0) in
    let removing = i.commit &: ~:(i.rewind) in
    let after_take = mux2 do_take (inc cursor) cursor in
    let removed = mux2 removing (taken +: uresize do_take level_bits) (zero level_bits) in
    cursor <== reg spec (mux2 i.rewind head after_take);
    head <== reg spec (mux2 removing after_take head);
    tail <== reg spec (mux2 complete (inc tail) tail);
    level <== reg spec (level +: uresize complete level_bits -: removed);
    taken
    <== reg spec (mux2 (i.rewind |: i.commit) (zero level_bits) (taken +: uresize do_take level_bits));
    let slots =
      List.init depth ~f:(fun s ->
        concat_lsb
          (List.init entries ~f:(fun j ->
             let we = accept &: (tail ==:. s) &: (wj ==:. j) in
             reg spec ~enable:we (sel_bottom i.data_in (entry_bits j)))))
    in
    let o =
      { O.data_out = mux cursor slots
      ; level
      ; available
      ; room
      ; has_data = level <>:. 0
      ; has_room = room <>:. 0
      }
    in
    o, { slots; head; cursor; tail; wj; drop }
  ;;

  let create i = fst (create_with_monitor i)
end
