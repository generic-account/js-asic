(* Properties of [Fifo], for two FIFOs, each with its own free inputs:
   words of 2 entries (width 20, depth 3) and of 1 (width 4, depth 5;
   neither depth a power of two). All inputs are free; [ok] must be 1 in
   every cycle after the first ([clear] is held in cycle 0).

   A model counts, with the rules of the spec written again: [count]
   words held, [used] taken, [j] the next entry of the word being
   written, [lost] that word is dropped.
   1. Counts: level = count <= depth, available = count - used, room =
      depth - count - (1 while a word is open), has_data, has_room.
   2. Order and atomic words: the free input [watch] picks one word
      (the first whose entry 0 is accepted while [watch] is high and no
      word is watched). The model keeps its entries as they are pushed
      ([saved]), and from its last entry, how many words are [ahead] of
      it, counted down as words are removed. While it is held, ahead <
      count, and when ahead = used, data_out is the whole word.
   Helpers, for induction: the watched word's entries so far are in the
   tail slot while it is written, the whole word in slot head + ahead
   after; head < depth; tail, cursor and the writer's entry index agree
   with the model. *)
open! Base

(* Our [Fifo], named before [open Hardcaml], whose own [Fifo] would hide it. *)
module Block = Fifo
open Hardcaml
open Signal

let name = "fifo_props"

module Wide = Block.Make (struct
    let width = 20
    let depth = 3
  end)

module Narrow = Block.Make (struct
    let width = 4
    let depth = 5
  end)

module I = struct
  type 'a t =
    { clock : 'a
    ; clear : 'a
    ; w_push : 'a
    ; w_data : 'a [@bits 16]
    ; w_take : 'a
    ; w_commit : 'a
    ; w_rewind : 'a
    ; w_watch : 'a
    ; n_push : 'a
    ; n_data : 'a [@bits 4]
    ; n_take : 'a
    ; n_commit : 'a
    ; n_rewind : 'a
    ; n_watch : 'a
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t = { ok : 'a } [@@deriving hardcaml]
end

let check
  ~spec ~word ~depth ~data_out ~level ~available ~room:shown_room ~has_data ~has_room
  ~(m : Block.monitor) ~push ~data ~take ~commit ~rewind ~watch
  =
  let bits = width level in
  let entries = (word + 15) / 16 in
  let entry_bits e = Int.min 16 (word - (16 * e)) in
  let implies a b = ~:a |: b in
  (* slot head + n *)
  let at n =
    let s = uresize m.head (bits + 1) +: uresize n (bits + 1) in
    sel_bottom (mux2 (s >=:. depth) (s -:. depth) s) (width m.head)
  in
  let count = wire bits and used = wire bits in
  let j = wire (width m.wj) and lost = wire 1 in
  let first = j ==:. 0 in
  let open_ = ~:first &: ~:lost in
  let room = of_int ~width:bits depth -: count -: uresize open_ bits in
  let accepted = push &: mux2 first (room <>:. 0) ~:lost in
  let last = j ==:. entries - 1 in
  let completed = accepted &: last in
  if entries > 1
  then (
    j <== reg spec ~enable:push (mux2 last (zero (width j)) (j +:. 1));
    lost <== reg spec ~enable:(push &: first) ~:accepted)
  else (
    j <== zero (width j);
    lost <== gnd);
  let took = take &: (used <: count) in
  let after = used +: uresize took bits in
  let removed = mux2 (commit &: ~:rewind) after (zero bits) in
  used <== reg spec (mux2 (commit |: rewind) (zero bits) after);
  count <== reg spec (count +: uresize completed bits -: removed);
  (* the watched word *)
  let filling = wire 1 and held = wire 1 and ahead = wire bits in
  let capture = watch &: ~:filling &: ~:held &: accepted &: first in
  let writing = (capture |: filling) &: accepted in
  let saved =
    concat_lsb
      (List.init entries ~f:(fun e ->
         reg spec ~enable:(writing &: (j ==:. e)) (sel_bottom data (entry_bits e))))
  in
  let done_ = writing &: last in
  filling <== reg spec ((capture |: filling) &: ~:done_);
  held <== reg spec (done_ |: (held &: (ahead >=: removed)));
  ahead <== reg spec (mux2 done_ (count -: removed) (ahead -: removed));
  let tail_slot = mux m.tail m.slots in
  let entries_ok =
    List.init entries ~f:(fun e ->
      let lo = 16 * e in
      let hi = lo + entry_bits e - 1 in
      implies (filling &: (j >:. e)) (select tail_slot hi lo ==: select saved hi lo))
    |> List.fold ~init:vdd ~f:( &: )
  in
  let name n s = s -- Printf.sprintf "ok_w%d_%s" word n in
  List.fold
    ~init:vdd
    ~f:( &: )
    [ name "1_counts"
        ((level ==: count)
         &: (count <=:. depth)
         &: (used <=: count)
         &: (available ==: count -: used)
         &: (shown_room ==: room)
         &: (has_data ==: (count <>:. 0))
         &: (has_room ==: (room <>:. 0)))
    ; name "2_order"
        (implies held (ahead <: count) &: implies (held &: (ahead ==: used)) (data_out ==: saved))
    ; name "h_writer"
        ((m.wj ==: j)
         &: implies ~:first (m.drop ==: lost)
         &: implies open_ (count <:. depth)
         &: implies filling (~:lost &: ~:first &: (count <:. depth)))
    ; name "h_watch"
        (~:(filling &: held) &: entries_ok &: implies held (mux (at ahead) m.slots ==: saved))
    ; name "h_ptrs" ((m.head <:. depth) &: (m.tail ==: at count) &: (m.cursor ==: at used))
    ]
;;

let create (i : _ I.t) : _ O.t =
  let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
  let w, wm =
    Wide.create_with_monitor
      { clock = i.clock; clear = i.clear; push = i.w_push; data_in = i.w_data; take = i.w_take
      ; commit = i.w_commit; rewind = i.w_rewind }
  in
  let n, nm =
    Narrow.create_with_monitor
      { clock = i.clock; clear = i.clear; push = i.n_push; data_in = i.n_data; take = i.n_take
      ; commit = i.n_commit; rewind = i.n_rewind }
  in
  { O.ok =
      check ~spec ~word:20 ~depth:3 ~data_out:w.data_out ~level:w.level ~available:w.available
        ~room:w.room ~has_data:w.has_data ~has_room:w.has_room ~m:wm ~push:i.w_push ~data:i.w_data
        ~take:i.w_take ~commit:i.w_commit ~rewind:i.w_rewind ~watch:i.w_watch
      &: check ~spec ~word:4 ~depth:5 ~data_out:n.data_out ~level:n.level ~available:n.available
           ~room:n.room ~has_data:n.has_data ~has_room:n.has_room ~m:nm ~push:i.n_push
           ~data:i.n_data ~take:i.n_take ~commit:i.n_commit ~rewind:i.n_rewind ~watch:i.n_watch
  }
;;
