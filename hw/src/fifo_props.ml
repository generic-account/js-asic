(* Properties of [Fifo], for a FIFO of depth 5 (not a power of two) and
   width 4. All inputs are free; [ok] must be 1 in every cycle after the
   first ([clear] is held in cycle 0).

   A model counts the words: [count] goes up on a push and down on a pop,
   with the push and pop rules of the spec written again from [count].
   1. Level and flags: level = count <= depth, has_data = (count <> 0),
      has_room = (count <> depth). (So no overflow and no underflow: a
      push to a full FIFO and a pop from an empty one change nothing.)
   2. Order: the free input [watch] picks one pushed word (the first push
      done while [watch] is high and no word is watched). The model
      remembers it and how many words are [ahead] of it, and counts that
      down on each pop. When [ahead] reaches 0 the word must be at
      [data_out] with [has_data] high, and the next pop removes it.
      For k-induction this is stated for the slot itself: the watched
      word is always in slot [ahead] (slot 0 is [data_out]). *)
open! Base

(* Our [Fifo], named before [open Hardcaml], whose own [Fifo] would hide it. *)
module Block = Fifo
open Hardcaml
open Signal

let name = "fifo_props"
let width = 4
let depth = 5

module F = Block.Make (struct
    let width = width
    let depth = depth
  end)

module I = struct
  type 'a t =
    { clock : 'a
    ; clear : 'a
    ; push : 'a
    ; data_in : 'a [@bits width]
    ; pop : 'a
    ; watch : 'a
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t = { ok : 'a } [@@deriving hardcaml]
end

let create (i : _ I.t) : _ O.t =
  let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
  let fifo, slots =
    F.create_with_slots
      { F.I.clock = i.clock; clear = i.clear; push = i.push; data_in = i.data_in; pop = i.pop }
  in
  let bits = F.level_bits in
  (* the model *)
  let count = wire bits in
  let popped = i.pop &: (count <>:. 0) in
  let pushed = i.push &: ((count <>:. depth) |: popped) in
  count <== reg spec (count +: uresize pushed bits -: uresize popped bits);
  let level_ok =
    (fifo.level ==: count)
    &: (count <=:. depth)
    &: (fifo.has_data ==: (count <>:. 0))
    &: (fifo.has_room ==: (count <>:. depth))
  in
  (* the watched word *)
  let armed = wire 1 in
  let ahead = wire bits in
  let capture = i.watch &: ~:armed &: pushed in
  let leaves = armed &: popped &: (ahead ==:. 0) in
  let watched = reg spec ~enable:capture i.data_in in
  armed <== reg spec (capture |: (armed &: ~:leaves));
  ahead
  <== reg
        spec
        (mux2
           capture
           (count -: uresize popped bits)
           (mux2 (armed &: popped) (ahead -:. 1) ahead));
  let order_ok =
    ~:armed
    |: ((ahead <: count)
        &: (mux ahead slots ==: watched)
        &: ((ahead <>:. 0) |: (fifo.has_data &: (fifo.data_out ==: watched))))
  in
  { O.ok = level_ok &: order_ok }
;;
