(* Synchronous FIFO of [depth] words of [width] bits, built on flops.
   Parameters (functor [Make]): [width] >= 1, [depth] 2..16.

   Inputs
     push     add [data_in] at the back
     data_in  the word to add
     pop      remove the front word
   Outputs (all registers)
     data_out  the front (oldest) word, shown ahead: valid whenever
               [has_data], without a pop
     has_data  level <> 0
     has_room  level <> depth
     level     number of words held, 0..depth

   Each cycle:
     - a pop is done if [has_data]; otherwise it is ignored;
     - a push is done if [has_room], or if a pop is done in the same cycle
       (when full, push and pop together replace the front word by the
       next one and add [data_in] at the back: level stays [depth]);
       otherwise it is ignored (the word is dropped);
     - when empty, push and pop together only push (the pop is ignored:
       there was nothing to pop), so level becomes 1;
     - the results show in the outputs in the next cycle.
   [clear] empties the FIFO (level 0, has_data 0, has_room 1).

   Implementation: a shift register. Slot 0 is the front ([data_out]);
   slots 0..level-1 hold the words, oldest first. A pop shifts every slot
   down by one; a push writes slot [level] (or [level-1] when popping in
   the same cycle). Slots at and above [level] hold don't-care values. *)
open! Base
open Hardcaml
open Signal

module type Config = sig
  val width : int
  val depth : int
end

module Make (Config : Config) = struct
  let width = Config.width
  let depth = Config.depth

  let () =
    if width < 1 then raise_s [%message "Fifo: width must be >= 1" (width : int)];
    if depth < 2 || depth > 16
    then raise_s [%message "Fifo: depth must be 2..16" (depth : int)]
  ;;

  let level_bits = num_bits_to_represent depth

  module I = struct
    type 'a t =
      { clock : 'a
      ; clear : 'a
      ; push : 'a
      ; data_in : 'a [@bits width]
      ; pop : 'a
      }
    [@@deriving hardcaml]
  end

  module O = struct
    type 'a t =
      { data_out : 'a [@bits width]
      ; has_data : 'a
      ; has_room : 'a
      ; level : 'a [@bits level_bits]
      }
    [@@deriving hardcaml]
  end

  (* The outputs, plus the slots (front first), for the properties. *)
  let create_with_slots (i : _ I.t) =
    let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
    let level = wire level_bits in
    let slots = List.init depth ~f:(fun _ -> wire width) in
    let do_pop = i.pop &: (level <>:. 0) in
    let do_push = i.push &: ((level <>:. depth) |: do_pop) in
    let push_slot = mux2 do_pop (level -:. 1) level in
    let next_slot k =
      let kept =
        if k + 1 < depth
        then mux2 do_pop (List.nth_exn slots (k + 1)) (List.nth_exn slots k)
        else List.nth_exn slots k
      in
      mux2 (do_push &: (push_slot ==:. k)) i.data_in kept
    in
    List.iteri slots ~f:(fun k slot -> slot <== reg spec (next_slot k));
    let next_level = level +: uresize do_push level_bits -: uresize do_pop level_bits in
    level <== reg spec next_level;
    let o =
      { O.data_out = List.hd_exn slots
      ; has_data = reg spec (next_level <>:. 0)
      ; has_room = reg (Reg_spec.override spec ~clear_to:vdd) (next_level <>:. depth)
      ; level
      }
    in
    o, slots
  ;;

  let create i = fst (create_with_slots i)
end
