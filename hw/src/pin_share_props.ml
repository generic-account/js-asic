(* Properties of [Pin_share] with 2 engines of 8 pins at base 0x0200. All
   inputs are free (engines, pins, register bus, clear); [ok] must be 1 in
   every cycle after the first ([clear] is held in cycle 0). "Was" means in
   the previous cycle, with [clear] low then; drivers are restated here from
   the stored bindings, not taken from the unit's resolution.

   1. Off until configured: while no bus write has hit a configuration
      register (offsets 0x00..0x51) since the last [clear], every register
      reads 0, nothing is enabled, every pin is 0 and every engine pin
      reads 0.
   2. Push-pull, one driver's value: if pin d was push-pull and engine pin
      k was the lowest enabled engine pin bound to it, the pin now shows k's
      value from then (and a uio pin is enabled).
   3. Open-drain is never driven high: a uio pin that was open-drain is not
      now enabled with value 1.
   4. Conflicts stick: if pin d was push-pull with two or more enabled
      engine pins bound to it, its conflict flag is now set; a set flag
      stays set until [clear] or a host write of 1 to it.
   5. Copies of driven pins: if push-pull pin d had a copy on with follow
      drive from drivable pin s, and no enabled engine pin was bound to d,
      then d now shows s's engine drive from then (lowest enabled driver if
      s was push-pull, low if any if open-drain, else released): a uio pin
      the same enable, and the value inverted if set whenever enabled; a uo
      pin the value (inverted if set) when enabled, else 0. *)
open! Base
open Hardcaml
open Signal

let name = "pin_share_props"
let base = 0x0200

module P = Pin_share.Make (struct
    let engines = 2
    let engine_pins = 8
    let base = base
  end)

module I = P.I

module O = struct
  type 'a t = { ok : 'a } [@@deriving hardcaml]
end

let all signals = List.fold signals ~init:vdd ~f:( &: )
let any signals = List.fold signals ~init:gnd ~f:( |: )
let implies a b = ~:a |: b

let create (i : _ I.t) : _ O.t =
  let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
  (* previous-cycle values: no clear, so [prev i.clear] is 1 in cycle 1 *)
  let prev x = reg (Reg_spec.create ~clock:i.clock ()) x in
  let was x = prev x &: ~:(prev i.clear) in
  let o, state = P.create_with_state i in
  let config = state.config in
  let offset = i.bus.addr -:. base in
  let out d = if d < 8 then o.uo_out.:(d) else o.uio_out.:(d - 8) in
  let oe d = if d < 8 then vdd else o.uio_oe.:(d - 8) in
  let push_pull d = ~:(config.open_drain.:(d)) in
  (* engine pins, by k *)
  let values = List.concat_map i.engine_value ~f:bits_lsb in
  let enables = List.concat_map i.engine_enable ~f:bits_lsb in
  let engine_pins = List.range 0 P.total_pins in
  let pins = List.range 0 Pin_share.drivable_pins in
  (* tables, built once (signals are not shared otherwise) *)
  let table f = Array.of_list (List.map engine_pins ~f:(fun k -> Array.of_list (List.map pins ~f:(f k)))) in
  let driving =
    table (fun k d ->
      let b = List.nth_exn config.bindings k in
      List.nth_exn enables k &: b.bound &: (b.pin ==:. 8 + d))
  in
  let driving k d = driving.(k).(d) in
  let driven = Array.of_list (List.map pins ~f:(fun d -> any (List.map engine_pins ~f:(fun k -> driving k d)))) in
  let driven d = driven.(d) in
  (* k is the lowest engine pin driving d *)
  let first =
    table (fun k d -> driving k d &: ~:(any (List.map (List.range 0 k) ~f:(fun j -> driving j d))))
  in
  let first k d = first.(k).(d) in
  let two_drivers d =
    any
      (List.concat_map engine_pins ~f:(fun k ->
         List.map (List.range 0 k) ~f:(fun j -> driving j d &: driving k d)))
  in
  (* 1 *)
  let configured = wire 1 in
  configured
  <== reg spec (configured |: (i.bus.write &: (offset <:. Pin_share.conflicts_offset)));
  let off_ok =
    configured
    |: (all (List.map state.bytes ~f:(fun b -> b ==:. 0))
        &: (o.uio_oe ==:. 0)
        &: (o.uio_out ==:. 0)
        &: (o.uo_out ==:. 0)
        &: all (List.map o.engine_level ~f:(fun l -> l ==:. 0)))
  in
  (* 2 *)
  let push_pull_ok =
    all
      (List.concat_map pins ~f:(fun d ->
         List.map engine_pins ~f:(fun k ->
           implies
             (was (push_pull d &: first k d))
             (out d ==: prev (List.nth_exn values k) &: oe d))))
  in
  (* 3 *)
  let open_drain_ok =
    all
      (List.map (List.range 8 16) ~f:(fun d ->
         implies (was config.open_drain.:(d)) ~:(oe d &: out d)))
  in
  (* 4 *)
  let conflict_set =
    all
      (List.map pins ~f:(fun d ->
         implies (was (push_pull d &: two_drivers d)) state.sticky.:(d)))
  in
  let host_cleared =
    let w k = mux2 (i.bus.write &: (offset ==:. k)) i.bus.wdata (zero 8) in
    w (Pin_share.conflicts_offset + 1) @: w Pin_share.conflicts_offset
  in
  let kept = prev state.sticky &: ~:(prev host_cleared) &: ~:(repeat (prev i.clear) 16) in
  let conflict_ok = conflict_set &: ((kept &: ~:(state.sticky)) ==:. 0) in
  (* 5 *)
  (* source s's engine drive in the previous cycle *)
  let was_drive =
    Array.of_list
      (List.map pins ~f:(fun s ->
         let od = config.open_drain.:(s) in
         let pp_value =
           any (List.map engine_pins ~f:(fun k -> first k s &: List.nth_exn values k))
         in
         prev (mux2 od gnd pp_value), prev (driven s)))
  in
  let copy_ok =
    all
      (List.concat_map pins ~f:(fun d ->
         let c = List.nth_exn config.copies d in
         let copying = was (push_pull d &: c.on &: c.follow &: ~:(driven d)) in
         let was_source = prev c.source in
         let was_invert = prev c.invert in
         List.map pins ~f:(fun s ->
           let value, enable = was_drive.(s) in
           let copied = value ^: was_invert in
           let shows =
             if d < 8
             then out d ==: (enable &: copied)
             else oe d ==: enable &: implies enable (out d ==: copied)
           in
           implies (copying &: (was_source ==:. 8 + s)) shows)))
  in
  { O.ok = off_ok &: push_pull_ok &: open_drain_ok &: conflict_ok &: copy_ok }
;;
