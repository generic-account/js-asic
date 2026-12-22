(* Properties of [Pin_share] with 4 engines at base 0x0200. All inputs are
   free (engines, pins, register bus, clear); [ok] must be 1 in every
   cycle after the first ([clear] is held in cycle 0).

   1. Off until configured: while no bus write has hit a pin register
      (offsets 0x000..0x0FF) since the last [clear], every pin register
      reads 0, nothing is enabled, every pin is 0, no conflict is shown
      and the sticky conflict register is 0.
   2. drive_from: for every pin p and engine e, if pin p's registers held
      [Policy.drive_from e] in the previous cycle (and [clear] was low),
      the pin now shows engine e's value for p from the previous cycle,
      and for a uio pin its output enable shows engine e's enable.
   3. Conflicts stick: a conflict shown on pin p ([conflict] bit p) has
      set sticky bit p, and a sticky bit stays set until [clear] or a
      host write of 1 to it. *)
open! Base
open Hardcaml
open Signal

let name = "pin_share_props"
let engines = 4
let base = 0x0200

module P = Pin_share.Make (struct
    let engines = engines
    let base = base
  end)

module I = P.I

module O = struct
  type 'a t = { ok : 'a } [@@deriving hardcaml]
end

let all signals = List.fold signals ~init:vdd ~f:( &: )

(* Does pin [pin] hold [policy] (its 10 bytes)? *)
let holds (state : P.State.t) ~pin policy =
  all
    (List.map2_exn
       (List.nth_exn state.pin_bytes pin)
       (Pin_share.Policy.bytes policy)
       ~f:(fun byte expected -> byte ==:. expected))
;;

let create (i : _ I.t) : _ O.t =
  let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
  (* previous-cycle values: no clear, so [prev i.clear] is 1 in cycle 1 *)
  let prev x = reg (Reg_spec.create ~clock:i.clock ()) x in
  let o, state = P.create_with_state i in
  let offset = i.bus.addr -:. base in
  let pins_out = o.uio_out @: o.uo_out in
  (* 1 *)
  let configured = wire 1 in
  configured <== reg spec (configured |: (i.bus.write &: (offset <:. 0x100)));
  let off_ok =
    configured
    |: (all (List.map (List.concat state.pin_bytes) ~f:(fun b -> b ==:. 0))
        &: (o.uio_oe ==:. 0)
        &: (pins_out ==:. 0)
        &: (o.conflict ==:. 0)
        &: (state.sticky ==:. 0))
  in
  (* 2 *)
  let follows ~pin ~engine =
    let value = List.nth_exn i.engine_value engine in
    let enable = List.nth_exn i.engine_enable engine in
    let was_set = prev (holds state ~pin (Pin_share.Policy.drive_from engine)) in
    let value_ok = pins_out.:(pin) ==: prev value.:(pin) in
    let enable_ok = if pin < 8 then vdd else o.uio_oe.:(pin - 8) ==: prev enable.:(pin) in
    ~:(was_set &: ~:(prev i.clear)) |: (value_ok &: enable_ok)
  in
  let drive_ok =
    all
      (List.concat_map (List.range 0 Pin_share.pins) ~f:(fun pin ->
         List.map (List.range 0 engines) ~f:(fun engine -> follows ~pin ~engine)))
  in
  (* 3 *)
  let host_cleared =
    mux2 (i.bus.write &: (offset ==:. 0x101)) i.bus.wdata (zero 8)
    @: mux2 (i.bus.write &: (offset ==:. 0x100)) i.bus.wdata (zero 8)
  in
  let kept = prev state.sticky &: ~:(prev host_cleared) &: ~:(repeat (prev i.clear) 16) in
  let sticky_ok =
    ((o.conflict &: ~:(state.sticky)) ==:. 0) &: ((kept &: ~:(state.sticky)) ==:. 0)
  in
  { O.ok = off_ok &: drive_ok &: sticky_ok }
;;
