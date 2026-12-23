(* Pin sharing: puts the engines' pins on the chip's physical pins and
   combines their drives by the pin's kind, as the protocol language's
   programs say (dsl/src/proto.mli: place, pin kinds, chip ~copies).

   Physical pins, numbered 0..23:
     0..7    ui 0..7    input only
     8..15   uo 0..7    output only (always driven: no enable)
     16..23  uio 0..7   bidirectional (value + enable)
   The 16 drivable pins (uo, uio) are also numbered d = 0..15 (uo i is d = i,
   uio i is d = 8 + i): drivable pin d is physical pin 8 + d.
   ui_in and uio_in pass through a 2-flop synchronizer: the chip sees every
   pin's level 2 cycles late. A uo pin's level reads 0 (uo pins are not
   read); so do the unused numbers 24..31.

   Engine pins. Engine e has [engine_pins] pins (N); engine pin k = e*N + j
   is pin j of engine e. Per engine pin the engine gives a value and an
   enable ([engine_value], [engine_enable]: bit j of engine e's word) and
   gets back [engine_level] bit j: the synchronized level of the physical
   pin it is bound to (0 if unbound).

   Resolution, per drivable pin d, every cycle:
     1. Engine drive, from the bound engine pins whose enable is 1:
        - open-drain: an enabled driver pulls low: value 0, enable 1 if any
          is enabled. An open-drain driver's value is ignored (it can only
          pull low; the DSL's [released] is enable 0).
        - push-pull: the enabled driver drives (value, enable 1). If two or
          more are enabled, the lowest engine pin number k (so the lowest
          engine) wins, and the pin's sticky conflict flag sets.
     2. Copy: if no engine drives the pin (no bound engine pin enabled) and
        the pin has a copy, the copy drives:
        - follow drive set: the source's engine drive (step 1, before the
          output register, so both pins change in the same cycle; released
          when the source is). A source with no engine drive (a ui pin, or
          24..31) is released. Taking the source's engine drive, not its
          own copy, is what keeps copies from looping.
        - follow drive clear: the source's synchronized level, enable 1
          (it lands 3 cycles after the source pin: 2 synchronizer flops + 1).
        The invert bit inverts the copy's value (never its enable).
     3. Kind: on an open-drain pin a drive of 1 releases (enable 0); so an
        open-drain pin is never driven high, whatever its copy does.
     4. Pins, registered (1 cycle): a uio pin outputs the value and the
        enable (value 0 when released). A uo pin has no enable: it outputs
        the value; released shows 1 on an open-drain uo pin (the DSL allows
        open-drain there only as a copy destination, where it is not read)
        and 0 on a push-pull one.
   So the pins follow the engines 1 cycle later.

   Registers (byte offsets from [base]; unlisted offsets read 0, writes to
   them do nothing; reads show the byte at [addr] one cycle later, with no
   side effect, see Reg_bus):
     0x00 + k   binding of engine pin k (k < E*N <= 64):
                  bit 7     bound
                  bits 4:0  physical pin 0..23 (24..31: bound to nothing)
                  bits 6:5  not stored, read 0
     0x40 + d   copy onto drivable pin d:
                  bit 7     copy on
                  bit 6     invert
                  bit 5     follow drive (the compiler sets it when an engine
                            can drive the source)
                  bits 4:0  source, physical pin 0..23
     0x50       kinds of uo 0..7 (bit i = uo i):   1 open-drain, 0 push-pull
     0x51       kinds of uio 0..7 (bit i = uio i), same
     0x52       conflict flags of uo 0..7 (bit i = uo i), sticky
     0x53       conflict flags of uio 0..7, sticky
                Writing 1 to a flag clears it (a conflict in the same cycle
                sets it again). The DSL only shares push-pull pins on uio,
                but the unit checks every drivable pin the same way.
   After [clear] every register is 0: nothing bound, no copies, every pin
   push-pull, so every pin is 0 and not enabled. *)
open! Base
open Hardcaml
open Signal

module type Config = sig
  val engines : int (* 1..8; the chip uses 2 *)
  val engine_pins : int (* N, pins per engine; the chip uses 8; E*N <= 64 *)
  val base : int (* register bus address of offset 0 *)
end

let drivable_pins = 16
let copy_offset = 0x40
let kinds_offset = 0x50
let conflicts_offset = 0x52
let size = 0x54

(* A physical pin, for the OCaml-side helpers (not hardware). *)
module Phys = struct
  type t =
    | Ui of int
    | Uo of int
    | Uio of int

  let number = function
    | Ui i -> i
    | Uo i -> 8 + i
    | Uio i -> 16 + i
  ;;

  let drivable = function
    | Ui i -> raise_s [%message "Pin_share.Phys: ui pins are not drivable" (i : int)]
    | Uo i -> i
    | Uio i -> 8 + i
  ;;
end

type kind =
  | Open_drain
  | Push_pull

(* A drive: a value and an enable, 1 bit each. *)
type drive =
  { value : Signal.t
  ; enable : Signal.t
  }

let released = { value = gnd; enable = gnd }
let choose sel a b = { value = mux2 sel a.value b.value; enable = mux2 sel a.enable b.enable }

(* The configuration, as stored. *)
type binding =
  { bound : Signal.t
  ; pin : Signal.t (* 5 bits *)
  }

type copy =
  { on : Signal.t
  ; invert : Signal.t
  ; follow : Signal.t
  ; source : Signal.t (* 5 bits *)
  }

type config =
  { bindings : binding list (* per engine pin k *)
  ; copies : copy list (* per drivable pin d *)
  ; open_drain : Signal.t (* 16 bits, bit d *)
  }

module Make (Config : Config) = struct
  let engines = Config.engines
  let engine_pins = Config.engine_pins
  let base = Config.base
  let total_pins = engines * engine_pins

  let () =
    if engines < 1 || engines > 8 || engine_pins < 1 || total_pins > 64
    then
      raise_s
        [%message
          "Pin_share: engines must be 1..8, engine_pins >= 1, engines * engine_pins <= 64"
            (engines : int)
            (engine_pins : int)]
  ;;

  module I = struct
    type 'a t =
      { clock : 'a
      ; clear : 'a
      ; engine_value : 'a list [@length engines] [@bits engine_pins]
      ; engine_enable : 'a list [@length engines] [@bits engine_pins]
      ; ui_in : 'a [@bits 8]
      ; uio_in : 'a [@bits 8]
      ; bus : 'a Reg_bus.Master.t [@rtlprefix "bus_"]
      }
    [@@deriving hardcaml]
  end

  module O = struct
    type 'a t =
      { engine_level : 'a list [@length engines] [@bits engine_pins]
      ; uo_out : 'a [@bits 8]
      ; uio_out : 'a [@bits 8]
      ; uio_oe : 'a [@bits 8]
      ; bus : 'a Reg_bus.Slave.t [@rtlprefix "bus_"]
      }
    [@@deriving hardcaml]
  end

  (* OCaml helpers (not hardware): the bus writes, (address, byte), for a
     placement. *)
  let bind ~engine ~pin phys = [ base + (engine * engine_pins) + pin, 0x80 lor Phys.number phys ]

  let copy ?(inverted = false) ?(follow = false) ~from dest =
    let byte =
      0x80
      lor (if inverted then 0x40 else 0)
      lor (if follow then 0x20 else 0)
      lor Phys.number from
    in
    [ base + copy_offset + Phys.drivable dest, byte ]
  ;;

  (* Both kind bytes: the pins listed as open-drain, every other pin push-pull. *)
  let kinds open_drain_pins =
    let mask =
      List.fold open_drain_pins ~init:0 ~f:(fun acc p -> acc lor (1 lsl Phys.drivable p))
    in
    [ base + kinds_offset, mask land 0xFF; base + kinds_offset + 1, mask lsr 8 ]
  ;;

  (* What the properties look at. *)
  type state =
    { config : config
    ; sticky : Signal.t (* 16 bits, bit d *)
    ; bytes : Signal.t list (* the [size] register bytes, as read back *)
    }

  (* -- configuration -- *)

  let stored spec (bus : _ Reg_bus.Master.t) ~offset k bits =
    reg spec ~enable:(bus.write &: (offset ==:. k)) bits
  ;;

  let binding spec bus ~offset k =
    let b = stored spec bus ~offset k (bus.wdata.:(7) @: bus.wdata.:[4, 0]) in
    { bound = b.:(5); pin = b.:[4, 0] }
  ;;

  let copy_config spec bus ~offset d =
    let b = stored spec bus ~offset (copy_offset + d) bus.wdata in
    { on = b.:(7); invert = b.:(6); follow = b.:(5); source = b.:[4, 0] }
  ;;

  let configure spec bus ~offset =
    { bindings = List.init total_pins ~f:(binding spec bus ~offset)
    ; copies = List.init drivable_pins ~f:(copy_config spec bus ~offset)
    ; open_drain =
        stored spec bus ~offset (kinds_offset + 1) bus.wdata
        @: stored spec bus ~offset kinds_offset bus.wdata
    }
  ;;

  (* -- the rules -- *)

  (* Every physical pin's level, 2 flops late: 32 bits by pin number (uo
     pins and 24..31 read 0). *)
  let levels spec (i : _ I.t) =
    (* named, so that a simulation can preset the pins' history *)
    let sync name x = reg spec (reg spec x -- (name ^ "_sync1")) -- (name ^ "_sync2") in
    concat_lsb [ sync "ps_ui" i.ui_in; zero 8; sync "ps_uio" i.uio_in; zero 8 ]
  ;;

  let level_of levels pin = mux pin (bits_lsb levels)

  (* What engine pin k reads: its pin's level, 0 if unbound. *)
  let engine_level levels (b : binding) = b.bound &: level_of levels b.pin

  (* The drives of the engine pins bound to drivable pin d, by k. *)
  let drivers config ~values ~enables d =
    List.map3_exn config.bindings values enables ~f:(fun b value enable ->
      { value; enable = enable &: b.bound &: (b.pin ==:. 8 + d) })
  ;;

  (* Open-drain: any enabled driver pulls low. *)
  let open_drain_drive drivers =
    { value = gnd; enable = reduce ~f:( |: ) (List.map drivers ~f:(fun d -> d.enable)) }
  ;;

  (* Push-pull: the lowest enabled driver drives. *)
  let push_pull_drive drivers =
    List.fold_right drivers ~init:released ~f:(fun d rest -> choose d.enable d rest)
  ;;

  (* Two or more push-pull drivers enabled. *)
  let conflict drivers =
    let _any, two =
      List.fold drivers ~init:(gnd, gnd) ~f:(fun (any, two) d ->
        any |: d.enable, two |: (any &: d.enable))
    in
    two
  ;;

  let engine_drive ~open_drain drivers =
    choose open_drain (open_drain_drive drivers) (push_pull_drive drivers)
  ;;

  (* The copy's drive; [engine_drives] by drivable pin. *)
  let copy_drive (c : copy) ~levels ~engine_drives =
    let source_drive =
      (* by pin number: ui 0..7 and 24..31 have no engine drive *)
      let none = List.init 8 ~f:(fun _ -> released) in
      let by_pin = none @ engine_drives @ none in
      let pick f = mux c.source (List.map by_pin ~f) in
      { value = pick (fun d -> d.value); enable = pick (fun d -> d.enable) }
    in
    let level = { value = level_of levels c.source; enable = vdd } in
    let d = choose c.follow source_drive level in
    { value = d.value ^: c.invert; enable = d.enable &: c.on }
  ;;

  (* An engine that drives overrides the copy. *)
  let pick ~engine ~copy = choose engine.enable engine copy

  (* Open-drain: a drive of 1 releases. *)
  let apply_kind ~open_drain d =
    { value = d.value &: ~:open_drain; enable = d.enable &: ~:(open_drain &: d.value) }
  ;;

  (* What the pin outputs while released: 1 on an open-drain uo pin, else 0. *)
  let pin_value ~is_uo ~open_drain d =
    mux2 d.enable d.value (if is_uo then open_drain else gnd)
  ;;

  (* -- the unit -- *)

  let create_with_state (i : _ I.t) =
    let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
    let bus = i.bus in
    let offset = bus.addr -:. base in
    let config = configure spec bus ~offset in
    let levels = levels spec i in
    let values = List.concat_map i.engine_value ~f:bits_lsb in
    let enables = List.concat_map i.engine_enable ~f:bits_lsb in
    let drivers = List.init drivable_pins ~f:(drivers config ~values ~enables) in
    let open_drain d = config.open_drain.:(d) in
    let engine_drives =
      List.mapi drivers ~f:(fun d ds -> engine_drive ~open_drain:(open_drain d) ds)
    in
    let pins =
      List.mapi engine_drives ~f:(fun d engine ->
        let copy = copy_drive (List.nth_exn config.copies d) ~levels ~engine_drives in
        let drive = apply_kind ~open_drain:(open_drain d) (pick ~engine ~copy) in
        pin_value ~is_uo:(d < 8) ~open_drain:(open_drain d) drive, drive.enable)
    in
    let value = concat_lsb (List.map pins ~f:fst) in
    let enable = concat_lsb (List.map pins ~f:snd) in
    (* sticky conflicts (push-pull only); the host writes 1s to clear *)
    let conflicts =
      concat_lsb (List.mapi drivers ~f:(fun d ds -> conflict ds &: ~:(open_drain d)))
    in
    let cleared =
      let w k = mux2 (bus.write &: (offset ==:. k)) bus.wdata (zero 8) in
      w (conflicts_offset + 1) @: w conflicts_offset
    in
    let sticky = wire drivable_pins in
    sticky <== reg spec ((sticky &: ~:cleared) |: conflicts);
    (* register reads *)
    let bytes =
      List.init size ~f:(fun k ->
        if k < total_pins
        then (
          let b = List.nth_exn config.bindings k in
          b.bound @: zero 2 @: b.pin)
        else if k >= copy_offset && k < copy_offset + drivable_pins
        then (
          let c = List.nth_exn config.copies (k - copy_offset) in
          concat_msb [ c.on; c.invert; c.follow; c.source ])
        else if k = kinds_offset
        then config.open_drain.:[7, 0]
        else if k = kinds_offset + 1
        then config.open_drain.:[15, 8]
        else if k = conflicts_offset
        then sticky.:[7, 0]
        else if k = conflicts_offset + 1
        then sticky.:[15, 8]
        else zero 8)
    in
    let read_byte =
      mux2
        (offset.:[15, 7] ==:. 0)
        (mux offset.:[6, 0] (bytes @ List.init (128 - size) ~f:(fun _ -> zero 8)))
        (zero 8)
    in
    let o =
      { O.engine_level =
          List.chunks_of
            (List.map config.bindings ~f:(engine_level levels))
            ~length:engine_pins
          |> List.map ~f:concat_lsb
      ; uo_out = reg spec value.:[7, 0]
      ; uio_out = reg spec value.:[15, 8]
      ; uio_oe = reg spec enable.:[15, 8]
      ; bus = { rdata = reg spec read_byte }
      }
    in
    o, { config; sticky; bytes }
  ;;

  let create i = fst (create_with_state i)
end
