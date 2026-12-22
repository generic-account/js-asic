(* Pin sharing: decides every drivable pin's value and output enable from
   the engines' requests and the pins, by a small run-time configured
   lookup per pin.

   Pins. Drivable pin p (0..15): p 0..7 is uo_out[p] (output only), p 8..15
   is uio[p-8] (bidirectional). Input pin i (0..15): i 0..7 is ui_in[i],
   i 8..15 is uio_in[i-8].

   Inputs
     engine_value[e], engine_enable[e]   (e < [engines], 16 bits each)
             what engine e asks for on every drivable pin: bit p is
             its value / enable for pin p
     ui_in, uio_in   the pins, asynchronous
     bus     register bus, decoding [base] .. [base] + 0x101
   Outputs (all registers)
     pins_in   the input pins after a 2-flop synchronizer (bit i = input
               pin i): pins are seen 2 cycles late. The engines read these.
     uo_out, uio_out, uio_oe   the pins
     conflict  bit p: pin p's lookup gave a conflict in the last cycle
               (the engines turn it into a bus-conflict error)
     bus       register bus read data

   Per drivable pin p, every cycle:
     4 selectors each pick one bit (a "source"):
       constant 0, engine e's value or enable for pin p, or any input
       pin from [pins_in];
     idx = the 4 picked bits, selector 0 as bit 0 (0..15);
     value[idx], enable[idx], conflict[idx] from three 16-entry tables;
     next cycle: pin p shows value[idx]; for uio pins uio_oe shows
     enable[idx] (uo pins ignore enable[idx]); conflict[p] shows
     conflict[idx], and conflict[idx] sets bit p of the sticky conflict
     register.
   So the pins follow the engines 1 cycle later, and the input pins 3
   cycles later (2 synchronizer flops + 1).

   Registers (byte offsets from [base]; unlisted offsets read 0, writes
   to them do nothing):
     0x10*p + 0..3   selector 0..3 of pin p:
                       0x00         constant 0
                       0x40 + e     engine e's value for pin p
                       0x80 + e     engine e's enable for pin p
                       0xC0 + i     input pin i (pins_in bit i)
                     bits 5:4 are not stored (read 0); an engine number
                     e >= [engines] selects constant 0.
     0x10*p + 4, 5   value table: byte 4 holds entries 0..7 (entry k in
                     bit k), byte 5 entries 8..15
     0x10*p + 6, 7   enable table, same layout
     0x10*p + 8, 9   conflict table, same layout
     0x100, 0x101    sticky conflict register, bits 0..7 and 8..15 (bit
                     p = pin p); writing 1 to a bit clears it (a conflict
                     in the same cycle sets it again)
   After [clear] every register is 0: every selector picks constant 0,
   every table entry is 0, so every pin is 0 and not enabled. Reads show
   the byte at [addr] one cycle later (see Reg_bus). *)
open! Base
open Hardcaml
open Signal

module type Config = sig
  val engines : int (* 1..16; the chip uses 4 *)
  val base : int (* register bus address of offset 0 *)
end

let pins = 16

(* OCaml helper (not hardware): the register bytes for common policies. *)
module Policy = struct
  type source =
    | Zero
    | Value of int (* engine e's value for this pin *)
    | Enable of int (* engine e's enable for this pin *)
    | Input of int (* input pin i *)

  type t =
    { sources : source list (* selector 0 first; missing ones are Zero *)
    ; value : int (* 16-bit tables, entry k in bit k *)
    ; enable : int
    ; conflict : int
    }

  let selector_byte = function
    | Zero -> 0x00
    | Value e -> 0x40 lor e
    | Enable e -> 0x80 lor e
    | Input i -> 0xC0 lor i
  ;;

  (* A table from a function of the picked bits: [b k] is selector k's bit. *)
  let table f =
    List.fold (List.range 0 16) ~init:0 ~f:(fun acc idx ->
      let b k = idx land (1 lsl k) <> 0 in
      if f b then acc lor (1 lsl idx) else acc)
  ;;

  let make sources ~value ~enable ~conflict =
    { sources; value = table value; enable = table enable; conflict = table conflict }
  ;;

  let never _ = false
  let always _ = true

  (* The state after reset: 0, not enabled. *)
  let off = make [] ~value:never ~enable:never ~conflict:never

  (* Engine e drives the pin alone: its value, its enable. *)
  let drive_from e =
    make [ Value e; Enable e ] ~value:(fun b -> b 0) ~enable:(fun b -> b 1) ~conflict:never
  ;;

  (* Wired-AND of one or two engines: the pin is driven low when any engine
     enables a 0, otherwise released (not enabled). Its value is 1 when
     released, so on a uo pin (always driven) it shows the wired-AND. *)
  let open_drain_and engines =
    if List.is_empty engines || List.length engines > 2
    then raise_s [%message "Policy.open_drain_and: 1 or 2 engines" (engines : int list)];
    let sources = List.concat_map engines ~f:(fun e -> [ Value e; Enable e ]) in
    let low b =
      List.existsi engines ~f:(fun j _ -> b ((2 * j) + 1) && not (b (2 * j)))
    in
    make sources ~value:(fun b -> not (low b)) ~enable:low ~conflict:never
  ;;

  (* Engines e1 and e2 share the pin: whichever enables drives it (e1 if
     both); both enabling is a conflict. *)
  let tri_state e1 e2 =
    let value b = if b 1 then b 0 else b 3 && b 2 in
    make
      [ Value e1; Enable e1; Value e2; Enable e2 ]
      ~value
      ~enable:(fun b -> b 1 || b 3)
      ~conflict:(fun b -> b 1 && b 3)
  ;;

  (* Input pin i, driven out (enabled). *)
  let pass_through i = make [ Input i ] ~value:(fun b -> b 0) ~enable:always ~conflict:never

  (* The same policy with the value inverted. *)
  let invert t = { t with value = lnot t.value land 0xFFFF }

  (* The 10 bytes at offsets 0..9 of the pin's registers. *)
  let bytes t =
    let sources = List.take (t.sources @ List.init 4 ~f:(fun _ -> Zero)) 4 in
    let lo x = x land 0xFF in
    let hi x = (x lsr 8) land 0xFF in
    List.map sources ~f:selector_byte
    @ [ lo t.value; hi t.value; lo t.enable; hi t.enable; lo t.conflict; hi t.conflict ]
  ;;
end

module Make (Config : Config) = struct
  let engines = Config.engines
  let base = Config.base

  let () =
    if engines < 1 || engines > 16
    then raise_s [%message "Pin_share: engines must be 1..16" (engines : int)]
  ;;

  module I = struct
    type 'a t =
      { clock : 'a
      ; clear : 'a
      ; engine_value : 'a list [@length engines] [@bits 16]
      ; engine_enable : 'a list [@length engines] [@bits 16]
      ; ui_in : 'a [@bits 8]
      ; uio_in : 'a [@bits 8]
      ; bus : 'a Reg_bus.Master.t [@rtlprefix "bus_"]
      }
    [@@deriving hardcaml]
  end

  module O = struct
    type 'a t =
      { pins_in : 'a [@bits 16]
      ; uo_out : 'a [@bits 8]
      ; uio_out : 'a [@bits 8]
      ; uio_oe : 'a [@bits 8]
      ; conflict : 'a [@bits 16]
      ; bus : 'a Reg_bus.Slave.t [@rtlprefix "bus_"]
      }
    [@@deriving hardcaml]
  end

  (* The bus writes that set pin [pin] to [policy]: (address, byte). *)
  let writes ~pin policy =
    List.mapi (Policy.bytes policy) ~f:(fun k byte -> base + (16 * pin) + k, byte)
  ;;

  (* What the properties look at. *)
  module State = struct
    type t =
      { pin_bytes : Signal.t list list (* per pin, its 10 bytes as read back *)
      ; sticky : Signal.t (* the sticky conflict register *)
      }
  end

  (* The configuration of one pin, as written through the bus. *)
  type pin_config =
    { kinds : Signal.t list (* per selector: 0 zero, 1 value, 2 enable, 3 input *)
    ; numbers : Signal.t list (* per selector: engine or input number *)
    ; value_table : Signal.t
    ; enable_table : Signal.t
    ; conflict_table : Signal.t
    }

  let pin_config spec (bus : _ Reg_bus.Master.t) ~offset pin =
    let byte_written k = bus.write &: (offset ==:. (16 * pin) + k) in
    let byte_reg k = reg spec ~enable:(byte_written k) bus.wdata in
    let table k = byte_reg (k + 1) @: byte_reg k in
    { kinds = List.init 4 ~f:(fun s -> reg spec ~enable:(byte_written s) bus.wdata.:[7, 6])
    ; numbers = List.init 4 ~f:(fun s -> reg spec ~enable:(byte_written s) bus.wdata.:[3, 0])
    ; value_table = table 4
    ; enable_table = table 6
    ; conflict_table = table 8
    }
  ;;

  (* The 16 bytes at the pin's offsets, as read back. *)
  let pin_readback c =
    let selectors =
      List.map2_exn c.kinds c.numbers ~f:(fun kind number -> kind @: zero 2 @: number)
    in
    let bytes t = [ t.:[7, 0]; t.:[15, 8] ] in
    selectors
    @ bytes c.value_table
    @ bytes c.enable_table
    @ bytes c.conflict_table
    @ List.init 6 ~f:(fun _ -> zero 8)
  ;;

  (* Bit [pin] of each engine's request, padded with 0s to 16 engines. *)
  let engine_bits requests pin =
    List.map requests ~f:(fun r -> r.:(pin)) @ List.init (16 - engines) ~f:(fun _ -> gnd)
  ;;

  let source (i : _ I.t) ~pins_in ~pin ~kind ~number =
    mux
      kind
      [ gnd
      ; mux number (engine_bits i.engine_value pin)
      ; mux number (engine_bits i.engine_enable pin)
      ; mux number (bits_lsb pins_in)
      ]
  ;;

  let create_with_state (i : _ I.t) =
    let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
    let bus = i.bus in
    let offset = bus.addr -:. base in
    (* inputs: 2-flop synchronizer *)
    let pins_in = reg spec (reg spec (i.uio_in @: i.ui_in)) in
    (* per pin: configuration and lookup *)
    let configs = List.init pins ~f:(pin_config spec bus ~offset) in
    let lookups =
      List.mapi configs ~f:(fun pin c ->
        let picked =
          List.map2_exn c.kinds c.numbers ~f:(fun kind number ->
            source i ~pins_in ~pin ~kind ~number)
        in
        let idx = concat_lsb picked in
        ( mux idx (bits_lsb c.value_table)
        , mux idx (bits_lsb c.enable_table)
        , mux idx (bits_lsb c.conflict_table) ))
    in
    let value = concat_lsb (List.map lookups ~f:(fun (v, _, _) -> v)) in
    let enable = concat_lsb (List.map lookups ~f:(fun (_, e, _) -> e)) in
    let conflict_now = concat_lsb (List.map lookups ~f:(fun (_, _, c) -> c)) in
    let value_q = reg spec value in
    (* sticky conflicts; the host writes 1s to clear *)
    let cleared =
      mux2 (bus.write &: (offset ==:. 0x101)) bus.wdata (zero 8)
      @: mux2 (bus.write &: (offset ==:. 0x100)) bus.wdata (zero 8)
    in
    let sticky = wire pins in
    sticky <== reg spec ((sticky &: ~:cleared) |: conflict_now);
    (* register reads *)
    let pin_bytes = List.map configs ~f:pin_readback in
    let read_pin = mux offset.:[7, 4] (List.map pin_bytes ~f:(mux offset.:[3, 0])) in
    let read_byte =
      mux2
        (offset <:. 0x100)
        read_pin
        (mux2
           (offset ==:. 0x100)
           sticky.:[7, 0]
           (mux2 (offset ==:. 0x101) sticky.:[15, 8] (zero 8)))
    in
    let rdata = reg spec read_byte in
    let o =
      { O.pins_in
      ; uo_out = value_q.:[7, 0]
      ; uio_out = value_q.:[15, 8]
      ; uio_oe = reg spec enable.:[15, 8]
      ; conflict = reg spec conflict_now
      ; bus = { rdata }
      }
    in
    o, { State.pin_bytes = List.map pin_bytes ~f:(fun b -> List.take b 10); sticky }
  ;;

  let create i = fst (create_with_state i)
end
