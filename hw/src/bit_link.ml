(* The link between the control core's bit-unit port (bit_port.ml) and the
   bit unit's own view of it (bit_unit.ml [Bit_if]), and from the bit unit
   to the channels (chan_port.ml). Pure wiring but for a few gates.

   Where the two sides differ, and what this does about it:
   - rf_a: the core gives A's window as one 32-bit word (reg[a+1]:reg[a]),
     the bit unit takes rf_a and rf_a1: split here.
   - step, pd_commit, pin_od: the bit unit needs them, the core did not give
     them: added to [Bit_port.To_bit] and core.ml (a timed step not a
     transfer reaching S; a PD commit per pin; the pin table's OD bits).
   - e (EC's restart, a candidate E): the bit unit had no such output; its
     completions (an item's last read, an item with no bits as it becomes
     current) are its monitor's comp_rd / comp_su, and its events are [ev]:
     e is their OR here.
   - event: the bit unit's [ev].
   - pin_rel: the bit unit keeps owning tx and our clock after a transfer
     and drives them idle itself until a PD commit (pd_commit) or X, so it
     never hands a release to the core: 0.
   - tag_n: 5 bits in the bit unit (16 words), 4 in the port: the port
     widened to 5.
   - fl*_addr / fl*_data: named fl*_waddr / fl*_wdata in the port.
   - channels: the bit unit strobes take, commit, rewind and push per
     channel (masks) and reads every channel's cursor word (16 bits) and
     WB; chan_port takes one channel index for take / push and commits /
     rewinds all at once: [ch] is the index of the take or push mask (one
     a cycle), commit and rewind the ORs. chan_port now also gives each
     slot's cursor word and WB ([words], [wb]); ch_room (to_host: room for
     a word) is the slot's count (room) <> 0, ch_avail chan_port's avail.
   - ovf: the bit unit decides a reader's overrun itself (no push): its ovf
     is ORed into the core's CHAN status here (the engine).
   - drive_value / drive_enable: the bit unit did not take them; its fresh
     NRZI send started from the pin's seen level where it did not own tx
     (a uo pin reads 0), not the engine's own output (isa.ml 5): now an
     input of the bit unit, used there.
   - config writes: the bit unit's tables take every bus write in their
     range; the core's are idle only, so the write strobe is gated by the
     core's busy here. *)
open! Base
open Hardcaml
open Signal

(* The port's signature: [Make]'s caller passes the core's own [Port]. *)
module type Port = module type of Bit_port.Make (struct
    let p = Isa.default
  end)

module Make
    (C : sig
       val p : Isa.params
       val base : int
       val to_host : bool list (* per channel *)
     end)
    (Port : Port) =
struct
  let p = C.p

  module B = Bit_unit.Make (struct
      let p = p
      let line_at = C.base + (Core.Map.find p "line").at
      let context_at = C.base + (Core.Map.find p "context").at
      let crc_at = C.base + (Core.Map.find p "crc").at
    end)

  type out =
    { of_bit : Signal.t Port.Of_bit.t
    ; to_chan : Signal.t Port.To_chan.t
    ; ovf : Signal.t (* per channel: a reader's overrun the bit unit decided *)
    ; monitor : B.monitor
    ; raw : Signal.t B.O.t
    }

  let onehot_index v =
    let n = width v in
    let ib = Isa.clog2 n in
    if n = 1
    then zero ib
    else reduce ~f:( |: ) (List.init n ~f:(fun c -> mux2 (bit v c) (of_int ~width:ib c) (zero ib)))
  ;;

  let create
    ~clock
    ~clear
    ~(bus : Signal.t Reg_bus.Master.t)
    ~busy
    ~pin_level
    ~(to_bit : Signal.t Port.To_bit.t)
    ~counts
    ~avail
    ~words
    ~wb
    =
    let room =
      concat_lsb (List.map2_exn C.to_host counts ~f:(fun th n -> if th then n <>:. 0 else gnd))
    in
    (* the entry of each slot's cursor word that the bit unit reads *)
    let entry = wire 4 in
    let words = List.map words ~f:(fun w -> mux entry (split_lsb ~exact:false ~part_width:16 w)) in
    let o, m =
      B.create_with_monitor
        { B.I.clock
        ; clear
        ; bus_addr = bus.addr
        ; bus_wdata = bus.wdata
        ; bus_write = bus.write &: ~:busy
        ; word = to_bit.word
        ; pc = to_bit.pc
        ; push = to_bit.push
        ; finish = to_bit.finish
        ; s2 = to_bit.s2
        ; cut = to_bit.cut
        ; stop = to_bit.stop
        ; step = to_bit.step
        ; rf_a = sel_bottom to_bit.rf_a 16
        ; rf_a1 = sel_top to_bit.rf_a 16
        ; rf_b = to_bit.rf_b
        ; flags = to_bit.flags
        ; sources = to_bit.sources
        ; cp = to_bit.cp
        ; pin_level
        ; pin_od = to_bit.pin_od
        ; pd_commit = to_bit.pd_commit
        ; drive_value = to_bit.drive_value
        ; drive_enable = to_bit.drive_enable
        ; ch_avail = avail
        ; ch_room = room
        ; ch_data = words
        ; ch_wb = wb
        }
    in
    entry <== o.ch_entry;
    let of_bit =
      { Port.Of_bit.room = o.room
      ; continues = o.continues
      ; released = o.released
      ; active = o.active
      ; hs_done = o.hs_done
      ; e = m.comp_rd |: m.comp_su |: o.ev
      ; event = o.ev
      ; vector = o.vector
      ; rf_a_addr = o.rf_a_addr
      ; rf_b_addr = o.rf_b_addr
      ; rf_we = o.rf_we
      ; rf_waddr = o.rf_waddr
      ; rf_wdata = o.rf_wdata
      ; tag = o.tag
      ; tag_lo = o.tag_lo
      ; tag_n = o.tag_n
      ; fl0_we = o.fl0_we
      ; fl0_waddr = o.fl0_addr
      ; fl0_wdata = o.fl0_data
      ; fl1_we = o.fl1_we
      ; fl1_waddr = o.fl1_addr
      ; fl1_wdata = o.fl1_data
      ; pin_own = o.pin_own
      ; pin_rel = zero p.pins
      ; pin_value = o.pin_value
      ; pin_enable = o.pin_enable
      }
    in
    let any v = v <>:. 0 in
    let to_chan =
      { Port.To_chan.ch = onehot_index (o.ch_take |: o.ch_push)
      ; take = any o.ch_take
      ; push = any o.ch_push
      ; push_data = o.ch_push_data
      ; commit = any o.ch_commit
      ; rewind = any o.ch_rewind
      ; unf = o.unf
      }
    in
    { of_bit; to_chan; ovf = o.ovf; monitor = m; raw = o }
  ;;
end
