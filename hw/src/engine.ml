(* One engine of a class: the control core (core.ml) with its program store
   (prog_store.ml), the bit unit (bit_unit.ml) behind the link to the core's
   bit port (bit_link.ml), and the channels (chan_port.ml: flop FIFOs and
   frame buffers, the slots the generator gives it).

   The host sees the engine's register map (isa.ml section 10, Core.Map,
   then chan_port's FIFO and FB regions) from [base]; reads of every part
   are ORed (each gives 0 outside its range). Pins: a value and an enable
   per local pin out (to pin_share), the seen levels in. *)
open! Base
open Hardcaml
open Signal

module type Config = sig
  val p : Isa.params
  val base : int
  val slots : Chan_port.slot list (* one per channel *)
end

module Make (C : Config) = struct
  let p = C.p

  module K = Core.Make (struct
      let p = p
      let base = C.base
    end)

  module Ch = Chan_port.Make (C)

  module L =
    Bit_link.Make
      (struct
        let p = p
        let base = C.base
        let to_host = List.map C.slots ~f:(fun (s : Chan_port.slot) -> Poly.equal s.dir Channel.To_host)
      end)
      (K.Port)

  let size = Chan_port.size p C.slots
  let count_bits = Isa.depth_bits p + 1

  (* What the co-simulation looks at. *)
  type debug =
    { levels : Signal.t list (* per channel: whole words held *)
    ; core : K.monitor
    ; bit : L.B.monitor
    ; bit_o : Signal.t L.B.O.t
    ; to_bit : Signal.t K.Port.To_bit.t
    ; of_bit : Signal.t K.Port.Of_bit.t
    }

  (* The debug signals, by name (Chip_top makes them ports). *)
  let debug_ports d =
    let c = d.core
    and b = d.bit
    and t = d.to_bit
    and o = d.of_bit in
    [ "pc", c.pc
    ; "word", c.word
    ; "running", c.running
    ; "live", c.live
    ; "act", c.act
    ; "k", c.k
    ; "s2", c.s2
    ; "cut", c.cut
    ; "event", c.event_now
    ; "ec", c.ec
    ; "popst", c.popst
    ; "hs_wait", c.hs_wait
    ; "pd", c.pd_pending
    ; "drive_value", c.drive_value
    ; "drive_enable", c.drive_enable
    ; "set_no", c.set_no
    ; "push", t.push
    ; "finish", t.finish
    ; "room", o.room
    ; "released", o.released
    ; "active", o.active
    ; "e", o.e
    ; "bu_ev", o.event
    ; "bu_vector", o.vector
    ; "rf_we", o.rf_we
    ; "rf_waddr", o.rf_waddr
    ; "rf_wdata", o.rf_wdata
    ; "bu_q_n", b.q_n
    ; "bu_em", b.em
    ; "bu_cnt", b.cnt
    ; "bu_d_v", b.d_v
    ; "bu_xopen", b.xopen
    ; "bu_own", b.own
    ; "bu_drv_tx", b.drv_tx
    ; "bu_ck_run", b.ck_run
    ; "bu_r_now", b.r_now
    ; "bu_cls", b.cls
    ; "bu_lost", b.lost
    ; "fl0", o.fl0_we @: o.fl0_wdata @: o.fl0_waddr
    ; "fl1", o.fl1_we @: o.fl1_wdata @: o.fl1_waddr
    ]
    @ List.mapi d.levels ~f:(fun c n -> Printf.sprintf "chan%d" c, n)
  ;;

  type out =
    { rdata : Signal.t
    ; pin_value : Signal.t
    ; pin_enable : Signal.t
    ; busy : Signal.t
    ; debug : debug
    }

  let create ~clock ~clear ~(bus : Signal.t Reg_bus.Master.t) ~pin_level =
    let of_bit = K.Port.Of_bit.Of_signal.wires () in
    let counts = List.init p.channels ~f:(fun _ -> wire count_bits) in
    let entry = wire 16
    and ovf = wire p.channels
    and unf = wire p.channels in
    let core, km =
      K.create_with_monitor
        Prog_store.model
        { K.I.clock
        ; clear
        ; bus
        ; pin_level
        ; chan_count = counts
        ; chan_entry = entry
        ; chan_ovf = ovf
        ; chan_unf = unf
        ; bit = of_bit
        }
    in
    let to_chan = Ch.Port.To_chan.Of_signal.wires () in
    let ch =
      Ch.create
        { Ch.I.clock
        ; clear
        ; bus
        ; ch = core.chan_ch
        ; j = core.chan_j
        ; remove = core.chan_remove
        ; push = core.chan_push
        ; push_data = core.chan_push_data
        ; bit = to_chan
        }
    in
    let l =
      L.create
        ~clock
        ~clear
        ~bus
        ~busy:core.busy
        ~pin_level
        ~to_bit:core.bit
        ~counts:ch.count
        ~avail:ch.chan.avail
        ~words:ch.words
        ~wb:ch.wb
    in
    K.Port.Of_bit.Of_signal.assign of_bit l.of_bit;
    let tc = l.to_chan in
    Ch.Port.To_chan.Of_signal.assign
      to_chan
      { Ch.Port.To_chan.ch = tc.ch
      ; take = tc.take
      ; push = tc.push
      ; push_data = tc.push_data
      ; commit = tc.commit
      ; rewind = tc.rewind
      ; unf = tc.unf
      };
    List.iter2_exn counts ch.count ~f:( <== );
    entry <== ch.entry;
    ovf <== (ch.ovf |: l.ovf);
    unf <== ch.unf;
    { rdata = core.bus.rdata |: ch.bus.rdata
    ; pin_value = core.pin_value
    ; pin_enable = core.pin_enable
    ; busy = core.busy
    ; debug = { levels = ch.level; core = km; bit = l.monitor; bit_o = l.raw; to_bit = core.bit; of_bit = l.of_bit }
    }
  ;;
end
