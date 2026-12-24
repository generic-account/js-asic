(* Stand-in for the timed port (hw/src/tport.ml, owned by another job):
   the same ports, a small behavioural body so the chip can be simulated
   end to end. One port per pin.

   Interface (barrel side; every command is one cycle long and arrives
   registered, in the barrel's W stage):

   in   tbase      the chip time base (16 bits, +1 per cycle)
        cmd_valid  a command for this port this cycle
        cmd_op     Op.out    queue a word: data, n + 1 bits (1..16), flags
                   Op.start  start a receive: aux = Start.now / at_t / on_fall
                   Op.cfg    write field aux (a Cfg number) with data
                   Op.abort  drop the TX buffer, stop TX and RX
                   Op.drive  pin level data[0], oe data[1] (aux[0]: at T)
                   Op.ack    clear the sticky events
        cmd_data   16 bits (OUT word, CFG value, DRIVE level)
        cmd_n      OUT: bits - 1
        cmd_flags  OUT: Flag.* (raw, oe, mon, arb, at_t)
        cmd_aux    START mode / CFG field / DRIVE options
        cmd_t      the issuing thread's T (for "at T")
        rx_take    the RX word was read (IN): frees the RX buffer
        pin_in     this port's pin, raw (the port synchronises it)
        aux_in     a second pin chosen by the host (clock, watch partner), raw
   out  tx_ready   the TX buffer has room (OUT does not block)
        rx_valid   an RX word is held (IN does not block)
        rx_data    the RX word, right-aligned
        rx_flag    a flag returned with the word (partial / end)
        status     PSTAT: here the stamp (time of the last RX start)
        events     a sticky event (here: RX overrun), cleared by Op.ack
        watch      the watch condition (here: the synchronised pin is low)
        pin_out, pin_oe

   The stub's body is kept small (it is placed and routed until tport.ml
   lands): no TX buffer (tx_ready = idle; OUT loads the shifter at once),
   an LSB-first shifter of [period] cycles per bit; an RX shifter started
   now or by a falling edge (Start.at_t is taken as now), first sample
   1.5 bits after the edge is seen (Cfg.offset is ignored), [rx_bits] bits,
   the word held while rx_valid (status is 0). "at T" flags are ignored.
   Enough for a UART-style test; nothing else of the study's port
   (codings, stuffing, monitor, hunt, chars...) is here. Every flop takes
   the reset. *)
open! Base
open Hardcaml
open Signal

module Op = struct
  let out = 0
  let start = 1
  let cfg = 2
  let abort = 3
  let drive = 4
  let ack = 5
end

module Start = struct
  let now = 0
  let at_t = 1
  let on_fall = 2
end

module Cfg = struct
  let period = 0 (* cycles per bit *)
  let offset = 1 (* RX: cycles from the start to the first sample *)
  let mode = 2 (* bit 0 drive the pin, bit 1 idle level, bit 2 RX re-arms *)
  let rx_bits = 3 (* RX bits - 1 *)
end

module Flag = struct
  let raw = 0
  let oe = 1
  let mon = 2
  let arb = 3
  let at_t = 4
end

module I = struct
  type 'a t =
    { clock : 'a
    ; reset : 'a
    ; tbase : 'a [@bits 16]
    ; cmd_valid : 'a
    ; cmd_op : 'a [@bits 3]
    ; cmd_data : 'a [@bits 16]
    ; cmd_n : 'a [@bits 4]
    ; cmd_flags : 'a [@bits 5]
    ; cmd_aux : 'a [@bits 5]
    ; cmd_t : 'a [@bits 16]
    ; rx_take : 'a
    ; pin_in : 'a
    ; aux_in : 'a
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t =
    { tx_ready : 'a
    ; rx_valid : 'a
    ; rx_data : 'a [@bits 16]
    ; rx_flag : 'a
    ; status : 'a [@bits 16]
    ; events : 'a
    ; watch : 'a
    ; pin_out : 'a
    ; pin_oe : 'a
    }
  [@@deriving hardcaml]
end

let create (i : _ I.t) : _ O.t =
  let spec = Reg_spec.create ~clock:i.clock ~reset:i.reset () in
  let r ?enable d = reg spec ?enable d in
  let cmd k = i.cmd_valid &: (i.cmd_op ==:. k) in
  let cfg k = cmd Op.cfg &: (i.cmd_aux ==:. k) in
  let period = r ~enable:(cfg Cfg.period) i.cmd_data in
  let mode = r ~enable:(cfg Cfg.mode) (sel_bottom i.cmd_data 3) in
  let rx_bits = r ~enable:(cfg Cfg.rx_bits) (sel_bottom i.cmd_data 4) in
  let abort = cmd Op.abort in
  let idle = bit mode 1 in
  (* TX *)
  let busy = wire 1
  and cd = wire 16
  and cnt = wire 5
  and sr = wire 16
  and pin = wire 1
  and driven = wire 1 in
  let go = cmd Op.out &: ~:busy in
  let tick = busy &: (cd ==:. 0) in
  let last = tick &: (cnt ==:. 1) in
  busy <== r (~:abort &: mux2 go vdd (busy &: ~:last));
  cnt <== r (mux2 go (uresize i.cmd_n 5 +:. 1) (mux2 tick (cnt -:. 1) cnt));
  cd <== r (mux2 (go |: tick) (period -:. 1) (mux2 busy (cd -:. 1) cd));
  sr <== r (mux2 go i.cmd_data (mux2 tick (srl sr 1) sr));
  let drive = cmd Op.drive in
  let drv_oe = r ~enable:drive (bit i.cmd_data 1) in
  (* the pin shows [pin] while shifting or after a DRIVE, else the idle
     level (same timing as the mode's oe: no glitch when the mode is set) *)
  driven <== r (mux2 drive vdd (mux2 (go |: cfg Cfg.mode) gnd driven));
  pin <== r (mux2 drive (lsb i.cmd_data) (mux2 go (lsb i.cmd_data) (mux2 tick (bit sr 1) pin)));
  let pin_shown = mux2 (busy |: driven) pin idle in
  (* RX *)
  let sync x = r (r x) in
  let pin_s = sync i.pin_in in
  let fall = r pin_s &: ~:pin_s in
  let armed = wire 1
  and rbusy = wire 1
  and rcd = wire 16
  and rcnt = wire 5
  and rsr = wire 16
  and valid = wire 1 in
  let start = cmd Op.start in
  let now = start &: (i.cmd_aux <>:. Start.on_fall) in
  let begin_ = now |: (armed &: fall) in
  let sample = rbusy &: (rcd ==:. 0) in
  let rdone = sample &: (rcnt ==:. 1) in
  armed
  <== r (~:abort &: mux2 (start &: ~:now) vdd (mux2 begin_ gnd (armed |: (rdone &: bit mode 2))));
  rbusy <== r (~:abort &: mux2 begin_ vdd (rbusy &: ~:rdone));
  rcnt <== r (mux2 begin_ (uresize rx_bits 5 +:. 1) (mux2 sample (rcnt -:. 1) rcnt));
  (* first sample: 1.5 periods after the edge, which is seen 3 cycles late *)
  let first = period +: srl period 1 -:. 4 in
  rcd <== r (mux2 begin_ (mux2 now (zero 16) first) (mux2 sample (period -:. 1) (mux2 rbusy (rcd -:. 1) rcd)));
  rsr <== r (mux2 (sample &: ~:valid) (pin_s @: select rsr 15 1) rsr);
  valid <== r (~:abort &: mux2 rdone vdd (valid &: ~:(i.rx_take)));
  let overrun = wire 1 in
  overrun <== r (~:(cmd Op.ack) &: (overrun |: (rdone &: valid &: ~:(i.rx_take))));
  { tx_ready = ~:busy
  ; rx_valid = valid
  ; rx_data = log_shift srl rsr (of_int ~width:4 15 -: rx_bits)
  ; rx_flag = gnd
  ; status = zero 16
  ; events = overrun
  ; watch = ~:pin_s
  ; pin_out = pin_shown
  ; pin_oe = bit mode 0 |: drv_oe
  }
;;
