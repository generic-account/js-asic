(* The timed pin port of the barrel engine: one per pin. Interface version
   [version] (docs/flow.md): the bus below (I, O, ops, f fields) and the
   barrel-side mapping; bump with any change to them.

   ==== 1. What is in the port, and why ====

   Rule (owner): only what is faster than an instruction can react goes in
   the port; the rest is software, with more slots if needed. A thread with
   s slots issues an instruction every k = 8/s cycles (k = 8 .. 1). From an
   event at cycle e, a dependent pin action with m instructions lands at
   <= e + m.k + 4, or + 3 more if the event was a pin read (2-cycle
   synchroniser, output register). P = cycles per bit at 60 MHz.

   IN the port:
   - Shift register, d = 16 bits, words of n = 1..d bits, LSB first, one
     item buffered ahead. Bit by bit in software costs >= 2 instructions
     and one 7-cycle round trip per bit: P >= 2k + 7, so P >= 23 at k = 8
     and nothing cycle-exact even at k = 1. Below that: qspi (P = 1..2),
     eth10 (6, half-bit 3), jtag (8), spi target (5..10), biss (12),
     swd (15), uart 3.75M (16), sd (16), i2s (20). Every protocol gains
     a factor of n in instructions.
   - Time base: a w = 12-bit down counter with two config phases, a and b.
     A bit lasts a + b cycles and is read a cycles after its change. A
     segment holds a level for its own count. Edges then land on exact
     cycles with no instruction per edge. Every timed line needs this:
     uart/lin/dmx/modbus, can, eth10, usb_ls, onewire, ws2812, dshot,
     ir_nec, sent, cec, dali, wiegand, the glitcher.
   - Clock edge from a net (rise, fall or both; the net is synchronised
     outside the port, see 4): one E_read per sample edge and one E_change
     per change edge (optionally a cycles later, for t_hold). A WAIT per
     edge costs >= k + 4 + 3 cycles per bit, so P >= 8 even at k = 1.
     Needed by spi target (P = 5..10), i2s (20), hdlc with an external
     clock (30), mdio/jtag targets, ps2 (device clock).
   - Manchester (TX: ~bit at the change, bit at the mid point; RX: take
     the level after any edge, then ignore edges for a cycles). eth10 has
     a transition every 3 cycles; no instruction stream places pin changes
     3 cycles apart. (dali and cec are Manchester-like but slow.)
   - Open drain (drive low only, release for 1): i2c, onewire, cec, dali,
     ps2, mdio, swd's pull-ups. The level-to-oe map applies on every bit
     inside a word, so software can't do it word by word. 60 um2.
   - Readback compare (mon) and arbitration (arb), at the read of every
     driven bit. CAN 1M: from the read (sample point, ~3/4 bit) to the
     next change is 15 cycles. Releasing in software needs IN, test and
     OUT (m = 3) with 1-bit words: 3k + 7 <= 15 means k <= 2, i.e. 4..8
     slots for the whole arbitration field. Bit-error detection (mis)
     over the whole frame would need 1-bit words everywhere. In the port:
     1 slot, streaming words, a sticky flag. i2c multi-master uses it too
     (P = 150; software would do there). Ethernet collision detection is
     not readback: it is a stable-condition watch outside the port.
   - Resync (rsy, CAN SJW and hard sync): a selected edge re-times the
     current bit in the cycle it is seen. Software reacts >= 7 cycles late
     and would need 1-bit words.
   - Start on edge, with re-arm (es, chars): uart at 3.75 Mbaud (P = 16).
     The next start bit can come 8 cycles after the stop bit's read: R = 8
     < m.k + 7 for any k. So a receive word (and each repeat of it) waits
     for the edge in the port. Framing, parity and the break check are
     software, on the returned 10..12-bit word.
   - Edge timestamps (stamp): each selected edge returns tbase[d-1:0] as
     a result. These are exact. A WAIT and a time read is quantised to
     the slot (error up to k - 1 + 4). They are also the logic-analyzer
     mode. Pulse width is a difference of two stamps (one SUB), so there
     is no width capture.
   - 4 lanes (one leader per group): qspi P = 1..2; the leader shifts 4
     bits per read and drives 3 more pins.

   NOT in the port (software; slots as noted):
   - NRZI and bit stuffing. usb_ls P = 40: about 5 instructions per bit
     (k = 8 gives 5), so 2 slots. can P = 60/120: 1..2 slots. hdlc P = 30:
     2 slots. These run on 1..8-bit words; the port's n lets a thread send
     up to a stuff point and continue.
   - Hunt (eth SFD, usb sync, biss start, sd response): word-wise
     shifts and compares, ~10 instructions per 16-bit word.
   - Chars framing and parity, CRC (the barrel's CRC step), idle and end
     detection (a WAIT with a timeout), watch conditions (the chip's LUT
     over synchronised pins: i2c START/STOP, usb SE0), unequal clock
     phases beyond a/b, i2c clock stretch (release SCL, WAIT until it is
     seen high, then send the next segments), bit order (BREV).
   - eth10's partial last word is dropped, as the DSL does.
   - Pulse width capture: from stamps (above).
   - "at T": the barrel turns it into a delay segment (see 2).

   The DSL's timing semantics (dsl/src/proto.mli) map like this:
   - period P with read point r: a = r, b = P - r.
   - pulses (2 symbols x <= 3 segments): one segment item per segment.
     by_receiver: a release segment, then a 1-bit RX word with a = the
     read time.
   - clocked (our clock): a second port on the clock pin sends the clock
     pattern (a TX word of alternating bits, or a repeating word for a
     free-running clock). The data port is either timed with the same
     a/b, started on the same cycle by start-at-T segments, or clocked by
     the clock pin's net. In the second case the sample sees the pad
     round trip, as qspi wants.
   - open-drain clock: the same, with od on the clock port.
   - clocked_by: mode ck, csel = the clock's net, the edges, a = t_hold.
   - resync: rsy.
   - turnaround: per item. An RX word or a tx = 0 segment releases the
     pin; idle_drv says what the pin does between items.

   ==== 2. Interface (port side; one command per cycle) ====

   Inputs: wr, op[1:0], f[8:0], wd[15:0] (a command, when wr); rd (the
   result is taken); tbase[15:0] (+1 per cycle); pin_s, lane_s[2:0] (the
   pin and its 3 lane partners, synchronised); nets[nets-1:0]
   (synchronised signals chosen by the chip); wd_q, f_q (wd and f one
   cycle later: a chip-wide register, silicon only, see 6).
   Outputs: txr (an item is accepted this cycle), rxv (a result is held),
   q[d-1:0] (the result), flags[3:0] (sticky), busy, pin_o, pin_oe,
   lane_o[2:0], lane_oe.

   op 0 ITEM (accepted only when txr)
     f[3:0] n - 1. f[4] tx: drive the pin. f[5] keep: return the word
     read, or, for a segment, its level. f[6] last: nothing follows (no
     underrun). f[7] rep: repeat while nothing is queued. f[8] seg.
     wd[d-1:0]: the word, LSB sent first; a segment's count in wd[w-1:0]
     (0 means 2^w).
     The kinds: TX word (tx); RX word (keep); TX with readback (tx, keep);
     segment (seg; level = f[5], driven = f[4]).
   op 1 CFG (only while ~busy). f[1:0]: 0 mode, 1 a, 2 b. wd: the value.
   op 2 STOP: drop the current and pending items, go idle; the pin takes
     its idle level and drive in the next cycle; a held result stays.
   op 3 CLR: clear flags f[3:0].

   mode bits:
     0 idle_lvl, 1 idle_drv: the pin between items.
     2 od: open drain.
     3 manch: Manchester.
     4 ck: clocked by net[csel].
     5 nsel: edges (and plain reads) from net[csel], not the pin.
     7:6 csel.
     8 erise, 9 efall: the selected edges (ck: the sample edge; ed_n,
       the other one, is the change edge).
     10 es: RX words start on a selected edge, and their repeats re-arm.
     11 rsy: resync on selected edges.
     12 mon: readback compare on driven bits.
     13 arb: arbitration (with mon).
     14 stamp: timestamp each selected edge (no items).
     15 lanes: 4 lanes (leader).
     Legal modes: at most one of manch, ck, stamp; rsy, es and mon only
     with none of them; arb needs mon.
   flags: 0 under, 1 over, 2 mis (readback mismatch), 3 lost
     (arbitration lost).

   Barrel side (as built: hw/src/barrel.ml's W stage translates the port
   instructions, bdecode.ml's P format; the chip, bchip.ml, wires one
   port per pin):
     OUT p, ra, n, flags -> ITEM, wd = ra, f[3:0] = n - 1, f[8:4] = the
       instruction's 5 flags (tx, keep, last, rep, seg) as they are. mon
       and arb are mode bits, set by PCFG once per transfer, not per word.
     OUT/PSTART/DRV with @T -> only a delay segment: ITEM seg, last = 0,
       holding the pin's present level and drive, wd = T - w - 3, where w
       is the cycle it is written (one subtractor in W for all ports).
       Written to an idle port, the next item (the thread's next port
       instruction, written by T - 3) has its first level on the pin at
       exactly T.
     PSTART p, n, flags -> ITEM with keep (an RX word at once; with mode
       es, on the edge).
     DRV p, r -> ITEM seg, last, level r[0], drive r[1], count 1 (the
       level holds after it).
     IN rd, p -> read q while rxv, rd = 1 in W. An n-bit RX word sits in
       q[d-1:d-n]; right-align with SHR (16 - n).
     PCFG p, field, ra -> CFG (blocks while busy: a wait for idle).
     PABORT p -> STOP.
     PSTAT rd, p -> rd = {busy, rxv, txr, flags}; CLR of the flags read.
     pin_s, nets[] come synchronised from the chip (2 flops per pad, 4
       chip-wide nets), not per port.
     An item port instruction that saw txr in X but finds txr = 0 in W
       (a keep word reached its last bit in between) is not written and
       replays (the thread's PC goes back to it).

   ==== 3. Timing and the contract ====

   Events: E_change (a bit, or a segment, begins: the pin takes its new
   level and drive in the next cycle) and E_read (the bit is read). The
   counter fires at 1, so a count of c loaded at an event fires c cycles
   later.
   - Plain timer: E_change; E_read a cycles later; the next E_change b
     cycles after that. A segment's next E_change comes its count after
     its start.
   - ck: E_read at each sample edge seen on the net; E_change at the
     change edge (a = 0) or a cycles after it. A TX word's first bit is
     driven at its start (preload).
   - Manchester TX: E_change drives ~bit, E_read (a later) drives bit.
     RX: an E_read at every edge, at least a + 1 cycles apart.
   - es: an RX word starts at the first selected edge after it is
     current. rsy: an RX word from idle waits for the edge (hard sync);
     while counting, a selected edge (not while driving dominant 0 or
     timing a segment) re-times the bit: in the read phase the read moves
     to a after the edge, in the change phase the change happens now.
   - Pins: pin_o = lvl & ~od, pin_oe = drv & ~(od & lvl).

   Contract (the thread's side; the compiler's checker must prove it):
   - Start: an item written to an idle port in cycle w has its E_change at
     w + 2, and its first level is on the pin from w + 3.
   - Successor due: the item following one whose next E_change is at c
     must be written (accepted) by c - 2. It may be written once txr is
     1. txr is 1 from the cycle after the current item left the buffer
     (one cycle after it was written to an idle port), except while a
     keep word is in its last bit, when the result needs the buffer. If it is late, at c the port goes idle (pin to idle, unless
     the previous item was a segment, which holds), and flag under is set
     unless the previous item had last = 1. A rep word repeats instead of
     underrunning; it repeats with the n of the last item written. An
     item written in the cycle of a repeating word's last read takes
     effect after the repeat.
   - Results: a result is valid (rxv) from the cycle after the word's last
     read. It must be taken (rd while rxv) by the next deposit cycle; rd
     in that same cycle counts. Otherwise flag over is set and the new
     word is dropped (the old one stays). While a result is held, txr = 0.
   - Readback: at each E_read of a driven TX word with mon, mis is set if
     the read level differs from the driven one. With arb, a driven 1 read
     as 0 is not a mismatch: it sets lost, the word becomes a repeating RX
     word (kept, so the thread reads what follows), the pending item is
     dropped, and the drive is released at the next E_change. The thread
     STOPs.
   - Reset and STOP: idle, nothing queued. CFG only while ~busy.
   A late thread never corrupts bits; it only sets a flag. The proofs
   (hw/src/tport_props.ml) check these rules: exact event times, no lost
   or duplicated bits, the flags exactly, pins and oe.

   ==== 4. Pins, sharing, groups ====

   One port per pin (24). The chip (pin_share) synchronises every pad
   once (2 flops). It gives each port its own pin as pin_s and up to 4
   nets: other pins, chosen at config time. Nets are clock pins, partner
   pins, or the CAN RX pin for a TX-only port. Plain reads use pin_s
   (nsel: net). A clock-and-data pair is two ports: the data port clocked
   by the clock pin's net, or both timed and started on the same cycle. A
   qspi group is 4 pins: the leader (lanes) drives io0 itself and io1..3
   through lane_o/lane_oe. pin_share selects the leader's lane outputs for
   those pins, and their own ports stay idle. Lanes shift MSB first, 4
   bits per read: io3 = sr[d-1] .. io0 = sr[d-4], reads into the low
   nibble {lane_s, pin_s}; n counts nibbles. oe: pin_oe as above. A pin
   with a TX word or a driven segment drives; RX words and tx = 0
   segments release; between items idle_drv applies.

   ==== 5. Parameters and classes ====

   d: 16 (8 for lite ports; 4 only in the proofs). w: the counter, 12
   (2^12 cycles = 68 us per phase; slower lines chain segments). nets:
   0, 2 or 4. features: each mode is a generator flag; an absent mode's
   bits read 0 and cost nothing.
   Classes for 24 pins (TT 8x4: ui in, uo out, uio bidir):
     ui  (8): no drive, od or mon (the pin can't be driven): rx, ck,
              manch rx, es, rsy, stamp.
     uo  (8): no od, no stamp (mon via a net, e.g. CAN RX on a ui pin).
     uio (8): all; one leader with lanes.

   ==== 6. Storage ====

   Every flop has the reset net as its asynchronous reset (no tie cells).
   - Config (mode, a, b) and the pending item's command (bk) are latches
     (sg13cmos5l_dlhrq_1, RESET_B from the reset net), each group opened
     by a clock gate on its write enable. A gate is barrel.ml's: an
     sg13cmos5l_dllrq_1 on the enable (low-transparent, reset) and an
     and2 with the clock, the same timing as an lgcp (lgcp_1 is on the
     PDK's synth / PnR exclude lists).
   - The latches load wd_q/f_q (the bus one cycle late, so their D is
     stable while they are open, in the cycle after the write). They are
     safe as latches because nothing reads them in the cycle they are
     written, and CFG only happens when the port is idle (mode, a, b), or
     the pending command is read the cycle after (bk).
   - The shift register, buffer, counter and current-item flags are flops
     behind such gates. The sim build (silicon = false) uses enabled flops
     with the same timing.

   Area (yosys + abc, CMOS5L typ; OpenSTA longest path, no wires; um2):
     base (TX/RX, segments, d16 w12)     6713   2.96 ns
     + nets 4 +191, od +60, manch +432, ck +833 (with nets), mon +356,
       rsy +367, es +368, stamp +555, lanes +695
     uio full 8462 (4.35 ns); leader with lanes 9155; uo 8139; ui 7647
     d16 w16 9161; d16 w8 7744; full d8 w8 6386; minimal d8 4850
     24 pins: 8 ui + 8 uo + 7 uio + 1 leader = 194.7k um2 (lite d8 on
     every pin: about 153k). *)
open! Base
open Hardcaml
open Signal

type features =
  { drive : bool
  ; od : bool
  ; manch : bool
  ; ck : bool
  ; mon : bool
  ; rsy : bool
  ; es : bool
  ; stamp : bool
  ; lanes : bool
  }

type params =
  { d : int
  ; w : int
  ; nets : int
  ; feat : features
  ; silicon : bool
  }

let version = 1

let all =
  { drive = true
  ; od = true
  ; manch = true
  ; ck = true
  ; mon = true
  ; rsy = true
  ; es = true
  ; stamp = true
  ; lanes = false
  }
;;

let default = { d = 16; w = 12; nets = 4; feat = all; silicon = false }

(* bus ops *)
let op_item = 0
let op_cfg = 1
let op_stop = 2
let op_clr = 3

(* item field bits ([f]) *)
let f_tx = 4
let f_keep = 5
let f_last = 6
let f_rep = 7
let f_seg = 8

(* config registers ([f] 1:0 of a CFG write) *)
let r_mode = 0
let r_a = 1
let r_b = 2

(* mode bits *)
let m_idle_lvl = 0
let m_idle_drv = 1
let m_od = 2
let m_manch = 3
let m_ck = 4
let m_nsel = 5
let m_csel = 6 (* 2 bits: 6, 7 *)
let m_erise = 8
let m_efall = 9
let m_es = 10
let m_rsy = 11
let m_mon = 12
let m_arb = 13
let m_stamp = 14
let m_lanes = 15

(* flags *)
let fl_under = 0
let fl_over = 1
let fl_mis = 2
let fl_lost = 3

(* phases *)
let ph_off = 0
let ph_ch = 1
let ph_rd = 2
let ph_rw = 3
let ph_cw = 4

let check p =
  if not (p.d = 4 || p.d = 8 || p.d = 16)
  then raise_s [%message "Tport: d must be 8 or 16 (4: proofs only)"];
  if p.feat.lanes && p.d < 8 then raise_s [%message "Tport: lanes need d >= 8"];
  if p.w < 2 || p.w > p.d then raise_s [%message "Tport: w must be 2..d"];
  if not (p.nets = 0 || p.nets = 2 || p.nets = 4) then raise_s [%message "Tport: nets 0, 2 or 4"];
  if p.feat.ck && p.nets = 0 then raise_s [%message "Tport: ck needs nets"];
  if p.feat.mon && not p.feat.drive then raise_s [%message "Tport: mon needs drive"];
  if p.feat.od && not p.feat.drive then raise_s [%message "Tport: od needs drive"];
  if p.feat.lanes && not p.feat.drive then raise_s [%message "Tport: lanes needs drive"]
;;

(* Everything the proofs look at. *)
type monitor =
  { ech : Signal.t
  ; erd : Signal.t
  ; wbit : Signal.t
  ; seg_start : Signal.t
  ; word_start : Signal.t
  ; idle_end : Signal.t
  ; lastrd : Signal.t
  ; take_buf : Signal.t
  ; item_ok : Signal.t
  ; deposit : Signal.t
  ; over_now : Signal.t
  ; lost_now : Signal.t
  ; mis_now : Signal.t
  ; blk : Signal.t
  ; ph : Signal.t
  ; cnt : Signal.t
  ; cv : Signal.t
  ; cs : Signal.t
  ; sg : Signal.t
  ; left : Signal.t
  ; sr : Signal.t
  ; buf : Signal.t
  ; full : Signal.t
  ; res : Signal.t
  ; k_tx : Signal.t
  ; k_keep : Signal.t
  ; k_last : Signal.t
  ; k_rep : Signal.t
  ; k_seg : Signal.t
  ; b_n : Signal.t
  ; b_tx : Signal.t
  ; b_keep : Signal.t
  ; b_last : Signal.t
  ; b_rep : Signal.t
  ; b_seg : Signal.t
  ; lvl : Signal.t
  ; drv : Signal.t
  ; a : Signal.t
  ; b : Signal.t
  ; mode : Signal.t (* 16 bits, absent bits 0 *)
  ; rx : Signal.t
  ; esrc : Signal.t
  ; eprev : Signal.t
  ; ed : Signal.t
  ; ed_n : Signal.t
  }

module Make (P : sig
    val p : params
  end) =
struct
  let p = P.p
  let () = check p
  let d = p.d
  let w = p.w
  let lb = Int.ceil_log2 d
  let nets_w = Int.max 1 p.nets
  let ft = p.feat

  module I = struct
    type 'a t =
      { clock : 'a
      ; reset : 'a
      ; tbase : 'a [@bits 16]
      ; pin_s : 'a
      ; lane_s : 'a [@bits 3]
      ; nets : 'a [@bits nets_w]
      ; wr : 'a
      ; op : 'a [@bits 2]
      ; f : 'a [@bits 9]
      ; wd : 'a [@bits 16]
      ; wd_q : 'a [@bits 16]
      ; f_q : 'a [@bits 9]
      ; rd : 'a
      }
    [@@deriving hardcaml]
  end

  module O = struct
    type 'a t =
      { pin_o : 'a
      ; pin_oe : 'a
      ; lane_o : 'a [@bits 3]
      ; lane_oe : 'a
      ; q : 'a [@bits d]
      ; txr : 'a
      ; rxv : 'a
      ; flags : 'a [@bits 4]
      ; busy : 'a
      }
    [@@deriving hardcaml]
  end

  let cell name inputs out =
    Map.find_exn
      (Instantiation.create () ~name:("sg13cmos5l_" ^ name) ~inputs ~outputs:[ out, 1 ])
      out
  ;;

  (* which mode bits exist *)
  let mode_present k =
    let edges = ft.es || ft.rsy || ft.stamp || ft.ck in
    match k with
    | 0 | 1 -> ft.drive
    | 2 -> ft.od
    | 3 -> ft.manch
    | 4 -> ft.ck
    | 5 -> p.nets > 0
    | 6 -> p.nets > 0
    | 7 -> p.nets > 2
    | 8 | 9 -> edges
    | 10 -> ft.es
    | 11 -> ft.rsy
    | 12 | 13 -> ft.mon
    | 14 -> ft.stamp
    | 15 -> ft.lanes
    | _ -> false
  ;;

  let build (i : Signal.t I.t) =
    let spec = Reg_spec.create ~clock:i.clock ~reset:i.reset () in
    let r ?enable x = reg spec ?enable x in
    let reset_b = lazy (~:(i.reset)) in
    (* a clock gate: a low-transparent latch on [en] (with the reset) and an
       and2 with the clock, as barrel.ml's (lgcp_1 is on the PDK's synth /
       PnR exclude lists) *)
    let cgate en =
      let q = cell "dllrq_1" [ "D", en; "GATE_N", i.clock; "RESET_B", Lazy.force reset_b ] "Q" in
      cell "and2_1" [ "A", i.clock; "B", q ] "X"
    in
    (* an enabled register: Sim, an enabled flop; Silicon, plain flops on
       a gated clock (no hold mux per bit) *)
    let gr ~en x =
      if p.silicon
      then reg (Reg_spec.create ~clock:(cgate en) ~reset:i.reset ()) x
      else r ~enable:en x
    in
    (* Storage of words the thread writes (config, the pending item's
       command): an enabled flop per bit (Sim), or a latch per bit opened
       by one clock gate per word, fed from the bus delayed a cycle
       (Silicon; [src_q] = [src] one cycle late). *)
    let store ~en ~src ~src_q idx =
      match idx with
      | [] -> []
      | _ ->
        if p.silicon
        then (
          let g = cgate en in
          List.map idx ~f:(fun k ->
            cell "dlhrq_1" [ "D", bit src_q k; "GATE", g; "RESET_B", Lazy.force reset_b ] "Q"))
        else bits_lsb (r ~enable:en (concat_lsb (List.map idx ~f:(fun k -> bit src k))))
    in
    let op_is k = i.wr &: (i.op ==:. k) in
    let w_item = op_is op_item
    and w_cfg = op_is op_cfg
    and w_stop = op_is op_stop
    and w_clr = op_is op_clr in
    let cfgw k = w_cfg &: (sel_bottom i.f 2 ==:. k) in
    let cstore ~en idx = store ~en ~src:i.wd ~src_q:i.wd_q idx in
    let mode =
      let idx = List.filter (List.init 16 ~f:Fn.id) ~f:mode_present in
      let tbl = List.zip_exn idx (cstore ~en:(cfgw r_mode) idx) in
      concat_lsb
        (List.init 16 ~f:(fun k ->
           Option.value (List.Assoc.find tbl k ~equal:Int.equal) ~default:gnd))
    in
    let mb k = bit mode k in
    let idle_lvl = mb m_idle_lvl
    and idle_drv = mb m_idle_drv
    and od_m = mb m_od
    and manch_m = mb m_manch
    and ck_m = mb m_ck
    and nsel = mb m_nsel
    and er = mb m_erise
    and ef = mb m_efall
    and es_m = mb m_es
    and rsy_m = mb m_rsy
    and mon_m = mb m_mon
    and arb_m = mb m_arb
    and st_m = mb m_stamp
    and ln_m = mb m_lanes in
    let csel = select mode 7 6 in
    let a = concat_lsb (cstore ~en:(cfgw r_a) (List.init w ~f:Fn.id))
    and b = concat_lsb (cstore ~en:(cfgw r_b) (List.init w ~f:Fn.id)) in
    let a_zero = a ==:. 0 in
    (* state *)
    let lw = if ft.lanes then 4 else 1 in
    let cnt = wire w
    and ph = wire 3
    and cv = wire 1
    and cs = wire 1
    and sg = wire 1
    and k_tx = wire 1
    and k_keep = wire 1
    and k_last = wire 1
    and k_rep = wire 1
    and k_seg = wire 1
    and left = wire lb
    and sr = wire d
    and buf = wire d
    and full = wire 1
    and res = wire 1
    and lvl = wire lw
    and drv = wire 1
    and eprev = wire 1
    and fl = wire 4 in
    let is_ph k = ph ==:. k in
    let p_off = is_ph ph_off
    and p_ch = is_ph ph_ch
    and p_rd = is_ph ph_rd
    and p_rw = is_ph ph_rw
    and p_cw = is_ph ph_cw in
    (* sources: rx is what reads take, esrc what edges are seen on *)
    let net =
      match p.nets with
      | 0 -> gnd
      | 2 -> mux (lsb csel) (bits_lsb i.nets)
      | _ -> mux csel (bits_lsb i.nets)
    in
    let netsel = nsel |: ck_m in
    let esrc = mux2 netsel net i.pin_s in
    let rx = mux2 (netsel &: ~:ck_m) net i.pin_s in
    let rise = esrc &: ~:eprev
    and fall = ~:esrc &: eprev in
    let ed = (er &: rise) |: (ef &: fall)
    and ed_n = (er &: fall) |: (ef &: rise) in
    (* events *)
    let tick = (p_ch |: p_rd) &: (cnt ==:. 1) in
    let lv0 = lsb lvl in
    let dom = drv &: ~:lv0 in
    let rs_ok = rsy_m &: ~:ck_m &: ~:sg &: ed &: ~:dom &: (p_ch |: p_rd) in
    let start_wait = ~:k_seg &: ~:k_tx &: (es_m |: rsy_m) in
    let off_start = p_off &: cv &: ~:cs &: ~:st_m &: (~:start_wait |: ed) in
    let ech = (p_ch &: (tick |: rs_ok)) |: off_start |: (p_cw &: ed_n &: a_zero) in
    let erd = (p_rd &: tick) |: (p_rw &: mux2 ck_m ed (rise |: fall)) in
    let c_start = ech &: cv &: ~:cs in
    let seg_start = c_start &: k_seg in
    let word_start = c_start &: ~:k_seg in
    let next_bit = ech &: cv &: cs in
    let wbit = word_start |: next_bit in
    let idle_end = ech &: ~:cv in
    let mrx = manch_m &: ~:k_tx in
    let last = left ==:. 0 in
    let lastrd = erd &: last in
    (* readback *)
    let lost_now = if ft.mon then arb_m &: erd &: k_tx &: drv &: lv0 &: ~:rx else gnd in
    let mis_now =
      if ft.mon
      then mon_m &: erd &: k_tx &: drv &: (rx ^: lv0) &: ~:(arb_m &: lv0 &: ~:rx)
      else gnd
    in
    let tx' = k_tx &: ~:lost_now
    and keep' = k_keep |: lost_now
    and rep' = k_rep |: lost_now
    and last' = k_last &: ~:lost_now in
    let pend = full &: ~:lost_now in
    (* the bus: an item goes into buf; the pending item's command into bk *)
    let blk = cv &: cs &: k_keep &: last in
    let txr = ~:full &: ~:res &: ~:blk in
    let item_ok = w_item &: txr &: ~:lost_now in
    let f_idx = List.init lb ~f:Fn.id @ [ f_tx; f_keep; f_last; f_rep; f_seg ] in
    let f_idx = if ft.drive then f_idx else List.filter f_idx ~f:(fun k -> k <> f_tx) in
    let bk =
      let tbl = List.zip_exn f_idx (store ~en:item_ok ~src:i.f ~src_q:i.f_q f_idx) in
      fun k -> Option.value (List.Assoc.find tbl k ~equal:Int.equal) ~default:gnd
    in
    let b_n = concat_lsb (List.init lb ~f:bk)
    and b_tx = bk f_tx
    and b_keep = bk f_keep
    and b_last = bk f_last
    and b_rep = bk f_rep
    and b_seg = bk f_seg in
    let frees = lastrd |: seg_start in
    let take_buf = pend &: (frees |: ~:cv) &: ~:w_stop in
    let rpt = lastrd &: ~:take_buf &: rep' in
    let rearm = rpt &: es_m &: ~:tx' in
    let tail = lastrd &: ~:take_buf &: ~:rep' in
    (* receive deposit, stamps *)
    let stamp_ev = st_m &: ed in
    let deposit = (lastrd &: keep') |: stamp_ev in
    let over_now = deposit &: res &: ~:(i.rd) in
    let dep_ok = deposit &: ~:over_now in
    (* the shift *)
    let rot = k_rep &: k_tx in
    let sr_sh1 = mux2 rot (lsb sr) rx @: select sr (d - 1) 1 in
    let sr_sh =
      if ft.lanes
      then
        mux2
          ln_m
          (select sr (d - 5) 0 @: mux2 rot (select sr (d - 1) (d - 4)) (i.lane_s @: i.pin_s))
          sr_sh1
      else sr_sh1
    in
    sr <== gr ~en:(take_buf |: erd) (mux2 take_buf buf sr_sh);
    let kk =
      gr
        ~en:(take_buf |: erd)
        (concat_lsb
           [ mux2 take_buf b_tx tx'
           ; mux2 take_buf b_keep keep'
           ; mux2 take_buf b_last last'
           ; mux2 take_buf b_rep rep'
           ; mux2 take_buf b_seg k_seg
           ; mux2 (take_buf |: rpt) b_n (left -:. 1)
           ])
    in
    k_tx <== bit kk 0;
    k_keep <== bit kk 1;
    k_last <== bit kk 2;
    k_rep <== bit kk 3;
    k_seg <== bit kk 4;
    left <== select kk (4 + lb) 5;
    cv <== r (mux2 w_stop gnd (mux2 take_buf vdd (mux2 (tail |: seg_start) gnd cv)));
    cs <== r (mux2 take_buf gnd (mux2 rearm gnd (mux2 wbit vdd cs)));
    sg <== r (mux2 w_stop gnd (mux2 ech seg_start sg));
    full <== r (mux2 w_stop gnd (mux2 item_ok vdd (mux2 (take_buf |: lost_now) gnd full)));
    let wdd = sel_bottom i.wd d in
    let dep_val = if ft.stamp then mux2 stamp_ev (sel_bottom i.tbase d) sr_sh else sr_sh in
    buf <== gr ~en:(item_ok |: dep_ok) (mux2 item_ok wdd dep_val);
    res <== r (mux2 dep_ok vdd (mux2 i.rd gnd res));
    (* the timer *)
    let load_a =
      (wbit &: ~:ck_m &: ~:mrx)
      |: (p_cw &: ed_n &: ~:a_zero)
      |: (p_rd &: rs_ok &: ~:tick)
      |: (erd &: mrx &: ~:ck_m &: ~:rearm)
    in
    let load_b = erd &: ~:ck_m &: ~:mrx &: ~:rearm in
    cnt
    <== gr
          ~en:(seg_start |: load_a |: load_b |: p_ch |: p_rd)
          (mux2 seg_start (sel_bottom sr w) (mux2 load_a a (mux2 load_b b (cnt -:. 1))));
    let phc k = of_int ~width:3 k in
    ph
    <== r
          (priority_select_with_default
             ~default:ph
             [ { With_valid.valid = w_stop; value = phc ph_off }
             ; { valid = seg_start; value = phc ph_ch }
             ; { valid = wbit; value = mux2 (ck_m |: mrx) (phc ph_rw) (phc ph_rd) }
             ; { valid = idle_end; value = phc ph_off }
             ; { valid = p_cw &: ed_n &: ~:a_zero; value = phc ph_ch }
             ; { valid = erd
               ; value = mux2 rearm (phc ph_off) (mux2 ck_m (phc ph_cw) (phc ph_ch))
               }
             ]);
    (* the pin *)
    let rep4 x = if lw = 1 then x else repeat x lw in
    let bit_now = lsb sr in
    let lvl_word1 = mux2 k_tx (bit_now ^: manch_m) idle_lvl in
    let lvl_word =
      if ft.lanes
      then mux2 ln_m (mux2 k_tx (select sr (d - 1) (d - 4)) (rep4 idle_lvl)) (rep4 lvl_word1)
      else lvl_word1
    in
    let mid = erd &: manch_m &: k_tx in
    let idle_now = w_stop |: (idle_end &: ~:sg) in
    lvl
    <== r
          (priority_select_with_default
             ~default:lvl
             [ { With_valid.valid = idle_now; value = rep4 idle_lvl }
             ; { valid = seg_start; value = rep4 k_keep }
             ; { valid = wbit; value = lvl_word }
             ; { valid = mid; value = rep4 bit_now }
             ]);
    drv
    <== r
          (priority_select_with_default
             ~default:drv
             [ { With_valid.valid = idle_now; value = idle_drv }
             ; { valid = seg_start |: wbit; value = k_tx }
             ]);
    eprev <== r esrc;
    let set = concat_lsb [ idle_end &: ~:k_last; over_now; mis_now; lost_now ] in
    let clr = mux2 w_clr (sel_bottom i.f 4) (zero 4) in
    fl <== r (set |: (fl &: ~:clr));
    let o =
      { O.pin_o = (if ft.od then lv0 &: ~:od_m else lv0)
      ; pin_oe = (if ft.od then drv &: ~:(od_m &: lv0) else drv)
      ; lane_o = (if ft.lanes then select lvl 3 1 else zero 3)
      ; lane_oe = (if ft.lanes then drv &: ln_m else gnd)
      ; q = buf
      ; txr
      ; rxv = res
      ; flags = fl
      ; busy = cv |: full |: ~:p_off
      }
    in
    let m =
      { ech
      ; erd
      ; wbit
      ; seg_start
      ; word_start
      ; idle_end
      ; lastrd
      ; take_buf
      ; item_ok
      ; deposit = dep_ok
      ; over_now
      ; lost_now
      ; mis_now
      ; blk
      ; ph
      ; cnt
      ; cv
      ; cs
      ; sg
      ; left
      ; sr
      ; buf
      ; full
      ; res
      ; k_tx
      ; k_keep
      ; k_last
      ; k_rep
      ; k_seg
      ; b_n
      ; b_tx
      ; b_keep
      ; b_last
      ; b_rep
      ; b_seg
      ; lvl
      ; drv
      ; a
      ; b
      ; mode
      ; rx
      ; esrc
      ; eprev
      ; ed
      ; ed_n
      }
    in
    o, m
  ;;

  let create i = fst (build i)
end
