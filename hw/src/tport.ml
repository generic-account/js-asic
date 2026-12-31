(* The timed pin port of the barrel engine: one per pin. Interface version
   [version] (docs/flow.md): the bus below (I, O, ops, f fields) and the
   barrel-side mapping; bump with any change to them. Its contract is
   hw/src/port_spec.ml (the one executable definition: the core's port,
   the proofs' ghost, the interpreter's port); this file is the RTL that
   refines it (hw/src/tport_props.ml, make formal; dsl/core/test/
   test_port_spec.ml compares the two on random streams).

   ==== 1. What is in the port, and why ====

   Rule (owner): only what is faster than an instruction can react goes in
   the port; the rest is software, with more slots if needed. A thread with
   s slots issues an instruction every k = 8/s cycles (k = 8 .. 1). From an
   event at cycle e, a dependent pin action with m instructions lands at
   <= e + m.k + 4, or + 3 more if the event was a pin read (2-cycle
   synchroniser, output register). P = cycles per bit at 60 MHz.

   IN the port:
   - Shift register, d = 16 bits, words of n = 1..d bits, LSB first, one
     item queued ahead, and a result register of its own (F8: a Put never
     waits on an unread result). Bit by bit in software costs >= 2
     instructions and one 7-cycle round trip per bit: P >= 2k + 7, so P >=
     23 at k = 8 and nothing cycle-exact even at k = 1. Below that: qspi
     (P = 1..2), eth10 (6, half-bit 3), jtag (8), spi target (5..10), biss
     (12), swd (15), uart 3.75M (16), sd (16), i2s (20).
   - Time base: a w = 12-bit counter with two config phases, a and b. A
     bit lasts a + b cycles and is read a cycles after its change. A
     segment holds a level for its own count. Edges then land on exact
     cycles with no instruction per edge.
   - Clock edge from a net (rise, fall or both; the net is synchronised
     outside the port, see 4): one E_read per sample edge and one E_change
     per change edge (optionally a cycles later, for t_hold): spi target,
     i2s, hdlc with an external clock, mdio/jtag targets, ps2.
   - Open drain (drive low only, release for 1): i2c, onewire, cec, dali,
     ps2, mdio, swd's pull-ups.
   - Readback compare (mon) and arbitration (arb), at the read of every
     driven bit: CAN (the sample point to the next change is 15 cycles at
     1M), i2c multi-master.
   - Resync (rsy, CAN SJW and hard sync): a selected edge re-times the
     current bit in the cycle it is seen.
   - Start on edge, with re-arm (es): uart at 3.75 Mbaud.
   - Edge timestamps (stamp): each selected edge returns tbase[d-1:0] as
     a result (the core's [Edges] timing).
   - 4 lanes (one leader per group): qspi P = 1..2.
   - Clock out (co): the port drives a clock (ck_o, routed to a pin by
     the chip's clock nets) from its own a/b phases.
   - Reads from a net (rnet): a tx / rx pair in lockstep.
   - The line coder (coder, section 7): a Mealy step per cell over rows of
     the chip's shared bank: NRZ, NRZI, Manchester, biphase, Miller, USB /
     HDLC / CAN stuffing, pulse codes, pin pairs, hunts as rows.
   - Pattern hunt (hs): an RX word first waits until the last n bits read
     equal its data (eth SFD, usb sync, biss / sd start bits).
   - until (x9, the core's coder [until]): a repeating RX word ends when a
     net (a condition entry's level) is high at one of its reads (usb's
     EOP, a frame on spi's cs); an item queued behind it starts at that
     end (the gated-segment rule, F17).
   - A segment that follows net 3 (the core's Seg [Follow], F15): copies,
     gated or inverted copies through the condition entry's LUT.

   NOT in the port (software or library): framing, parity, CRC (the
   barrel's CRC step), idle and end detection (a WAIT with a timeout),
   watch conditions (the condition unit), bit order (BREV), pulse width
   (stamps), "at T" (the barrel's delay segment, see 2).

   ==== 2. Interface (port side; one command per cycle) ====

   Inputs: wr, op[1:0], f[13:0], wd[15:0] (a command, when wr); rd (the
   result is taken); tbase[15:0] (+1 per cycle); pin_s, lane_s[2:0] (the
   pin and its 3 lane partners, synchronised); nets[nets-1:0]
   (synchronised signals chosen by the chip: condition entries' levels);
   bank, bank_f (the coder bank and its per-row flags, chip-wide, section
   7); wd_q, f_q (wd and f one cycle later: a chip-wide register, silicon
   only, see 6).
   Outputs: txr (an item is accepted this cycle), rxv (a result is held),
   q[d-1:0] (the result), flags[4:0] (sticky), busy, pin_o, pin_oe,
   lane_o[2:0], lane_oe, ck_o, ck_oe (the clock out, or the coder's aux
   pin; the chip routes it, bchip.ml's clock nets).

   op 0 ITEM (accepted only when txr)
     f[3:0] n - 1. f[4] tx: drive the pin. f[5] keep: return the word
     read, or, for a segment, its level. f[6] last: nothing follows (no
     underrun). f[7] rep: repeat while nothing is queued. f[8] seg. f[9]
     mon: readback compare on this word's driven bits; on a segment,
     follow: its level is net 3's, each cycle (a cycle later; [f_follow]).
     f[10] arb: arbitration on this word (a CAN frame: arb on its
     arbitration words, mon on the rest). mon / arb only in plain-timer
     modes (not ck, stamp; co is fine). f[11] late: set flag late when the
     item is accepted (the barrel's @T guard). f[12] raw: a segment that
     counts cycles whatever the tick select (the barrel's AT and DRV
     segments); on a word with the coder on, a raw word (section 7).
     f[13] alt (feature alt): the item runs at the second rate pair
     (section 3; a word, in plain timing only: not ck, co). wd[d-1:0]: the word, LSB sent first; a segment's count in wd[w-1:0]
     (0 means 2^w); with hs, an RX word's data is its hunt pattern.
     The kinds: TX word (tx); RX word (keep); TX with readback (tx, keep);
     segment (seg; level = f[5], driven = f[4]).
   op 1 CFG (only while ~busy). f[1:0]: 0 mode, 1 a, 2 b, 3 extended
     register number f[8:2] (f[10:9] = 0). wd: the value.
   op 2 STOP: drop the current and pending items and a held result (rxv
     := 0), go idle; the pin takes its idle level and drive (the clock
     cpol) in the next cycle.
   op 3 CLR: clear flags f[4:0].

   mode bits:
     0 idle_lvl, 1 idle_drv: the pin between items.
     2 od: open drain.
     3 ifol (feature ifol, version 7): the idle level follows net 3: while
       no item runs (phase off, not a segment) the pin's level is net 3's,
       each cycle, a cycle later (as a following segment's), driven per
       idle_drv (section 3; the core's coder [follow])
     4 ck: clocked by net[csel].
     5 nsel: edges (and plain reads) from net[csel], not the pin.
     7:6 csel.
     8 erise, 9 efall: the selected edges (ck: the sample edge; ed_n,
       the other one, is the change edge). An edge is a change of the
       edge source (pin, or net[csel] with nsel or ck) between two
       cycles, both under the same mode: the cycle after a mode write
       compares the new source with its own level a cycle before.
     10 es: RX words start on a selected edge, and their repeats re-arm.
     11 rsy: resync on selected edges.
     12 hs: RX words from idle hunt their pattern (feature hs; section 3).
     13 altr (feature alt): an alt item behind a non-alt one switches to
       the second pair only if the read that ended the item before read a
       1, behind an alt one it keeps that one's pair (section 3).
     14 stamp: timestamp each selected edge (no items).
     15 lanes: 4 lanes (leader).
   extended registers (CFG f[1:0] = 3, number x = f[8:2]; absent bits
   read 0):
     x0 rnet: bit 0 rn (reads from net[rsel]), 2:1 rsel.
     x1 ck: bit 0 co (clock out), 1 cpol (the clock's idle level), 2 cpha
       (1: data changes at the leading edge, read at the trailing), 3 cod
       (open-drain clock). cpol / cod also apply to the coder's aux.
     x8 tick (chip t = 8): bits 1:0, the timer's count unit: 0 one cycle,
       1 2^(t/2) cycles (16), 2 and 3 2^t cycles (256). It scales a, b and
       segment counts (not raw segments); see section 3.
     x9 until: bit 0 on, 2:1 esel (section 3).
     x10 a2, x11 b2 (feature alt): the second rate pair (w bits each).
     x15 coder (feature coder, section 7): 0 on, 1 din, 2 dout, 3 inv,
       10:8 base (Linecoder.port_word; bits 7:4 free).
     x127 (x_none): no register; a CFG to it changes nothing, so the
       barrel's PCFG p, x127 is only a wait for p's idle (the compiler's
       hand-over of a shared clock pin, bchip.ml).
   Legal configs (Port_spec's legal use): at most one of ck, stamp, co;
   rsy and es only with none of them; the coder not with ck, stamp, co,
   lanes (it steps on the plain timer's cells; aux is ck_o); hs not with
   es; lanes not with od, hs, mon / arb, until (the lanes are push-pull:
   with od they stay released). Legal items: a repeating TX word fills
   the register, n = d (lanes: d / 4 nibbles), without keep or arb (it
   rotates the whole register; rev-tport 1).
   Feature alt: alt items only on a port that has it; feature shadow: a
   word with mon and no tx (a shadow word) only on a port that has it,
   without arb or rep, not in hs mode.
   flags: 0 under, 1 over, 2 mis (readback mismatch; with the coder, a
     code violation of a read word), 3 lost (arbitration lost), 4 late
     (an item with f[11] was accepted: the barrel's @T was out of range
     or its port busy).

   Barrel side (as built: hw/src/barrel.ml's W stage translates the port
   instructions, bdecode.ml's P format; the chip, bchip.ml, wires the
   ports):
     OUT p, ra, n, flags -> ITEM, wd = ra, f[3:0] = n - 1, f[10:4] = the
       instruction's 7 flags (tx, keep, last, rep, seg, mon, arb; bisa.ml
       section 2), f[12] = its raw (aux 3).
     OUT/PSTART/DRV with @T (AT) -> only a delay segment: ITEM seg raw,
       last = 0, holding the pin's present level and drive, wd = d = T - w
       - 3, where w is the cycle it is written (one subtractor in W for
       all ports). Written to an idle port with 2 <= d <= 4095 (T - w in
       5..4098), the next item (the thread's next port instruction,
       written by T - 3) has its first level on the pin at exactly T.
       The guard (H3): otherwise the segment is written with f[11] (late
       is set when it is accepted): d <= 1 with count 1, so the next item
       starts as soon as it can; 4096 <= d < 2^15 with count 4095; on a
       busy port (busy in W) as it is, queued behind the current item.
     DRV p, r -> ITEM seg raw, last, level r[0], drive r[1], count 1 (the
       level holds after it).
     IN rd, p -> read q while rxv, rd = 1 in W. An n-bit RX word sits in
       q[d-1:d-n]; right-align with SHR (16 - n).
     PCFG p, reg, sub, ra -> CFG, f[1:0] = reg, f[8:2] = sub (blocks
       while busy: a wait for idle).
     PABORT p -> STOP.
     PSTAT rd, p -> rd = {late 7, busy 6, rxv 5, txr 4, flags[3:0]}; CLR
       of the flags read (late included).
     An item port instruction that saw txr in X but finds txr = 0 in W is
     not written and replays (the thread's PC goes back to it).

   ==== 3. Timing and the contract (Port_spec is its definition) ====

   Events: E_change (a bit, or a segment, begins: the pin takes its new
   level and drive in the next cycle) and E_read (the bit is read). The
   counter fires at 1, so a count of c loaded at an event fires c cycles
   later; with the tick select (x8) at u cycles a count (u = 16 or 256;
   1 in a raw segment), c u cycles later, exactly: a prescaler restarts at
   every load of the counter (every event).
   - Plain timer: E_change; E_read a cycles later; the next E_change b
     cycles after that. A segment's next E_change comes its count after
     its start.
   - ck: E_read at each sample edge seen on the net; E_change at the
     change edge (a = 0) or a cycles after it. Contract (the net's side):
     no sample edge from a change edge to its E_change, both included.
   - es: an RX word starts at the first selected edge after it is
     current: from idle; after an RX word, from that word's last read
     (its repeat, or the pending RX word, re-arms at once); after a TX
     word or a segment, from that item's end E_change, where the pin
     takes the RX word's release. rsy: an RX word from idle waits for the
     edge (hard sync); while counting, a selected edge (not while driving
     dominant 0 or timing a segment) re-times the bit: in the read phase
     the read moves to a after the edge, in the change phase the change
     happens now. An edge in the read's own cycle re-times that read too
     (version 4: linecode-2.md section 6).
   - Pins: pin_o = lvl & ~od, pin_oe = drv & ~(od & lvl). With feature
     odr (package token: C and R5) pin_oe is a flop loaded with that value
     of the next state: the same value in every cycle, without the static
     hazard of a gate of drv and lvl, which change in one edge (a released
     low segment, then a TX 1: a sub-ns pull-low on an open-drain line;
     rev-chip #6).
   - Clock out (co, x1; plain timer): ck = cpol while no word's bit is
     current. In a word's bit: cpha 0: cpol from E_change to E_read, ~cpol
     from E_read to the next E_change; cpha 1: the opposite. ck_o = ck &
     ~cod, ck_oe = co & ~(cod & ck). With co a late item is a pause (no
     under; the next item starts as from idle).
   - rnet (x0): every read samples net[rsel] instead of the pin; edges
     still come from the pin or net[csel].
   - Latency: an E_read in cycle r samples the pad as of r - 2; an event
     in cycle c puts the pin's new level on the pad in c + 1.
   - hs (mode 12): an RX word (keep, no tx) that starts from idle or after
     a segment first hunts: each read is dropped until the last n reads,
     newest at bit 0 (wire order; before the hunt the line counts as idle
     cells: idle_lvl, or with the coder the cell an idle line reads as,
     (idle_lvl ^ inv) & ~dout), equal wd[n-1:0]. The matching read is
     dropped too; the word's n bits are the next n reads.
   - until (x9 on, esel): a repeating RX word (keep, rep, no tx) ends at a
     read that sees net[esel] high (not while hunting): that read is no
     bit of it; if it took k >= 1 bits, they are deposited as a result.
     With x9 on each RX word's register starts as a 1 at bit d-1 (also at
     each repeat; also after a hunt's match), so a result is the word
     whose bits after the k-th are 1 0 0 .. (core.ml "until count"). An
     item queued behind it does not end it (the gated rule, F17): the port
     goes idle at that read (pin to idle, as STOP, without under) and the
     queued item starts as one written to the idle port in that cycle
     (its E_change 2 later). Its repeats keep its own n (the buffer then
     holds the queued item's; other repeats take the last accepted
     item's n, as a repeat after a loss).
   - follow (f[9] on a segment): while the segment is current the pin's
     level is net 3's (a cycle later), and it holds its last value after.

   Contract (the thread's side; the compiler's checker must prove it):
   - Start: an item written to an idle port in cycle w has its E_change at
     w + 2, and its first level is on the pin from w + 3.
   - Successor due: the item following one whose next E_change is at c
     must be written (accepted) by c - 2. txr is 1 whenever the queue has
     room: from the cycle after the current item left the buffer. If it
     is late, at c the port goes idle (pin to idle, unless the previous
     item was a segment, which holds), and flag under is set unless the
     previous item had last = 1 or co is on. A rep word repeats instead of
     underrunning, with the n of the last item written.
   - Results: a result is valid (rxv) from the cycle after the word's last
     read. It must be taken (rd while rxv) by the next deposit cycle; rd
     in that same cycle counts. Otherwise flag over is set and the new
     word is dropped (the old one stays). A held result does not stop
     items (F8, version 5).
   - Readback: at each E_read of a driven TX word with mon, mis is set if
     the read level differs from the driven one.
   - Shadow (feature shadow): a word with mon and no tx is run by the
     coder as a TX word (its cells, stuff bits included, are the expected
     levels; it ends as a TX word does) but the pin is not driven; at each
     E_read mis is set if the line differs from the expected level; its
     reads shift in as a readback's (raw cells, on take cells), deposited
     with keep. TDC by composition: the rx pin's own port resyncs on the
     bus edges, so its sample point is the secondary one.
   - Second rate pair (feature alt): an item runs at (a, b) or (a2, b2),
     decided when it becomes the current item (Port_spec.pair): from
     idle, its select f[13] unless altr; behind the item before (at its
     last read, or a segment's start) its select and (no altr; or, the
     item before an alt item, the pair it ran at; or, not alt, the read
     that ended it read a 1). The b after the item before's last read is already the new
     item's: the switch is at that read's sample point (CAN FD's BRS and
     CRC delimiter). Resync re-times with the current item's a. An item
     that comes after that last read starts as one from idle. With arb, a driven 1 read
     as 0 sets lost, the word becomes a repeating RX word, the pending
     item is dropped, and the drive is released at the next E_change.
   - Reset and STOP: idle, nothing queued, no result. CFG only while ~busy.
   The proofs (hw/src/tport_props.ml) check the RTL against Port_spec.

   ==== 4. Pins, sharing, groups ====

   The chip synchronises every pad once (2 flops). It gives each port its
   own pin as pin_s and 4 nets: the condition unit's entries 0..3 (their
   LUT outputs: a plain copy of a pin is that pin). A clock-and-data pair
   is one port with co, its ck_o routed to the clock pin by one of the
   chip's 4 clock nets (bchip.ml); or the data port clocked by the clock
   pin's net. The coder's pin pairs use the same route for their aux pin.
   A qspi group is 4 pins: the leader (lanes) drives io0 itself and io1..3
   through lane_o/lane_oe. Lanes shift MSB first, 4 bits per read: io3 =
   sr[d-1] .. io0 = sr[d-4], reads into the low nibble {lane_s, pin_s}; n
   counts nibbles.

   ==== 5. Parameters and classes ====

   d: 16 (4 only in the proofs). w: the counter, 12. tick: the prescaler's
   width t (8 on every class; 2 in the proofs). nets: 0, 2 or 4.
   features: each mode is a generator flag; an absent mode's bits read 0
   and cost nothing. until exists with nets, follow on driving ports with
   mon and 4 nets. Classes (bchip.ml; TT 8x4: ui in, uo out, uio bidir),
   all with rnet:
     ui   (5): no drive, od, mon, co: rx, ck, es, rsy, stamp, hs.
     uo   (7): no od, no stamp; co.
     uio  (7): all but lanes, with hs.
     lead (1): uio with lanes.

   ==== 6. Storage ====

   Every flop has the reset net as its asynchronous reset (no tie cells).
   - Config (mode, a, b, the extended registers) and the pending item's
     command (bk) are latches (sg13cmos5l_dlhrq_1, RESET_B from the reset
     net), each group opened by a clock gate on its write enable. A gate
     is barrel.ml's: an sg13cmos5l_dllrq_1 on the enable (low-transparent,
     reset) and an and2 with the clock (lgcp_1 is on the PDK's synth /
     PnR exclude lists).
   - The latches load wd_q/f_q (the bus one cycle late, so their D is
     stable while they are open, in the cycle after the write). They are
     safe as latches because nothing reads them in the cycle they are
     written, and CFG only happens when the port is idle (config), or
     the pending command is read the cycle after (bk).
   - The shift register, item buffer, result register, counter, hunt
     history and current-item flags are flops behind such gates. The sim
     build (silicon = false) uses enabled flops with the same timing.

   ==== 7. The line coder (feature coder; x15; linecode-2.md design S) ====

   The step is Linecoder.Step (hw/coder/linecoder.ml: the one definition,
   used here over Signal and by Port_spec over any Comb). The chip holds
   one bank of R = rows (8) rows, input [bank] (row r at bits r row_w ..;
   row {end, e1, e0}, entry {n, t, z, y}: 13 bits at R = 8), constant
   while the image runs (bchip 0x3300 + 2r, Bhost "bank"), and each row's
   flags {need, end} (Linecoder.Step.flags), computed once in the bank
   ([bank_f]). A port has its state s (3 bits) and pl (1), x15, an R:1 row
   mux and the step. With x15.on, a word's bit-timer cell (E_change,
   E_read a later, the next E_change b after it) is a cell of the code:
   - fresh: a word that starts from idle or after a segment: s := base,
     pl := the port's level (idle_lvl, or the segment's) ^ inv. After a
     raw word s = base. Words that follow words carry s and pl on.
   - TX word: at E_change the pin takes the step's level from row[s], pl
     and the head bit d (aux to ck_o); at E_read, if take, d is consumed;
     s, pl step. The word owns its cells up to the next cell that needs a
     bit: it ends (its last read) at the read where its bits are all taken
     (dn) and row[next s] is a data row (need), or, if it is last, row[next
     s] has end.
   - RX word: each E_read steps on the cell c read; if take, the bit is
     shifted in and counted; the word ends at its n-th bit. A violation
     (a constant row read at the other level) sets mis.
   - TX with keep (readback): reads shift in the raw cell, on take cells
     only; mon compares every cell; arb's lost only at a take cell, and
     the lost cell steps s and pl as read (the reader's step: CAN's stuff
     count follows the bus, not the 1 driven).
   - hs with the coder: the hunt compares the cells c' (after inv and
     dout), s stays at base, pl follows the line.
   - raw word (f[12] on a word; the barrel: OUT aux 3): every cell is the
     head bit (din, dout, inv apply), aux its complement, take 1, s :=
     base; it ends at its n-th cell.
   - aux: ck_o = the step's aux from each TX word's E_change, cpol outside
     TX words; ck_oe = drive (od: cod as for co).
   Interface (the compiler): Linecoder.pack ~rows the image's codes ->
   the bank (Bhost bank records: Linecoder.bank_words) and each line's
   packed code; its port's x15 = Linecoder.port_word; a = the cell's read
   point, a + b the cell; idle_lvl = the line's idle level.

   Area: hw/pkg_area.sh (docs/flow.md's table per version). *)
open! Base
open Hardcaml
open Signal

type features =
  { drive : bool
  ; od : bool
  ; ck : bool
  ; mon : bool
  ; rsy : bool
  ; es : bool
  ; stamp : bool
  ; lanes : bool
  ; co : bool (* clock out *)
  ; rnet : bool (* reads from net[rsel] *)
  ; hs : bool (* hunt of an RX word's start pattern *)
  ; coder : bool (* the line coder (section 7): x15, a row mux from the chip's bank *)
  ; alt : bool
    (* the second rate pair (x10 a2, x11 b2, mode bit 13 altr) and an item's
       select f[13] (section 3; package token of R5) *)
  ; ifol : bool
    (* with follow: mode bit 3, the idle level follows net 3 (the core's
       coder follow; package token of R5) *)
  ; shadow : bool
    (* with mon: a word with mon and no tx is a shadow word (section 3;
       package token of R5) *)
  ; odr : bool
    (* with od: pin_oe is a flop loaded with drv & ~(od & lvl) of the next
       state: the same value in every cycle as the gate, without its static
       hazard when drv and lvl change in one edge (package token, C / R5) *)
  ; tick : int
    (* the tick select (x8): 0 none; t > 0: the timer counts every cycle,
       every 2^(t/2)-th or every 2^t-th (chip: 8, /16 and /256) *)
  }

type params =
  { d : int
  ; w : int
  ; nets : int
  ; feat : features
  ; silicon : bool
  ; rows : int (* R, the coder bank's rows (the chip's; every class the same: I.bank) *)
  }

let version = 7
(* 7 (r5 W3d, docs/studies/canfd-brs.md option A): the second rate pair
   (feature alt: x10 a2, x11 b2, mode bit 13 altr, the item select f[13],
   the bus 81 shared bits) and shadow words (feature shadow: mon without
   tx); package tokens of R5; the study's TPORT_VARIANT gone.
   6 (r5 W3c): odr (feature, package token of C and R5): an open-drain
   pin's oe is a flop of the next state's drv & ~(od & lvl), the same
   value each cycle as version 5's gate, no static hazard (rev-chip #6).
   5 (r5 W3): the result register apart from the item buffer on every
   port (F8: txr = the queue has room); until (x9: lend on a net, the
   gated-segment rule F17); a segment with f[9] (mon) follows net 3
   (F15); the hunt's prefill is the idle cell; the bank's per-row flags
   come from the chip (bank_f); Manchester mode (mode bit 3), the code
   table (x2..x5), the coder's carrier and violation end (x15 bits 4..7),
   and the stuff / psel / hs1 generator flags retired. 4: the rsy rule (an
   edge in the read's own cycle re-times that read), the line coder
   (x15, I.bank, raw words on f[12]), the package R5. 3 (rev-tport): a
   repeating TX word legal with n = d only, no keep, no arb; lanes
   released under od; an es RX word after another item waits for its own
   edge; a mode write seeds the edge history from the new source; the AT
   window starts at T - w = 5. 2: late (f_late), the tick select, raw
   segments. *)

let all =
  { drive = true
  ; od = true
  ; ck = true
  ; mon = true
  ; rsy = true
  ; es = true
  ; stamp = true
  ; lanes = false
  ; co = true
  ; rnet = true
  ; hs = false
  ; coder = false
  ; alt = false
  ; ifol = false
  ; shadow = false
  ; odr = false
  ; tick = 8
  }
;;

let default = { d = 16; w = 12; nets = 4; feat = all; silicon = false; rows = 8 }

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
let f_mon = 9
let f_arb = 10
let f_late = 11 (* the barrel's @T guard: set flag late when the item is accepted *)
let f_raw = 12 (* a segment that counts cycles, not ticks (the barrel's AT and DRV); a raw coder word *)
let f_alt = 13 (* feature alt: the item's select of the second rate pair (a flop from f: no f_q bit) *)
let f_width = 14

(* the second rate pair (feature alt): a2, b2 (w bits each) *)
let x_a2 = 10
let x_b2 = 11

(* on a segment, f_mon: its level follows net 3 (the core's Seg Follow) *)
let f_follow = f_mon
let follow_net = 3

(* config registers ([f] 1:0 of a CFG write) *)
let r_mode = 0
let r_a = 1
let r_b = 2
let r_ext = 3 (* extended register number f[8:2] *)

(* extended registers *)
let x_rnet = 0 (* bit 0 rn, 2:1 rsel *)
let x_ck = 1 (* bit 0 co, 1 cpol, 2 cpha, 3 cod *)
let x_none = 127 (* no register: a CFG to it only waits (PCFG blocks while busy) *)

let xr_rn = 0
let xr_rsel = 1 (* 2 bits *)
let xc_co = 0
let xc_cpol = 1
let xc_cpha = 2
let xc_cod = 3

(* the tick select (feature tick): bits 1:0: 0 the timer counts every
   cycle, 1 every 2^(tick/2)-th, 2 (and 3) every 2^tick-th *)
let x_tick = 8

(* until: bit 0 on, 2:1 esel (the net whose level ends a repeating RX word) *)
let x_until = 9
let xu_on = 0
let xu_esel = 1

(* the line coder's config (feature coder; Linecoder.port_word): 0 on, 1
   din, 2 dout, 3 inv, 10:8 base *)
let x_coder = 15

(* the f of a CFG write of extended register x *)
let f_ext x = r_ext lor (x lsl 2)

(* mode bits *)
let m_idle_lvl = 0
let m_idle_drv = 1
let m_od = 2
let m_ck = 4
let m_nsel = 5
let m_csel = 6 (* 2 bits: 6, 7 *)
let m_erise = 8
let m_efall = 9
let m_es = 10
let m_rsy = 11
let m_hs = 12
let m_ifol = 3 (* feature ifol: the idle level follows net 3 *)
let m_altr = 13 (* feature alt: an alt item behind a non-alt one switches only on a 1 read (CAN FD's BRS) *)
let m_stamp = 14
let m_lanes = 15

(* flags *)
let fl_under = 0
let fl_over = 1
let fl_mis = 2
let fl_lost = 3
let fl_late = 4
let nflags = 5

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
  if p.feat.lanes && not p.feat.drive then raise_s [%message "Tport: lanes needs drive"];
  if p.feat.co && not p.feat.drive then raise_s [%message "Tport: co needs drive"];
  if p.feat.rnet && p.nets = 0 then raise_s [%message "Tport: rnet needs nets"];
  if p.feat.odr && not p.feat.od then raise_s [%message "Tport: odr needs od"];
  if p.feat.shadow && not p.feat.mon then raise_s [%message "Tport: shadow needs mon"];
  if p.rows < 2 || p.rows > 16 then raise_s [%message "Tport: rows 2..16"]
;;

(* until exists with nets; follow on a driving port with mon and net 3 *)
let has_until p = p.nets > 0
let has_follow p = p.feat.mon && p.nets = 4

(* Everything the proofs look at. *)
type monitor =
  { ech : Signal.t
  ; erd : Signal.t
  ; wbit : Signal.t
  ; seg_start : Signal.t
  ; word_start : Signal.t
  ; idle_end : Signal.t
  ; lastrd : Signal.t
  ; lend : Signal.t (* until ended the current word *)
  ; take_buf : Signal.t
  ; item_ok : Signal.t
  ; deposit : Signal.t
  ; over_now : Signal.t
  ; lost_now : Signal.t
  ; mis_now : Signal.t
  ; ph : Signal.t
  ; cnt : Signal.t
  ; cv : Signal.t
  ; cs : Signal.t
  ; sg : Signal.t
  ; sfol : Signal.t (* the current segment follows net 3 *)
  ; left : Signal.t
  ; k_n : Signal.t (* the current word's n - 1 (until ports: a repeat with an item pending reloads it) *)
  ; sr : Signal.t
  ; buf : Signal.t (* the pending item's word *)
  ; rq : Signal.t (* the result *)
  ; full : Signal.t
  ; res : Signal.t
  ; k_tx : Signal.t
  ; k_keep : Signal.t
  ; k_last : Signal.t
  ; k_rep : Signal.t
  ; k_seg : Signal.t
  ; k_mon : Signal.t
  ; k_arb : Signal.t
  ; b_mon : Signal.t
  ; b_arb : Signal.t
  ; cph : Signal.t (* the clock's phase: ck = cpol ^ cph *)
  ; xrnet : Signal.t (* extended register 0, 3 bits, absent bits 0 *)
  ; xck : Signal.t (* extended register 1, 4 bits *)
  ; xuntil : Signal.t (* extended register 9, 3 bits *)
  ; hunt : Signal.t
  ; hh : Signal.t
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
  ; pre : Signal.t (* the prescaler: cycles since the timer's load, [tick] bits *)
  ; xtick : Signal.t (* extended register 8, 2 bits *)
  ; sraw : Signal.t (* the current segment counts cycles (f_raw) *)
  ; k_raw : Signal.t
  ; b_raw : Signal.t
  ; late_now : Signal.t
  ; xcoder : Signal.t (* extended register 15, 11 bits *)
  ; cx_s : Signal.t (* the coder's state s *)
  ; cx_pl : Signal.t (* its pl *)
  ; cx_dn : Signal.t (* the current word's bits are all taken (Port_spec's gfull) *)
  ; k_alt : Signal.t (* the current item's pair (Port_spec's gsel) *)
  ; k_as : Signal.t (* the current item's select (Port_spec's q0alt; tport_props) *)
  ; b_alt : Signal.t (* the pending item's select *)
  ; a2 : Signal.t
  ; b2 : Signal.t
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
  let sb = Linecoder.sb_of_rows p.rows
  let row_w = Linecoder.row_w ~sb
  let ft = p.feat

  module I = struct
    type 'a t =
      { clock : 'a
      ; reset : 'a
      ; tbase : 'a [@bits 16]
      ; pin_s : 'a
      ; lane_s : 'a [@bits 3]
      ; nets : 'a [@bits nets_w]
      ; bank : 'a [@bits p.rows * row_w] (* the coder bank, row r at r * row_w (bchip) *)
      ; bank_f : 'a [@bits p.rows * 2] (* row r's {need, end} at 2r (Linecoder.Step.flags, bchip) *)
      ; wr : 'a
      ; op : 'a [@bits 2]
      ; f : 'a [@bits f_width]
      ; wd : 'a [@bits 16]
      ; wd_q : 'a [@bits 16]
      ; f_q : 'a [@bits f_width]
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
      ; ck_o : 'a
      ; ck_oe : 'a
      ; q : 'a [@bits d]
      ; txr : 'a
      ; rxv : 'a
      ; flags : 'a [@bits nflags]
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
    | 4 -> ft.ck
    | 5 -> p.nets > 0
    | 6 -> p.nets > 0
    | 7 -> p.nets > 2
    | 8 | 9 -> edges
    | 10 -> ft.es
    | 11 -> ft.rsy
    | 12 -> ft.hs
    | 13 -> ft.alt
    | 3 -> ft.ifol && has_follow p
    | 14 -> ft.stamp
    | 15 -> ft.lanes
    | _ -> false
  ;;

  (* which bits of the extended registers exist *)
  let xrnet_present k =
    match k with
    | 0 | 1 -> ft.rnet
    | 2 -> ft.rnet && p.nets > 2
    | _ -> false
  ;;

  (* the clock / aux output exists *)
  let aux_out = ft.co || (ft.coder && ft.drive)
  let xck_present k = if k = 0 then ft.co else k < 4 && aux_out
  let xtick_present k = ft.tick > 0 && k < 2
  let xuntil_present k = has_until p && (k = 0 || k = 1 || (k = 2 && p.nets > 2))
  let xcoder_present k = ft.coder && (k < 4 || (k >= Linecoder.xc_base && k < Linecoder.xc_base + sb))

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
    let cfgx x = cfgw r_ext &: (select i.f 8 2 ==:. x) in
    let cstore ~en idx = store ~en ~src:i.wd ~src_q:i.wd_q idx in
    (* a config word of [width] bits, only the [present] ones stored *)
    let creg ~en ~width present =
      let idx = List.filter (List.init width ~f:Fn.id) ~f:present in
      let tbl = List.zip_exn idx (cstore ~en idx) in
      concat_lsb
        (List.init width ~f:(fun k ->
           Option.value (List.Assoc.find tbl k ~equal:Int.equal) ~default:gnd))
    in
    let mode = creg ~en:(cfgw r_mode) ~width:16 mode_present in
    let xrnet = creg ~en:(cfgx x_rnet) ~width:3 xrnet_present in
    let xck = creg ~en:(cfgx x_ck) ~width:4 xck_present in
    let rn = bit xrnet xr_rn
    and rsel = select xrnet 2 1
    and co_m = bit xck xc_co
    and cpol = bit xck xc_cpol
    and cpha = bit xck xc_cpha
    and cod = bit xck xc_cod in
    let xtick = creg ~en:(cfgx x_tick) ~width:2 xtick_present in
    let xuntil = creg ~en:(cfgx x_until) ~width:3 xuntil_present in
    let un = bit xuntil xu_on
    and esel = select xuntil 2 1 in
    let xcoder = creg ~en:(cfgx x_coder) ~width:11 xcoder_present in
    let cx = bit xcoder Linecoder.xc_on
    and cx_din = bit xcoder Linecoder.xc_din
    and cx_dout = bit xcoder Linecoder.xc_dout
    and cx_inv = bit xcoder Linecoder.xc_inv
    and cx_base = select xcoder (Linecoder.xc_base + sb - 1) Linecoder.xc_base in
    let mb k = bit mode k in
    let idle_lvl = mb m_idle_lvl
    and idle_drv = mb m_idle_drv
    and od_m = mb m_od
    and ck_m = mb m_ck
    and nsel = mb m_nsel
    and er = mb m_erise
    and ef = mb m_efall
    and es_m = mb m_es
    and rsy_m = mb m_rsy
    and st_m = mb m_stamp
    and hs_m = mb m_hs
    and ln_m = mb m_lanes in
    let csel = select mode 7 6 in
    let a = concat_lsb (cstore ~en:(cfgw r_a) (List.init w ~f:Fn.id))
    and b = concat_lsb (cstore ~en:(cfgw r_b) (List.init w ~f:Fn.id)) in
    let a_zero = a ==:. 0 in
    (* feature alt: the second pair; k_alt, the pair the current item runs
       at (Port_spec's gsel) *)
    let k_alt = wire 1 in
    let a2, b2 =
      if ft.alt
      then
        ( concat_lsb (cstore ~en:(cfgx x_a2) (List.init w ~f:Fn.id))
        , concat_lsb (cstore ~en:(cfgx x_b2) (List.init w ~f:Fn.id)) )
      else (zero w, zero w)
    in
    let a_eff = if ft.alt then mux2 k_alt a2 a else a in
    (* state *)
    let lw = if ft.lanes then 4 else 1 in
    let cnt = wire w
    and ph = wire 3
    and cv = wire 1
    and cs = wire 1
    and sg = wire 1
    and sfol = wire 1
    and k_tx = wire 1
    and k_keep = wire 1
    and k_last = wire 1
    and k_rep = wire 1
    and k_seg = wire 1
    and k_mon = wire 1
    and k_arb = wire 1
    and cph = wire 1
    and hunt = wire 1
    and left = wire lb
    and k_n = wire lb
    and sr = wire d
    and buf = wire d
    and rq = wire d
    and full = wire 1
    and res = wire 1
    and lvl = wire lw
    and drv = wire 1
    and eprev = wire 1
    and k_raw = wire 1
    and sraw = wire 1
    and pre = wire (Int.max 1 ft.tick)
    and fl = wire nflags in
    let is_ph k = ph ==:. k in
    let p_off = is_ph ph_off
    and p_ch = is_ph ph_ch
    and p_rd = is_ph ph_rd
    and p_rw = is_ph ph_rw
    and p_cw = is_ph ph_cw in
    (* sources: rx is what reads take, esrc what edges are seen on *)
    let net_at s =
      match p.nets with
      | 0 -> gnd
      | 2 -> mux (lsb s) (bits_lsb i.nets)
      | _ -> mux s (bits_lsb i.nets)
    in
    let net = net_at csel in
    let netsel = nsel |: ck_m in
    let esrc = mux2 netsel net i.pin_s in
    let rx0 = mux2 (netsel &: ~:ck_m) net i.pin_s in
    let rx = if ft.rnet then mux2 rn (net_at rsel) rx0 else rx0 in
    let rise = esrc &: ~:eprev
    and fall = ~:esrc &: eprev in
    let ed = (er &: rise) |: (ef &: fall)
    and ed_n = (er &: fall) |: (ef &: rise) in
    (* the prescaler: the timer counts at [wrap] (every cycle, or every
       2^(tick/2)-th / 2^tick-th since its load, by x8; not in a raw
       segment) *)
    let wrap =
      if ft.tick = 0
      then vdd
      else (
        let s1 = ft.tick / 2 in
        let ones_of k = if k = 0 then vdd else sel_bottom pre k ==:. (1 lsl k) - 1 in
        let sel = mux2 (sg &: sraw) (zero 2) (select xtick 1 0) in
        mux sel [ vdd; ones_of s1; ones_of ft.tick; ones_of ft.tick ])
    in
    (* events *)
    let tick = (p_ch |: p_rd) &: (cnt ==:. 1) &: wrap in
    let lv0 = lsb lvl in
    let dom = drv &: ~:lv0 in
    let rs_ok = rsy_m &: ~:ck_m &: ~:sg &: ed &: ~:dom &: (p_ch |: p_rd) in
    let start_wait = ~:k_seg &: ~:k_tx &: (es_m |: rsy_m) in
    let off_start = p_off &: cv &: ~:cs &: ~:st_m &: (~:start_wait |: ed) in
    let es_park = p_ch &: tick &: ~:ed &: cv &: ~:cs &: ~:k_seg &: ~:k_tx &: es_m in
    let ech = (p_ch &: (tick |: rs_ok) &: ~:es_park) |: off_start |: (p_cw &: ed_n &: a_zero) in
    let erd = (p_rd &: tick &: ~:rs_ok) |: (p_rw &: ck_m &: ed) in
    let c_start = ech &: cv &: ~:cs in
    let seg_start = c_start &: k_seg in
    let word_start = c_start &: ~:k_seg in
    let next_bit = ech &: cv &: cs in
    let wbit = word_start |: next_bit in
    let idle_end = ech &: ~:cv in
    let last = left ==:. 0 in
    let bcur = lsb sr in
    let hunt_v = if ft.hs then hunt else gnd in
    (* the line coder (section 7): the row of the state from the chip's
       bank, the step (Linecoder.Step, the one definition), the next row's
       flags (need, end: the bank's, computed once) for the word end *)
    let cx = if ft.coder then cx else gnd in
    let cx_s = wire sb
    and cx_pl = wire 1
    and cx_dn = wire 1 in
    let module Cs = Linecoder.Step (Signal) in
    let rows = List.init p.rows ~f:(fun r -> select i.bank (((r + 1) * row_w) - 1) (r * row_w)) in
    let rflags = List.init p.rows ~f:(fun r -> select i.bank_f ((2 * r) + 1) (2 * r)) in
    (* fresh: a word from idle or after a segment starts at the base, with
       the port's level (before inv) as the previous cell *)
    let cx_fresh = word_start &: (p_off |: sg) in
    let cx_s_eff = mux2 cx_fresh cx_base cx_s in
    let cx_pl_eff = mux2 cx_fresh (lv0 ^: cx_inv) cx_pl in
    let cx_row = mux cx_s_eff rows in
    let cx_as tx =
      Cs.step ~sb ~row:cx_row ~tx ~bypass:k_raw ~d:bcur ~c:rx ~pl:cx_pl_eff ~din:cx_din ~dout:cx_dout ~inv:cx_inv ~base:cx_base
    in
    (* feature shadow: a word with mon and no tx runs the coder as a TX
       word (the expected cells), undriven (Port_spec.shadow) *)
    let k_sh = if ft.shadow then k_mon &: ~:k_tx &: ~:k_seg &: ~:k_arb else gnd in
    let k_txs = if ft.shadow then k_tx |: k_sh else k_tx in
    let cxo = cx_as k_txs in
    (* the reader's step of the same cell: s and pl after a lost cell *)
    let cxr = cx_as gnd in
    let nf = mux cxo.nxt rflags in
    let nx_need = bit nf 1
    and nx_end = bit nf 0 in
    (* a cell that takes a bit (every read without the coder) *)
    let btake = mux2 cx cxo.take vdd in
    (* until: a repeating RX word ends at a read that sees net[esel] (not
       while hunting; that read is no bit of it) *)
    let uword = if has_until p then un &: k_keep &: ~:k_tx &: k_rep else gnd in
    let lend = uword &: erd &: ~:hunt_v &: net_at esel in
    let erd_d = erd &: ~:hunt_v &: ~:lend in
    (* a read that takes a bit into the register (after a non-coder word's
       bits, none) *)
    let bit_in = erd_d &: btake &: (~:cx_dn |: cx) in
    let full_after = cx_dn |: (btake &: last) in
    (* the word end: RX at its n-th bit; TX when its bits are all taken
       and the next cell needs a bit, or (last) the next row has end; raw
       at its n-th cell; without the coder at its n-th bit *)
    let next_stop = mux2 (cx &: k_txs) (k_raw |: nx_need |: (k_last &: nx_end)) vdd in
    let lastrd = erd_d &: mux2 (cx &: ~:k_txs) (btake &: (last |: cx_dn)) (full_after &: next_stop) in
    (* hunt: the last n cells read (newest at bit 0; before the hunt, idle
       cells) against the item's data, n = left + 1 while hunting *)
    let hh = wire d in
    let rxd_h = mux2 cx cxo.cr rx in
    let hh_new = select hh (d - 2) 0 @: rxd_h in
    let hmask = concat_lsb (List.init d ~f:(fun j -> of_int ~width:lb j <=: left)) in
    let hunt_found = hunt_v &: erd &: ((hh_new ^: sr) &: hmask ==:. 0) in
    (* readback *)
    let lost_now = if ft.mon then k_arb &: erd &: k_tx &: drv &: lv0 &: ~:rx &: btake else gnd in
    let mis_now =
      if ft.mon
      then
        (k_mon &: erd &: k_tx &: drv &: (rx ^: lv0) &: ~:(k_arb &: lv0 &: ~:rx))
        |: (erd &: k_sh &: (rx ^: lv0))
      else gnd
    in
    let mis_now = mis_now |: (erd &: cx &: ~:hunt_v &: cxo.mis) in
    let tx' = k_tx &: ~:lost_now
    and keep' = k_keep |: lost_now
    and rep' = k_rep |: lost_now
    and last' = k_last &: ~:lost_now in
    let pend = full &: ~:lost_now in
    (* the bus: an item goes into buf, its command into bk, whenever the
       queue has room (F8: the result has its own register) *)
    let txr = ~:full in
    let item_ok = w_item &: txr &: ~:lost_now in
    let f_idx = List.init lb ~f:Fn.id @ [ f_tx; f_keep; f_last; f_rep; f_seg ] in
    let f_idx = if ft.drive then f_idx else List.filter f_idx ~f:(fun k -> k <> f_tx) in
    let f_idx = if ft.mon then f_idx @ [ f_mon; f_arb ] else f_idx in
    let f_idx = if ft.tick > 0 || ft.coder then f_idx @ [ f_raw ] else f_idx in
    let bk =
      let tbl = List.zip_exn f_idx (store ~en:item_ok ~src:i.f ~src_q:i.f_q f_idx) in
      fun k -> Option.value (List.Assoc.find tbl k ~equal:Int.equal) ~default:gnd
    in
    let b_n = concat_lsb (List.init lb ~f:bk)
    and b_tx = bk f_tx
    and b_keep = bk f_keep
    and b_last = bk f_last
    and b_rep = bk f_rep
    and b_seg = bk f_seg
    and b_mon = bk f_mon
    and b_arb = bk f_arb
    and b_raw = bk f_raw in
    (* the gated rule (F17): a word ended by until is not ended by what is
       queued; that item starts at the until end, as from idle *)
    let frees = (lastrd &: ~:uword) |: seg_start in
    let take_buf = pend &: (frees |: ~:cv) &: ~:w_stop in
    let rpt = lastrd &: ~:take_buf &: rep' in
    (* feature alt: the pending item's select (a flop from the bus's f, no
       f_q bit); its pair when it is taken (Port_spec.pair: behind a read
       of the current word, cv & erd, the bit it read; behind a segment's
       start cv; from idle neither); the b after the current item's last
       read is already the new item's pair *)
    let b_alt = if ft.alt then gr ~en:item_ok (bit i.f f_alt) else gnd in
    let altr = mb m_altr in
    let rbit = mux2 (cx &: ~:k_txs) cxo.bit rx in
    (* k_as: the current item's select (Port_spec.pair's palt) *)
    let k_as = if ft.alt then gr ~en:take_buf b_alt else gnd in
    let sel_new = b_alt &: (~:altr |: (cv &: mux2 k_as k_alt (erd &: rbit))) in
    (* a stop or a config write puts the first pair back (Port_spec's gsel) *)
    let sel_clr = w_stop |: w_cfg in
    k_alt <== (if ft.alt then gr ~en:(take_buf |: sel_clr) (mux2 sel_clr gnd sel_new) else gnd);
    let b_eff = if ft.alt then mux2 (mux2 take_buf sel_new k_alt) b2 b else b in
    (* es: an RX word starts at a selected edge after it is current. After
       an RX word's last read, when an RX word follows (its repeat, or the
       pending one taken), the port re-arms at once; after a TX word or a
       segment, at that item's end (es_park: the pin takes the RX word's
       release, then the word waits for its edge) *)
    let rearm = lastrd &: es_m &: ~:tx' &: mux2 take_buf (~:b_tx &: ~:b_seg) rep' in
    let tail = lastrd &: ~:take_buf &: ~:rep' in
    (* receive deposit, stamps; an until end deposits the bits so far
       when some were taken (left < n, or the coder's dn) *)
    let stamp_ev = st_m &: ed in
    let ldep = lend &: ((left <>: k_n) |: cx_dn) in
    let deposit = (lastrd &: keep') |: stamp_ev |: ldep in
    let over_now = deposit &: res &: ~:(i.rd) in
    let dep_ok = deposit &: ~:over_now in
    (* the shift; a repeating TX word rotates the whole register (legal
       for n = d only, section 2) *)
    let rot = k_rep &: k_tx in
    let rxd_s = mux2 (cx &: ~:k_txs) cxo.bit rx in
    let sr_sh1 = mux2 rot (lsb sr) rxd_s @: select sr (d - 1) 1 in
    let sr_sh =
      if ft.lanes
      then
        mux2
          ln_m
          (select sr (d - 5) 0 @: mux2 rot (select sr (d - 1) (d - 4)) (i.lane_s @: i.pin_s))
          sr_sh1
      else sr_sh1
    in
    (* until on: an RX word's register starts as a 1 at the top (at its
       take; in hs mode, where the register holds the pattern, at its
       start or after a hunt's match; at each repeat) *)
    let hunt_start = word_start &: hs_m &: ~:k_tx &: k_keep &: (p_off |: sg) in
    let hunt_start = if ft.hs then hunt_start else gnd in
    let marker = of_int ~width:d (1 lsl (d - 1)) in
    let hs_on = if ft.hs then hs_m else gnd in
    let b_sh = if ft.shadow then b_mon &: ~:b_tx &: ~:b_seg &: ~:b_arb else gnd in
    let mk_take = un &: ~:b_tx &: ~:b_seg &: ~:hs_on &: ~:b_sh in
    let mk = un &: ((word_start &: ~:k_tx &: hs_on &: ~:hunt_start) |: hunt_found |: (rpt &: ~:tx')) in
    let mk_take, mk = if has_until p then (mk_take, mk) else (gnd, gnd) in
    (* a repeating coded TX word has turned once when its bits are all
       taken: a constant cell's take after that does not turn it again *)
    let sr_in = bit_in &: ~:(rot &: cx_dn) in
    sr <== gr ~en:(take_buf |: sr_in |: mk) (mux2 take_buf (mux2 mk_take marker buf) (mux2 mk marker sr_sh));
    let kk =
      gr
        ~en:(take_buf |: erd)
        (concat_lsb
           [ mux2 take_buf b_tx tx'
           ; mux2 take_buf b_keep keep'
           ; mux2 take_buf b_last last'
           ; mux2 take_buf b_rep rep'
           ; mux2 take_buf b_seg k_seg
           ; mux2 take_buf b_n (mux2 rpt (mux2 uword k_n b_n) (mux2 (bit_in &: ~:last) (left -:. 1) left))
           ; (if ft.mon then mux2 take_buf b_mon k_mon else gnd)
           ; (if ft.mon then mux2 take_buf b_arb k_arb else gnd)
           ; (if ft.tick > 0 || ft.coder then mux2 take_buf b_raw k_raw else gnd)
           ])
    in
    k_tx <== bit kk 0;
    k_keep <== bit kk 1;
    k_last <== bit kk 2;
    k_rep <== bit kk 3;
    k_seg <== bit kk 4;
    left <== select kk (4 + lb) 5;
    (* the word's n (Port_spec q0n): a repeat reloads the last item
       accepted's (the buffer's; a repeat after a loss: the dropped
       item's), but an until word its own: it repeats with an item queued
       (F17), so the buffer holds that item's *)
    k_n <== (if has_until p then gr ~en:(take_buf |: (rpt &: ~:uword)) b_n else b_n);
    k_mon <== (if ft.mon then bit kk (5 + lb) else gnd);
    k_arb <== (if ft.mon then bit kk (6 + lb) else gnd);
    k_raw <== (if ft.tick > 0 || ft.coder then bit kk (7 + lb) else gnd);
    let stop_like = w_stop |: lend in
    cv <== r (mux2 stop_like gnd (mux2 take_buf vdd (mux2 (tail |: seg_start) gnd cv)));
    cs <== r (mux2 take_buf gnd (mux2 rearm gnd (mux2 wbit vdd cs)));
    sg <== r (mux2 stop_like gnd (mux2 (ech |: es_park) seg_start sg));
    let k_fol = if has_follow p then k_mon &: k_seg else gnd in
    sfol <== (if has_follow p then r (mux2 (stop_like |: es_park) gnd (mux2 ech (seg_start &: k_fol) sfol)) else gnd);
    sraw <== (if ft.tick > 0 then r (mux2 ech (seg_start &: k_raw) sraw) else gnd);
    full <== r (mux2 w_stop gnd (mux2 item_ok vdd (mux2 (take_buf |: lost_now) gnd full)));
    let wdd = sel_bottom i.wd d in
    (* a word that ends at a read that takes no bit (the coder's constant
       cells), or at its until end, deposits its register as it is *)
    let sr_dep = mux2 bit_in sr_sh sr in
    let dep_val = if ft.stamp then mux2 stamp_ev (sel_bottom i.tbase d) sr_dep else sr_dep in
    buf <== gr ~en:item_ok wdd;
    rq <== gr ~en:dep_ok dep_val;
    res <== r (mux2 w_stop gnd (mux2 dep_ok vdd (mux2 i.rd gnd res)));
    (* the timer *)
    let load_a = (wbit &: ~:ck_m) |: (p_cw &: ed_n &: ~:a_zero) |: (p_rd &: rs_ok) in
    let load_b = erd &: ~:ck_m &: ~:rearm in
    let load = seg_start |: load_a |: load_b in
    cnt
    <== gr
          ~en:(load |: ((p_ch |: p_rd) &: wrap))
          (mux2 seg_start (sel_bottom sr w) (mux2 load_a a_eff (mux2 load_b b_eff (cnt -:. 1))));
    (if ft.tick > 0
     then pre <== r (mux2 load (zero ft.tick) (mux2 (p_ch |: p_rd) (pre +:. 1) pre))
     else pre <== gnd);
    let phc k = of_int ~width:3 k in
    ph
    <== r
          (priority_select_with_default
             ~default:ph
             [ { With_valid.valid = stop_like |: es_park; value = phc ph_off }
             ; { valid = seg_start; value = phc ph_ch }
             ; { valid = wbit; value = mux2 ck_m (phc ph_rw) (phc ph_rd) }
             ; { valid = idle_end; value = phc ph_off }
             ; { valid = p_cw &: ed_n &: ~:a_zero; value = phc ph_ch }
             ; { valid = erd
               ; value = mux2 rearm (phc ph_off) (mux2 ck_m (phc ph_cw) (phc ph_ch))
               }
             ]);
    (* the pin *)
    let rep4 x = if lw = 1 then x else repeat x lw in
    let lvl_word1 = mux2 k_txs (mux2 cx cxo.lvl bcur) idle_lvl in
    let lvl_word =
      if ft.lanes
      then mux2 ln_m (mux2 k_tx (select sr (d - 1) (d - 4)) (rep4 idle_lvl)) (rep4 lvl_word1)
      else lvl_word1
    in
    let idle_now = stop_like |: (idle_end &: ~:sg) in
    let fnet = if has_follow p then net_at (of_int ~width:2 follow_net) else gnd in
    (* ifol: off and not a segment, the level is net 3's (Port_spec's idle_l) *)
    let ifol = if ft.ifol && has_follow p then mb m_ifol else gnd in
    let idle_l = mux2 ifol fnet idle_lvl in
    let lvl_d =
      priority_select_with_default
        ~default:(mux2 sfol (rep4 fnet) (mux2 (ifol &: p_off &: ~:sg) (rep4 fnet) lvl))
        [ { With_valid.valid = idle_now |: es_park; value = rep4 idle_l }
        ; { valid = seg_start; value = rep4 (mux2 k_fol fnet k_keep) }
        ; { valid = wbit; value = lvl_word }
        ]
    in
    lvl <== r lvl_d;
    let drv_d =
      priority_select_with_default
        ~default:drv
        [ { With_valid.valid = idle_now; value = idle_drv }
        ; { valid = es_park; value = gnd }
        ; { valid = seg_start |: wbit; value = k_tx }
        ]
    in
    drv <== r drv_d;
    (* the open-drain enable: drv & ~(od & lvl); with odr a flop of that
       value of the next state (od as a mode write leaves it: its latch
       loads wd_q the cycle after, the value the flop's next cycle sees) *)
    let pin_oe =
      if ft.od && ft.odr
      then (
        let od_d = mux2 (cfgw r_mode) (bit i.wd m_od) od_m in
        r (drv_d &: ~:(od_d &: lsb lvl_d)))
      else if ft.od
      then drv &: ~:(od_m &: lv0)
      else drv
    in
    (* the clock out: cpol while no word bit is current; in a bit, cpha for
       [E_change, E_read), ~cpha for [E_read, next E_change) *)
    (if aux_out
     then
       cph
       <== r
             (priority_select_with_default
                ~default:cph
                [ { With_valid.valid = idle_now |: seg_start |: rearm |: es_park; value = gnd }
                ; { valid = cx &: ~:co_m &: wbit; value = mux2 k_tx (cxo.aux ^: cpol) gnd }
                ; { valid = co_m &: wbit; value = cpha }
                ; { valid = co_m &: erd; value = ~:cpha }
                ])
     else cph <== gnd);
    (* hunt: an RX word starting from idle (or after a segment) with hs
       drops its reads until the last n equal its data (the pattern); the
       history starts as idle cells (with the coder: the cell an idle line
       reads as, c' = (idle ^ inv) & ~dout) *)
    let idle_cell = mux2 cx ((idle_lvl ^: cx_inv) &: ~:cx_dout) idle_lvl in
    (if ft.hs
     then (
       hunt <== r (mux2 (w_stop |: hunt_found) gnd (mux2 hunt_start vdd hunt));
       hh <== gr ~en:(hunt_start |: (hunt_v &: erd)) (mux2 hunt_start (repeat idle_cell d) hh_new))
     else (
       hunt <== gnd;
       hh <== zero d));
    (* the coder's state: fresh at a word's start from idle or a segment;
       stepped at each read of a coder word (while hunting only pl); dn:
       the word's bits are all taken *)
    (if ft.coder
     then (
       let st_en = erd &: cx in
       cx_s <== r (mux2 (cx_fresh &: cx) cx_base (mux2 (st_en &: ~:hunt_v) (mux2 lost_now cxr.nxt cxo.nxt) cx_s));
       cx_pl <== r (mux2 (cx_fresh &: cx) (lv0 ^: cx_inv) (mux2 st_en (mux2 lost_now cxr.pl_n cxo.pl_n) cx_pl));
       cx_dn <== r (mux2 (take_buf |: rpt |: lend |: w_stop) gnd (mux2 (erd_d &: full_after) vdd cx_dn)))
     else (
       cx_s <== zero sb;
       cx_pl <== gnd;
       cx_dn <== gnd));
    (* a mode write may switch the edge source: the cycle after it compares
       the new source with its own level, not the old source's *)
    let esrc_new =
      let wb k = if mode_present k then bit i.wd k else gnd in
      let wcsel = wb (m_csel + 1) @: wb m_csel in
      mux2 (wb m_nsel |: wb m_ck) (net_at wcsel) i.pin_s
    in
    eprev <== r (mux2 (cfgw r_mode) esrc_new esrc);
    (* late: an item marked f_late (the barrel's @T guard) is accepted *)
    let late_now = w_item &: txr &: ~:lost_now &: bit i.f f_late in
    let set = concat_lsb [ idle_end &: ~:k_last &: ~:co_m; over_now; mis_now; lost_now; late_now ] in
    let clr = mux2 w_clr (sel_bottom i.f nflags) (zero nflags) in
    fl <== r (set |: (fl &: ~:clr));
    let ck_now = cpol ^: cph in
    let o =
      { O.pin_o = (if ft.od then lv0 &: ~:od_m else lv0)
      ; pin_oe
      ; lane_o = (if ft.lanes then select lvl 3 1 else zero 3)
      ; lane_oe =
          (if ft.lanes then drv &: ln_m &: (if ft.od then ~:od_m else vdd) else gnd)
        (* lanes are push-pull: with od (not legal with lanes) they stay
           released, no lane drives a 1 against a peer *)
      ; ck_o = (if aux_out then ck_now &: ~:cod else gnd)
      ; ck_oe = (if aux_out then (co_m |: (cx &: drv)) &: ~:(cod &: ck_now) else gnd)
      ; q = rq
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
      ; lend
      ; take_buf
      ; item_ok
      ; deposit = dep_ok
      ; over_now
      ; lost_now
      ; mis_now
      ; ph
      ; cnt
      ; cv
      ; cs
      ; sg
      ; sfol
      ; left
      ; k_n
      ; sr
      ; buf
      ; rq
      ; full
      ; res
      ; k_tx
      ; k_keep
      ; k_last
      ; k_rep
      ; k_seg
      ; k_mon
      ; k_arb
      ; b_mon
      ; b_arb
      ; cph
      ; xrnet
      ; xck
      ; xuntil
      ; hunt
      ; hh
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
      ; pre
      ; xtick
      ; sraw
      ; k_raw
      ; b_raw
      ; late_now
      ; xcoder
      ; cx_s
      ; cx_pl
      ; cx_dn
      ; k_alt
      ; k_as
      ; b_alt
      ; a2
      ; b2
      }
    in
    o, m
  ;;

  let create i = fst (build i)
end
