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
   - Clock out (co, prior-art #3): the port drives a clock (ck_o, routed
     to a pin by the chip's clock nets) from its own a/b phases, idle
     while it has no word: our-clock lines (jtag, swd, qspi, sd, mdio,
     biss) need no clock-port item per word, and a late item is a pause.
   - Reads from a net (rnet): a TX word with keep reads another pin (the
     rx of a tx/rx pair) in lockstep: one item per word does both.
   - The line-code table (code, section 7): NRZ, inversion, NRZI,
     Manchester, biphase mark / space, differential Manchester, Miller,
     pulse-width bits (ws2812, dshot, DCC, joybus) and pin pairs (ARINC
     429, SpaceWire data-strobe, AMI) as table constants; receive decodes
     by the same table (a violation sets mis).
   - Pattern hunt (hs): an RX word first waits until the last n bits read
     equal its data (eth SFD at P = 6, usb sync, biss / sd start bits on
     our clock at P = 12..16, where the next item could not be queued in
     time after a bit found by software).

   - Line features (section 9; package tokens: port 1 of the mux
     packages, not in the default classes): bit
     stuffing (stuff), NRZI / NRZ-M / inverted NRZ (nrzi), the end of an
     RX word on a net (lend: USB's SE0, a chip select) and the pin pair
     (pair: USB's D-). USB full speed (P = 5) needs all four: in software
     NRZI and stuffing are about 5 instructions a bit, against 1.25 at
     one thread's issue limit (docs/studies/usb-fs.md).

   NOT in the port (software; slots as noted):
   - Bit stuffing without the flag. usb_ls P = 40: about 5 instructions
     per bit (k = 8 gives 5), so 2 slots. can P = 60/120: 1..2 slots.
     hdlc P = 30: 2 slots. These run on 1..8-bit words; the port's n lets
     a thread send up to a stuff point and continue. NRZI is then the
     code table's.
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
   - clocked (our clock): the data port with co (extended register 1);
     the chip routes its ck_o to the clock pin (bchip's clock nets). A
     second data pin (jtag tdo) is a port clocked by the clock pin's net,
     or the data port reads it with rnet (lockstep). A free-running clock
     without data: a repeating word with co.
   - open-drain clock: cod.
   - clocked_by: mode ck, csel = the clock's net, the edges, a = t_hold.
   - resync: rsy.
   - turnaround: per item. An RX word or a tx = 0 segment releases the
     pin; idle_drv says what the pin does between items.

   ==== 2. Interface (port side; one command per cycle) ====

   Inputs: wr, op[1:0], f[12:0], wd[15:0] (a command, when wr); rd (the
   result is taken); tbase[15:0] (+1 per cycle); pin_s, lane_s[2:0] (the
   pin and its 3 lane partners, synchronised); nets[nets-1:0]
   (synchronised signals chosen by the chip); wd_q, f_q (wd and f one
   cycle later: a chip-wide register, silicon only, see 6).
   Outputs: txr (an item is accepted this cycle), rxv (a result is held),
   q[d-1:0] (the result), flags[4:0] (sticky), busy, pin_o, pin_oe,
   lane_o[2:0], lane_oe, ck_o, ck_oe (the clock out, or the code table's
   aux pin; the chip routes it, bchip.ml's clock nets).

   op 0 ITEM (accepted only when txr)
     f[3:0] n - 1. f[4] tx: drive the pin. f[5] keep: return the word
     read, or, for a segment, its level. f[6] last: nothing follows (no
     underrun). f[7] rep: repeat while nothing is queued. f[8] seg. f[9]
     mon: readback compare on this word's driven bits. f[10] arb:
     arbitration on this word (a CAN frame: arb on its arbitration words,
     mon on the rest). mon / arb only in plain-timer modes (not manch,
     ck, stamp; co is fine). f[11] late: set flag late when the item is
     accepted (the barrel's @T guard). f[12] raw: a segment that counts
     cycles whatever the tick select (the barrel's AT and DRV segments).
     The thread's OUT can set neither (its flags are f[10:4]).
     wd[d-1:0]: the word, LSB sent first; a segment's count in wd[w-1:0]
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
     3 manch: Manchester.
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
     13 (free)
     14 stamp: timestamp each selected edge (no items).
     15 lanes: 4 lanes (leader).
   extended registers (CFG f[1:0] = 3, number x = f[8:2]; absent bits
   read 0):
     x0 rnet: bit 0 rn (reads from net[rsel]), 2:1 rsel.
     x1 ck: bit 0 co (clock out), 1 cpol (the clock's idle level), 2 cpha
       (1: data changes at the leading edge, read at the trailing), 3 cod
       (open-drain clock). cpol / cod also apply to the code table's aux.
     x2, x3, x4: the code table, phase 0, 1, 2 (section 7).
     x5 code: bit 0 on, 1 k3 (3 phases a bit, else 2), 5:2 the state LUT.
     x6 stuff (feature stuff, section 9), x7 psel (A/B, not built:
       section 8).
     x8 tick (feature tick, chip t = 8): bits 1:0, the timer's count unit:
       0 one cycle, 1 2^(t/2) cycles (16), 2 and 3 2^t cycles (256). It
       scales a, b and segment counts (not raw segments); see section 3.
     x9 line (features nrzi, lend, pair; section 9): bit 0 rel, 1 inv,
       2 end, 4:3 esel, 5 pair; 6 keep (feature ahead with lend, section
       10).
     x127 (x_none): no register; a CFG to it changes nothing, so the
       barrel's PCFG p, x127 is only a wait for p's idle (the compiler's
       hand-over of a shared clock pin, bchip.ml).
   Legal configs: at most one of manch, ck, stamp, co; rsy and es only
   with none of them; code not with manch, ck, stamp, rsy or lanes; hs not
   with es; lanes not with od; stuff, rel and inv only in a plain timer
   (none of manch, ck, stamp, code, lanes), stuff with k >= 1; pair not
   with co, code or od (the lanes are push-pull: with od they stay
   released). Legal items: a repeating TX word fills the register, n = d
   (lanes: d / 4 nibbles), without keep or arb: it rotates the whole
   register, so a shorter word would repeat with the bits above it, and
   its reads would not be kept (rev-tport 1; the compiler sends none, the
   image builder rejects one). A segment with rep is a gated segment
   (feature ahead with lend, section 10; F17); without ahead, rep on a
   segment does nothing.
   flags: 0 under, 1 over, 2 mis (readback mismatch; with the code table,
     a code violation of a read word; with stuff, a stuff error), 3 lost
     (arbitration lost; with lend, an RX word ended on the net), 4 late (an item with f[11] was accepted: the
     barrel's @T was out of range or its port busy).

   Barrel side (as built: hw/src/barrel.ml's W stage translates the port
   instructions, bdecode.ml's P format; the chip, bchip.ml, wires one
   port per pin):
     OUT p, ra, n, flags -> ITEM, wd = ra, f[3:0] = n - 1, f[10:4] = the
       instruction's 7 flags (tx, keep, last, rep, seg, mon, arb; bisa.ml
       section 2). The chip zero-extends the barrel's f to 11 bits.
     OUT/PSTART/DRV with @T (AT) -> only a delay segment: ITEM seg raw,
       last = 0, holding the pin's present level and drive, wd = d = T - w
       - 3, where w is the cycle it is written (one subtractor in W for
       all ports). Written to an idle port with 2 <= d <= 4095 (T - w in
       5..4098), the next item (the thread's next port instruction,
       written by T - 3) has its first level on the pin at exactly T
       (d = 1 cannot be: the segment holds the buffer in w + 1, so the
       item is accepted at w + 2 = T - 2, a cycle after its due).
       The guard (H3): otherwise the segment is written with f[11] (late
       is set when it is accepted): d <= 1 (T past or too near; d as a
       signed 16-bit number) with count 1, so the next item starts as
       soon as it can; 4096 <= d < 2^15 with count 4095; on a busy port
       (busy in W) as it is, queued behind the current item.
     PSTART p, n, flags -> ITEM with keep (an RX word at once; with mode
       es, on the edge).
     DRV p, r -> ITEM seg raw, last, level r[0], drive r[1], count 1 (the
       level holds after it).
     IN rd, p -> read q while rxv, rd = 1 in W. An n-bit RX word sits in
       q[d-1:d-n]; right-align with SHR (16 - n).
     PCFG p, reg, sub, ra -> CFG, f[1:0] = reg, f[8:2] = sub (blocks
       while busy: a wait for idle).
     PABORT p -> STOP.
     PSTAT rd, p -> rd = {late 7, busy 6, rxv 5, txr 4, flags[3:0]}; CLR
       of the flags read (late included).
     pin_s, nets[] come synchronised from the chip (2 flops per pad, 4
       chip-wide nets), not per port.
     An item port instruction that saw txr in X but finds txr = 0 in W
       (a keep word reached its last bit in between) is not written and
       replays (the thread's PC goes back to it).

   ==== 3. Timing and the contract ====

   Events: E_change (a bit, or a segment, begins: the pin takes its new
   level and drive in the next cycle) and E_read (the bit is read). The
   counter fires at 1, so a count of c loaded at an event fires c cycles
   later; with the tick select (x8) at u cycles a count (u = 16 or 256;
   1 in a raw segment), c u cycles later, exactly: a prescaler restarts at
   every load of the counter (every event), and the counter steps once
   every u cycles from there. So a phase is c u cycles (c <= 2^w: 4096 u),
   on the same cycle grid as with u = 1 (lines whose phases exceed 4095
   cycles: dali, cec, ir_nec).
   - Plain timer: E_change; E_read a cycles later; the next E_change b
     cycles after that. A segment's next E_change comes its count after
     its start. (Code table: section 7.)
   - ck: E_read at each sample edge seen on the net; E_change at the
     change edge (a = 0) or a cycles after it. A TX word's first bit is
     driven at its start (preload). Contract (the net's side): no sample
     edge from a change edge to its E_change (a, scaled by the tick,
     cycles later), both included; one there is not read (rev-tport 6;
     the DSL's clocked_by keeps 3 + t_hold < min_period / 2 - 1).
   - Manchester TX: E_change drives ~bit, E_read (a later) drives bit.
     RX: an E_read at every edge, at least a + 1 cycles apart.
   - es: an RX word starts at the first selected edge after it is
     current: from idle; after an RX word, from that word's last read
     (its repeat, or the pending RX word, re-arms at once); after a TX
     word or a segment, from that item's end E_change, where the pin
     takes the RX word's release. rsy: an RX word from idle waits for the
     edge (hard sync);
     while counting, a selected edge (not while driving dominant 0 or
     timing a segment) re-times the bit: in the read phase the read moves
     to a after the edge, in the change phase the change happens now.
   - Pins: pin_o = lvl & ~od, pin_oe = drv & ~(od & lvl). With feature
     odr (package token, the od classes of the mux packages) pin_oe is a
     flop loaded with that value of the next state: the same value in
     every cycle, without the static hazard of a gate of drv and lvl,
     which change in one edge (a released low segment, then a TX 1: a
     sub-ns pull-low on an open-drain line; rev-chip #6).
   - Clock out (co, x1; plain timer): ck = cpol while no word's bit is
     current (idle, a segment, a pause, after STOP). In a word's bit, TX
     or RX: cpha 0: cpol from E_change to E_read, ~cpol from E_read to the
     next E_change (the edge leaving idle is at E_read: SPI mode 0/3, JTAG
     TCK); cpha 1: the opposite (leading edge at E_change, the read at the
     trailing edge). ck changes in the cycle after its event, as the pin
     does, so data and clock change in the same cycle. ck_o = ck & ~cod,
     ck_oe = co & ~(cod & ck). With co a late item is a pause: at the due
     E_change the port goes idle (pin to idle, ck to cpol) and under is
     not set; the next item starts as from idle (its E_change 2 cycles
     after its write), so a pause only stretches the clock's cpol phase.
     RX words clock too (their data pin released); lanes work with co.
   - rnet (x0): every read (E_read of RX words and of TX words with keep,
     mon / arb, the code table's samples, hs, psel's own bit) samples
     net[rsel] instead of the pin; edges (es, rsy, ck) still come from the
     pin or net[csel] (nsel).
   - Latency (for choosing a): a pad's level in cycle t is in pin_s and in
     every net (a mux of synchronised pins) in cycle t + 2: an E_read in
     cycle r samples the pad (own pin, or the net's pin) as of r - 2. Our
     own outputs: an event in cycle c puts the pin's (and ck's) new level
     on the pad in c + 1. So a target that changes its data d cycles after
     our clock edge from the event at c is read correctly by an E_read at
     r >= c + 3 + d (cpha 0 jtag-like, tdo changing at our falling edge
     at the E_change: a >= 3 + d). A uo port reads back its own pad
     (pin_s = its output, synchronised): its change at c is seen from c + 3.
   - hs (mode 12): an RX word (keep, no tx) that starts from idle or after
     a segment first hunts: the timer (and co's clock) runs, and each read
     is dropped until the last n reads, newest at bit 0 (wire order; before
     the hunt the line counts as idle_lvl bits), equal wd[n-1:0] (the
     item's data). The matching read is dropped too; the word's n bits are
     the next n reads. Its repeats (rep) and the following items do not
     hunt, until the port is idle again (STOP, an underrun). With n = 1 and
     wd = ~idle_lvl: the start bit. txr is 1 while hunting (the keep
     word's last-bit block starts when the hunt ends). hs1 (a generator
     flag) compares the last read only (wd[0]).

   Contract (the thread's side; the compiler's checker must prove it):
   - Start: an item written to an idle port in cycle w has its E_change at
     w + 2, and its first level is on the pin from w + 3.
   - Successor due: the item following one whose next E_change is at c
     must be written (accepted) by c - 2. It may be written once txr is
     1. txr is 1 from the cycle after the current item left the buffer
     (one cycle after it was written to an idle port), except while a
     keep word is in its last bit, when the result needs the buffer
     (not with feature ahead, section 10). If
     it is late, at c the port goes idle (pin to idle, unless the previous
     item was a segment, which holds), and flag under is set unless the
     previous item had last = 1 or co is on. A rep word repeats instead of
     underrunning; it repeats with the n of the last item written (a TX
     word, legal with n = d only, sends its bits again). An
     item written in the cycle of a repeating word's last read takes
     effect after the repeat.
   - Results: a result is valid (rxv) from the cycle after the word's last
     read. It must be taken (rd while rxv) by the next deposit cycle; rd
     in that same cycle counts. Otherwise flag over is set and the new
     word is dropped (the old one stays). While a result is held, txr = 0
     (not with feature ahead: the result has its own register).
   - Readback: at each E_read of a driven TX word with mon, mis is set if
     the read level differs from the driven one. With arb, a driven 1 read
     as 0 is not a mismatch: it sets lost, the word becomes a repeating RX
     word (kept, so the thread reads what follows), the pending item is
     dropped, and the drive is released at the next E_change. The thread
     STOPs.
   - Reset and STOP: idle, nothing queued, no result. CFG only while ~busy.
   - late: the barrel's AT (above) out of range or on a busy port sets
     flag late; the pin then shows the wrong delay, as no promise holds.
   A late thread never corrupts bits; it only sets a flag. The proofs
   (hw/src/tport_props.ml) check these rules: exact event times (with
   the tick select and raw segments), no lost or duplicated bits, the
   flags exactly (late included), pins, oe and the clock, the code table
   and the hunt.

   ==== 4. Pins, sharing, groups ====

   One port per pin (20 in bchip.ml). The chip synchronises every pad
   once (2 flops). It gives each port its own pin as pin_s and 4 nets:
   other pins, chosen at config time. Nets are clock pins, partner pins,
   or the rx pin of a tx/rx pair (rnet). Plain reads use pin_s (nsel or
   rnet: a net). A clock-and-data pair is one port with co, its ck_o
   routed to the clock pin by one of the chip's 4 clock nets (bchip.ml:
   0x3210 + k the source port, 0x3220 + p the pin's driver); or the data
   port clocked by the clock pin's net. The code table's pin pairs use
   the same route for their aux pin. A qspi group is 4 pins: the leader
   (lanes) drives io0 itself and io1..3 through lane_o/lane_oe; the chip
   selects the leader's lane outputs for those pins, and their own ports
   stay idle. Lanes shift MSB first, 4 bits per read: io3 = sr[d-1] ..
   io0 = sr[d-4], reads into the low nibble {lane_s, pin_s}; n counts
   nibbles. oe: pin_oe as above. A pin with a TX word or a driven segment
   drives; RX words and tx = 0 segments release; between items idle_drv
   applies.

   ==== 5. Parameters and classes ====

   d: 16 (8 for lite ports; 4 only in the proofs). w: the counter, 12
   (2^12 cycles = 68 us per phase; slower lines use the tick select: 1.1
   ms at 16, 17.5 ms at 256). tick: the prescaler's width t (8 on every
   class; 2 in the proofs). nets:
   0, 2 or 4. features: each mode is a generator flag; an absent mode's
   bits read 0 and cost nothing.
   Classes (bchip.ml; TT 8x4: ui in, uo out, uio bidir), all with rnet:
     ui   (5): no drive, od, mon, co: rx, ck, manch rx, es, rsy, stamp, hs.
     uo   (7): no od, no stamp; co (mon via a net, e.g. CAN RX on a ui pin).
     uio  (7): all but lanes, with the code table and hs.
     lead (1): uio with lanes.

   ==== 6. Storage ====

   Every flop has the reset net as its asynchronous reset (no tie cells).
   - Config (mode, a, b, the extended registers) and the pending item's
     command (bk) are latches (sg13cmos5l_dlhrq_1, RESET_B from the reset
     net), each group opened by a clock gate on its write enable. A gate
     is barrel.ml's: an sg13cmos5l_dllrq_1 on the enable (low-transparent,
     reset) and an and2 with the clock, the same timing as an lgcp (lgcp_1
     is on the PDK's synth / PnR exclude lists).
   - The latches load wd_q/f_q (the bus one cycle late, so their D is
     stable while they are open, in the cycle after the write). They are
     safe as latches because nothing reads them in the cycle they are
     written, and CFG only happens when the port is idle (config), or
     the pending command is read the cycle after (bk).
   - The shift register, buffer, counter, hunt history and current-item
     flags are flops behind such gates. The sim build (silicon = false)
     uses enabled flops with the same timing.

   ==== 7. The line-code table (feature code; x2..x5) ====

   With x5.on, a word's bit is 2 phases (k3 = 0) or 3 (k3 = 1). Phase j's
   entry is register x2 + j, bits 6:0 for data bit d = 0, 13:7 for d = 1
   (d: the bit being sent; an RX word uses d = 0's lengths and aux). An
   entry: bits 2:0 the pin op, 5:3 the aux op, 6 len (the phase lasts b,
   else a). An op (v, rel, xs) gives a level from the one before (cur)
   and the state s: (rel & cur) ^ v ^ (xs & s): set 0 / set 1 / hold /
   toggle, and s-dependent forms. Timing: the bit's E_change starts phase
   0; with 3 phases phase 0's end is a sample (no read), phase 1 starts;
   the last phase starts at the E_read (the bit is shifted there); the
   next E_change ends it. Each phase's level (pin and aux) is set in the
   cycle after its start, as pin and ck are. The aux level drives ck_o /
   ck_oe (with cpol as its level outside words, cod as for co).
   State s: 0 from idle; at each E_read s := lut[2 d + s] (d the bit sent,
   or decoded). Receive (RX words and TX words with keep): the line is
   sampled at each phase end before the read; the bit is the d for which
   every sample equals the level its entry gives (from the line's level
   before the bit: the sample before, or at a word's start from idle the
   line then; after the read, the last phase's op on the read). If both
   or neither d fit: the raw read; neither (a code violation) sets mis.
   Ops on the pin apply only to TX words; RX words release the pin.
   Constants (Tport.Code, the CFG writes: Code.regs t, a list of (x,
   value); Code.off): nrz, nrz_inv, manchester (a = b = T/2),
   manchester_rx = rx3 manchester (receive with both halves checked: a
   = T/4, b = T/2), rx3 (any 2-phase half-bit code's receive form), nrzi
   (usb / hdlc), nrzm, bmc (S/PDIF, USB-PD; receive: rx3 bmc), fm0,
   diff_manchester, miller (s = the last bit), pwm3 (ws2812: a = 0.4 us, b
   = 0.45 us; dshot: a = 3T/8, b = 2T/8), pwm2 (high a low b / high b low
   a), pwm2_low (N64 / GameCube joybus, open drain: a = 1 us, b = 3 us),
   dcc (a = 58 us, b = 100 us), arinc (pin pair: pin = A, aux = B, RZ),
   spacewire (pin = D, aux = S = D ^ s), ami (pin pair, s alternates).
   Pin pairs need the aux routed (bchip clock nets). Not covered: codes
   needing more than 3 phases a bit or a lookahead; MLT-3 (3 levels);
   Manchester receive that tracks drift per edge (eth10: the fixed manch
   mode, kept).

   ==== 8. A/B features, not built (generator flags; .hub/tmp/T_report.md) ====

   - stuff: built behind its flag, section 9.
   - psel (x7: bit 0 on, 1 src net, 3:2 the net): two pending items; at the
     current word's last read the port takes the second if the select bit
     (that read's bit, or net[x7.3:2] in that cycle) is 1, else the first;
     the other is dropped.

   Area (yosys + abc, CMOS5L typ; OpenSTA longest path, no wires; um2;
   silicon build as hw/bin/barrel_blocks.exe writes it, TPORT_VARIANTS=1
   for the variants). min = each class without co, rnet, code, stuff,
   psel, hs; then each feature alone on min:
             min     +co   +rnet  +code +codetx  +hs   +hs1 +stuff  +psel  -manch
     ui     8226      -    +241  +2428   +726  +1796  +259  +1261     -     -44
     uo     8872    +303   +265  +3583  +2821  +1751  +227  +1203  +2121  -203
     uio    9212    +377   +217  +3574  +2926  +1799  +210  +1128  +2121  -211
     lead   9881    +370   +225  +3703  +2979  +1830  +203  +1188  +2201   -89
     paths (uio): min 3.21 ns, co 3.58, rnet 3.14, code 4.53, codetx 3.46,
     hs 4.41, hs1 3.70, stuff 6.02, psel 4.37 (60 MHz: 16.7).
     As built: ui 10244 (2.60 ns, with hs), uo 9460 (4.43), uio 14986
     (4.58), lead 15648 (4.64). bchip 500.6k (was 424.7k), 7.35 ns, with
     the rev-2 barrel; the clock nets and pin drivers +10.3k of it.
     Version 2 (late, tick 8, raw segments; the table above is version 1):
     ui 11452 (3.05 ns), uo 10603 (3.81), uio 15986 (4.79); about +1.0k
     to +1.2k per port, almost all the tick select. bchip 522.7k, 6.86 ns.

   ==== 9. Line features (features stuff, nrzi, lend, pair) ====

   Package tokens (hw/pkg/pkg.ml's feat: +stuff +nrzi +lend +pair, each
   apart; the mux packages put them on port 1, the uio class); the
   compiler uses one where Bchip.pin_feat has it, and the image builder
   gives that pin a port with it (port 1) or refuses.

   For USB full speed (12 Mbit/s, P = 5) and the other stuffed / NRZI
   lines (HDLC, CAN, USB low speed); areas in docs/studies/usb-fs.md.
   - stuff (x6: bit 0 on, 1 eq, 4:2 k): after k equal bits (eq: CAN, the
     complement) or k ones (usb k = 6, hdlc k = 5: a 0), the next bit is a
     stuff bit: sent / checked (mis on a mismatch) and not counted in n; a
     word whose last data bit completes a run gets its stuff bit before it
     ends. The run spans the frame's words; it restarts from idle and at
     segments; a hunt's matching read counts in it (USB: SYNC's last 1 is
     the first of a run, 7.1.9), its other reads do not. The stuff bit is
     coded like any bit (NRZI after stuffing; the run is over the bits as
     sent / decoded).
   - nrzi (x9 rel, inv): the cell of a bit is bit ^ inv; TX: a word's bit
     drives level = cell, or with rel the level before it ^ cell (the
     level before a frame: idle_lvl, a segment's); RX: cell = the read,
     or with rel the read ^ the line's level before it (the last read;
     idle_lvl while the port is off, a segment's level after it), bit =
     cell ^ inv. rel inv: NRZI (USB, HDLC: a 0 is a change), rel: NRZ-M,
     inv: inverted NRZ. Segments set absolute levels. Before a hunt the
     line's bits are the idle line decoded (inv with rel, else idle_lvl ^
     inv).
   - lend (x9 end, esel): at a read of an RX word (keep, not tx; also
     while it hunts) that sees net[esel] high, the word ends there; that
     read is no bit of it. Its bits so far are deposited (as a word's,
     newest at q[d-1]; the bits below them are what the shift register
     held), flag lost is set, the current item and the one pending are
     dropped (an item written in that cycle too) and the port is
     idle as after STOP. USB: net = cond entry SE0 = ~D+ & ~D- (bchip's
     nets are the cond LUTs), the stream's bytes then a last partial word
     with P set (IN's P: a port flag): the end of a packet of any length
     in the cycle of its first SE0 read. Also an SPI target's frame end
     on CS, any receive that a condition ends.
   - pair (x9 pair; needs the aux route, bchip's clock nets): aux (ck_o,
     ck_oe) = ~level, driven with the pin; a segment with mon (f[9])
     drives aux = level (level 0: USB's SE0, the EOP). So D- is the
     complement of D+ in the same cycle. With rsy, edges re-time a bit
     only while the pin is released (its own edges would).
   Area (barrel_blocks TPORT_VARIANTS=1, the mux packages' uio class,
   silicon): +2.0k (12,806 -> 14,802 um2; 8 flops, 13 latches), pair
   +0.22k of it; the block's path 4.40 -> 5.23 ns. Whole chip
   (hw/pkg_area.sh, the four tokens dropped against all on; abc's
   run-to-run spread is 1-2k): B +3.1k, C +3.0k; longest path B 8.44,
   C 8.50 ns (60 MHz: 16.7). odr (section 4): one flop a port, lead
   +138, uio +91, uo +36 um2: about +0.37k on B or C (1 lead, 1 uio,
   4 uo).

   ==== 10. Lookahead (feature ahead; package token +ahead, F8 + F9, F17) ====

   Package C's port 1 (hw/pkg/pkg.ml). One cause behind several asks
   (docs/studies/freeze.md, F8 + F9): the port's one item buffer also held
   the result, so nothing could be queued behind a keep word in its last
   bit or while a result was unread (a repeating 1-bit RX word blocked the
   port for good), and lend had to drop the queue.
   - Result register (F8): a result (a word's deposit, a stamp, a lend
     end) goes to a d-bit register of its own; q shows it while rxv. txr
     is then 1 whenever the buffer is free: neither a keep word's last
     bit nor a held result makes it 0. The result rules are as in section
     3 (valid from the cycle after the last read, taken by the next
     deposit, else over and the new word dropped).
   - x9 keep (bit 6, with lend; F9), two rules:
     - lend keeps the queue: an RX word that a read seeing net[esel]
       ends deposits its bits so far and sets lost as in section 9, and
       the port goes idle as after STOP (the pin to its idle level and
       drive), but the pending item stays, and an item written in that
       cycle is accepted. The pending item (or the one accepted) then
       starts as an item written to the idle port in the cycle of that
       read: its E_change 2 cycles later, as from idle (a hunt hunts, es
       / rsy wait for their edge, the stuff run and the NRZI line start
       from idle). So a reply queued behind a receive starts as the
       receive ends: USB's turnaround segment and then the answer, after
       the EOP's first SE0 read; a receive queued behind it hunts the
       next packet.
     - the hunt restarts at the net: a read of a hunting RX word that
       sees net[esel] does not end it; it is dropped, and the hunt starts
       again as from idle (its history the idle line's bits, NRZI's line
       before the next read idle_lvl). USB: a hunt that starts in the
       EOP's SE0 finds no SYNC in it nor in its SE0-to-J change.
     Without keep, lend is as in section 9 (with ahead the result still
     goes to the register).
   - Gated segment (F17, version 6; docs/studies/usb-fs.md section 7): a
     segment with rep (no tx) pending behind a current repeating RX word
     with keep, under x9 keep, does not take the word's end at its last
     read: the RX word repeats instead, until the lend end, and the
     segment then starts as an item written to the idle port in the
     cycle of the lend read (above): its timer from the lend, its level
     the keep level. So a reply can be queued before the packet's last
     bits are read (a speculative reply: the thread decides while the
     segment runs, then queues the reply's words behind it, or aborts
     with STOP), and it starts a fixed time after the EOP, however late
     the thread is in deciding. A gated segment anywhere else is an
     ordinary segment (rep ignored).
   Not with psel. Area and path: docs/studies/freeze.md (F8 + F9). *)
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
  ; co : bool (* clock out *)
  ; rnet : bool (* reads from net[rsel] *)
  ; code : bool (* the line-code table *)
  ; stuff : bool (* bit stuffing (A/B, T3a) *)
  ; psel : bool (* port-side select of the next item (A/B, T3b) *)
  ; hs : bool (* hunt of an RX word's start pattern (A/B) *)
  ; code_rx : bool (* the table's receive decode (else reads are raw) *)
  ; hs1 : bool (* hs on the last bit only (a 1-bit pattern) *)
  (* ---- F2 line ---- *)
  ; nrzi : bool (* x9 rel / inv: NRZI, NRZ-M, inverted NRZ on plain-timer words *)
  ; lend : bool (* x9 end: an RX word ends at a read that sees net[esel] high *)
  ; pair : bool (* x9 pair: aux = the pin's complement, a segment with mon: the pin's level *)
  (* ---- end F2 ---- *)
  (* ---- F8 + F9 ahead ---- *)
  ; ahead : bool
    (* the result register apart from the item buffer (F8); with lend:
       the hunt restarts at a read that sees the net, and a lend end keeps
       the queued item (F9); section 10 *)
  (* ---- end F8 + F9 ---- *)
  (* ---- R6' odr ---- *)
  ; odr : bool
    (* with od: pin_oe is a flop, loaded with drv & ~(od & lvl) of the next
       state (no static hazard when drv and lvl change together; the pin
       still changes in the cycle they do) *)
  (* ---- end R6' ---- *)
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
  }

let version = 6
(* 2: late (f_late), the tick select, raw segments. 3 (rev-tport): a
   repeating TX word legal with n = d only, no keep, no arb; lanes
   released under od (lanes with od not legal); an es RX word after
   another item waits for its own edge; a mode write seeds the edge
   history from the new source (no phantom edge); the AT window starts at
   T - w = 5 (barrel.ml). 4: the line features (section 9: x6 stuff,
   x9 line) and odr (a registered open-drain oe) as package tokens. 5: feature ahead (section 10:
   the result register, x9 keep) as package token +ahead. 6: the gated
   segment (F17, section 10: seg + rep behind a repeating RX word with
   keep waits for the lend end; feature ahead only). *)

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
  ; co = true
  ; rnet = true
  ; code = false
  ; stuff = false
  ; psel = false
  ; hs = false
  ; code_rx = true
  ; hs1 = false
  ; nrzi = false
  ; lend = false
  ; pair = false
  ; ahead = false
  ; odr = false
  ; tick = 8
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
let f_mon = 9
let f_arb = 10
let f_late = 11 (* the barrel's @T guard: set flag late when the item is accepted *)
let f_raw = 12 (* a segment that counts cycles, not ticks (the barrel's AT and DRV) *)
let f_width = 13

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

(* the line-code table (feature code): phase k's entries in register
   x_tab + k (k = 0..2), d = 0 in bits 6:0, d = 1 in bits 13:7; control in
   x_code *)
let x_tab = 2
let x_code = 5 (* bit 0 on, 1 k3 (3 phases a bit, else 2), 5:2 next-state LUT *)

let xt_on = 0
let xt_k3 = 1
let xt_lut = 2 (* 4 bits: s' = lut[2 d + s] *)

(* bit stuffing (feature stuff): bit 0 on, 1 eq (after k equal bits the
   complement: CAN; else after k ones a 0: usb k = 6, hdlc k = 5), 4:2 k *)
let x_stuff = 6

let xs_on = 0
let xs_eq = 1
let xs_k = 2 (* 3 bits *)

(* port-side select (feature psel): bit 0 on, 1 src (0: the word's own
   read bit, 1: net[nsel2]), 3:2 nsel2 *)
let x_psel = 7

let xp_on = 0
let xp_net = 1
let xp_sel = 2 (* 2 bits *)

(* the tick select (feature tick): bits 1:0: 0 the timer counts every
   cycle, 1 every 2^(tick/2)-th, 2 (and 3) every 2^tick-th *)
let x_tick = 8

let xk_sel = 0 (* 2 bits *)

(* the line register (features nrzi, lend, pair; section 9): bit 0 rel, 1
   inv, 2 end, 4:3 esel, 5 pair *)
let x_line = 9

let xl_rel = 0
let xl_inv = 1
let xl_end = 2
let xl_esel = 3 (* 2 bits *)
let xl_pair = 5
let xl_keep = 6 (* feature ahead (F9): a lend end keeps the queue; the hunt restarts at the net *)

(* an entry's fields *)
let e_pin = 0 (* 3 bits: v, rel, xs *)
let e_aux = 3 (* 3 bits *)
let e_len = 6 (* 0: a, 1: b *)
let e_width = 7

(* the f of a CFG write of extended register x *)
let f_ext x = r_ext lor (x lsl 2)

(* Line codes as table constants (section 7). An op gives a level from the
   one before (cur) and the state s: (rel & cur) ^ v ^ (xs & s). *)
module Code = struct
  type op =
    { v : bool
    ; rel : bool
    ; xs : bool
    }

  type entry =
    { pin : op
    ; aux : op
    ; len_b : bool
    }

  type t =
    { k3 : bool
    ; ph : (entry * entry) list (* per phase: d = 0, d = 1 *)
    ; lut : int (* s' = bit (2 d + s) *)
    }

  let set v = { v; rel = false; xs = false }
  let hold = { v = false; rel = true; xs = false }
  let toggle = { v = true; rel = true; xs = false }
  let lvl0 = set false
  let lvl1 = set true
  let e ?(aux = hold) ?(b = false) pin = { pin; aux; len_b = b }

  (* the same entry for both data values *)
  let both x = x, x

  (* entry for d = 0 and d = 1 from a function of d *)
  let by f = f false, f true

  let op_bits o = Bool.to_int o.v lor (Bool.to_int o.rel lsl 1) lor (Bool.to_int o.xs lsl 2)
  let entry_bits e = op_bits e.pin lor (op_bits e.aux lsl e_aux) lor (Bool.to_int e.len_b lsl e_len)

  (* the CFG writes: (extended register, value) *)
  let regs t =
    let nph = if t.k3 then 3 else 2 in
    if List.length t.ph <> nph then invalid_arg "Tport.Code.regs: phases";
    List.mapi t.ph ~f:(fun k (e0, e1) -> x_tab + k, entry_bits e0 lor (entry_bits e1 lsl e_width))
    @ [ x_code, 1 lor (Bool.to_int t.k3 lsl xt_k3) lor ((t.lut land 0xf) lsl xt_lut) ]
  ;;

  let off = [ x_code, 0 ]

  (* 2-phase codes: phase 0 from E_change (a), phase 1 from E_read (b) *)
  let two p0 p1 = { k3 = false; ph = [ p0; p1 ]; lut = 0 }
  let nrz = two (by (fun d -> e (set d))) (both (e ~b:true hold))
  let nrz_inv = two (by (fun d -> e (set (not d)))) (both (e ~b:true hold))

  (* IEEE 802.3: 1 = low then high; a = b = half a bit *)
  let manchester = two (by (fun d -> e (set (not d)))) (by (fun d -> e ~b:true (set d)))

  (* The receive form of a 2-phase half-bit code (a = T/4, b = T/2): a
     sample at T/4 (in the first half) and the read at 3T/4 (in the
     second), so both halves are checked (no d fits both: a violation, mis).
     For receive only: as a send its transitions would be at T/4, 3T/4. *)
  let rx3 t =
    match t.ph with
    | [ (p00, p01); (p10, p11) ] ->
      let a x = { x with len_b = false }
      and b x = { x with len_b = true } in
      { t with
        k3 = true
      ; ph = [ a p00, a p01; b p10, b p11; both (e hold) ]
      }
    | _ -> invalid_arg "Tport.Code.rx3: a 2-phase code"
  ;;

  let manchester_rx = rx3 manchester

  (* NRZI: usb / hdlc (0 = a transition), nrzm (1 = a transition) *)
  let nrzi = two (by (fun d -> e (if d then hold else toggle))) (both (e ~b:true hold))
  let nrzm = two (by (fun d -> e (if d then toggle else hold))) (both (e ~b:true hold))

  (* biphase mark (S/PDIF, USB-PD BMC): a transition at each bit start, and
     one mid-bit for a 1; a = b = half a bit *)
  let bmc = two (both (e toggle)) (by (fun d -> e ~b:true (if d then toggle else hold)))

  (* biphase space (FM0): mid-bit transition for a 0 *)
  let fm0 = two (both (e toggle)) (by (fun d -> e ~b:true (if d then hold else toggle)))

  (* differential Manchester: always mid-bit, at the start for a 0 *)
  let diff_manchester =
    two (by (fun d -> e (if d then hold else toggle))) (both (e ~b:true toggle))
  ;;

  (* pulse width, constant period, 3 phases: high a, then high (1) or low
     (0) for a, then low b. ws2812 (a = 0.4 us, b = 0.45 us), dshot (a =
     3T/8, b = 2T/8) *)
  let pwm3 =
    { k3 = true; ph = [ both (e lvl1); by (fun d -> e (set d)); both (e ~b:true lvl0) ]; lut = 0 }
  ;;

  (* pulse width, 2 phases, d picks the lengths: 0 = high a, low b; 1 =
     high b, low a (N64 joybus inverted: use nrz_inv's levels, see
     [pwm2_low]; ws2812 with a = 0.4, b = 0.85 us) *)
  let pwm2 = two (by (fun d -> e ~b:d lvl1)) (by (fun d -> e ~b:(not d) lvl0))

  (* low first (N64 / GameCube joybus, open drain: 0 = low 3 us high 1, 1 =
     low 1 high 3: a = 1 us, b = 3 us) *)
  let pwm2_low = two (by (fun d -> e ~b:(not d) lvl0)) (by (fun d -> e ~b:d lvl1))

  (* DCC: 1 = high a low a (58 us), 0 = high b low b (100 us) *)
  let dcc = two (by (fun d -> e ~b:(not d) lvl1)) (by (fun d -> e ~b:(not d) lvl0))

  (* ARINC 429 on a pin pair (pin = A, aux = B): bipolar return to zero; a
     = b = half a bit; aux idle level cpol = 0 *)
  let arinc =
    two (by (fun d -> e ~aux:(set (not d)) (set d))) (both (e ~aux:lvl0 ~b:true lvl0))
  ;;

  (* SpaceWire data-strobe (pin = D, aux = S): S = D ^ s, s toggles every
     bit; one phase pair per bit *)
  let spacewire =
    { k3 = false
    ; ph = [ by (fun d -> e ~aux:{ v = d; rel = false; xs = true } (set d)); both (e ~b:true hold) ]
    ; lut = 0b0101 (* s' = ~s *)
    }
  ;;

  (* AMI on a pin pair (pin = +, aux = -): a 1 is a half-bit pulse on +
     or - in turn; s' = s ^ d *)
  let ami =
    { k3 = false
    ; ph =
        [ ( e ~aux:lvl0 lvl0
          , e ~aux:{ v = false; rel = false; xs = true } { v = true; rel = false; xs = true } )
        ; both (e ~aux:lvl0 ~b:true lvl0)
        ]
    ; lut = 0b0110 (* s' = s ^ d: index 2d+s: 1 -> 1, 2 -> 1 *)
    }
  ;;

  (* Miller (delay modulation): a 1 has a mid-bit transition; a 0 after a 0
     has one at its start; s = the previous bit *)
  let miller =
    { k3 = false
    ; ph =
        [ ( e { v = false; rel = true; xs = true } (* 0: toggle if the last was 0 (s = 1) *)
          , e hold )
        ; by (fun d -> e ~b:true (if d then toggle else hold))
        ]
    ; lut = 0b0011 (* s' = ~d: s = 1 after a 0 *)
    }
  ;;
end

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
let m_hs = 12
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
  if p.feat.psel && not p.feat.drive then raise_s [%message "Tport: psel needs drive"];
  if p.feat.pair && not (p.feat.drive && p.feat.mon) then raise_s [%message "Tport: pair needs drive and mon"];
  if p.feat.lend && p.nets = 0 then raise_s [%message "Tport: lend needs nets"];
  if p.feat.odr && not p.feat.od then raise_s [%message "Tport: odr needs od"];
  if p.feat.ahead && p.feat.psel then raise_s [%message "Tport: ahead not with psel"]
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
  ; k_mon : Signal.t
  ; k_arb : Signal.t
  ; b_mon : Signal.t
  ; b_arb : Signal.t
  ; cph : Signal.t (* the clock's phase: ck = cpol ^ cph *)
  ; xrnet : Signal.t (* extended register 0, 3 bits, absent bits 0 *)
  ; xck : Signal.t (* extended register 1, 4 bits *)
  ; xtab : Signal.t list (* extended registers 2..4 *)
  ; xcode : Signal.t (* extended register 5 *)
  ; esub : Signal.t
  ; sp : Signal.t
  ; cst : Signal.t
  ; rl : Signal.t
  ; m0 : Signal.t
  ; m1 : Signal.t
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
  ; xline : Signal.t (* extended register 9, 7 bits, absent bits 0 *)
  ; rprev : Signal.t (* nrzi: the line's level before the read *)
  ; lend_now : Signal.t (* lend: the RX word ends at this read *)
  ; run : Signal.t (* stuff: the run of equal bits / ones *)
  ; stf : Signal.t (* stuff: the current bit is a stuff bit *)
  ; same : Signal.t (* pair: the current segment drives aux = level *)
  ; trl : Signal.t (* stuff: the current stuff bit follows the word's last data bit *)
  ; prv : Signal.t (* stuff: the last bit *)
  ; xstuff : Signal.t (* extended register 6, 5 bits, absent bits 0 *)
  ; qr : Signal.t (* ahead: the result register (else the buffer holds the result) *)
  ; hrst : Signal.t (* ahead: a hunting read sees the lend net: the hunt restarts *)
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
    | 3 -> ft.manch
    | 4 -> ft.ck
    | 5 -> p.nets > 0
    | 6 -> p.nets > 0
    | 7 -> p.nets > 2
    | 8 | 9 -> edges
    | 10 -> ft.es
    | 11 -> ft.rsy
    | 12 -> ft.hs
    | 14 -> ft.stamp
    | 15 -> ft.lanes
    | _ -> false
  ;;

  (* which bits of extended registers 0 (rnet) and 1 (ck) exist *)
  let xrnet_present k =
    match k with
    | 0 | 1 -> ft.rnet
    | 2 -> ft.rnet && p.nets > 2
    | _ -> false
  ;;

  (* the clock / aux output exists *)
  let aux_out = ft.co || (ft.code && ft.drive) || ft.pair
  let xck_present k = if k = 0 then ft.co else k < 4 && aux_out
  let xcode_present k = ft.code && k < 6
  let xtab_present k = ft.code && k < 2 * e_width
  let xstuff_present k = ft.stuff && k < 5
  let xtick_present k = ft.tick > 0 && k < 2

  let xline_present k =
    match k with
    | 0 | 1 -> ft.nrzi
    | 2 | 3 -> ft.lend
    | 4 -> ft.lend && p.nets > 2
    | 5 -> ft.pair
    | 6 -> ft.lend && ft.ahead
    | _ -> false
  ;;

  let xpsel_present k =
    ft.psel && (k = 0 || (p.nets > 0 && (k = 1 || k = 2 || (k = 3 && p.nets > 2))))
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
    let xtab = List.init 3 ~f:(fun k -> creg ~en:(cfgx (x_tab + k)) ~width:(2 * e_width) xtab_present) in
    let xcode = creg ~en:(cfgx x_code) ~width:6 xcode_present in
    let code_m = bit xcode xt_on
    and k3 = bit xcode xt_k3
    and lut = select xcode 5 2 in
    let xstuff = creg ~en:(cfgx x_stuff) ~width:5 xstuff_present in
    let xpsel = creg ~en:(cfgx x_psel) ~width:4 xpsel_present in
    let st_on = bit xstuff xs_on
    and st_eq = bit xstuff xs_eq
    and st_k = select xstuff 4 2 in
    let xtick = creg ~en:(cfgx x_tick) ~width:2 xtick_present in
    let xline = creg ~en:(cfgx x_line) ~width:7 xline_present in
    let rel_m = bit xline xl_rel
    and inv_m = bit xline xl_inv
    and end_m = bit xline xl_end
    and esel = select xline 4 3
    and pair_m = bit xline xl_pair
    and keep_m = bit xline xl_keep in
    let ps_on = bit xpsel xp_on
    and ps_net = bit xpsel xp_net
    and ps_sel = select xpsel 3 2 in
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
    and st_m = mb m_stamp
    and hs_m = mb m_hs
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
    and k_mon = wire 1
    and k_arb = wire 1
    and cph = wire 1
    and sp = wire 1
    and cst = wire 1
    and rl = wire 1
    and m0 = wire 1
    and m1 = wire 1
    and hunt = wire 1
    and run = wire 3
    and rprev = wire 1
    and same = wire 1
    and trl = wire 1
    and prv = wire 1
    and stf = wire 1
    and full2 = wire 1
    and left = wire lb
    and sr = wire d
    and buf = wire d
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
    (* rsy is off while the port drives a dominant 0, or, with pair, while
       it drives at all (its own edges) *)
    let dom = drv &: (~:lv0 |: (if ft.pair then pair_m else gnd)) in
    let rs_ok = rsy_m &: ~:ck_m &: ~:sg &: ed &: ~:dom &: (p_ch |: p_rd) in
    let start_wait = ~:k_seg &: ~:k_tx &: (es_m |: rsy_m) in
    let off_start = p_off &: cv &: ~:cs &: ~:st_m &: (~:start_wait |: ed) in
    let es_park = p_ch &: tick &: ~:ed &: cv &: ~:cs &: ~:k_seg &: ~:k_tx &: es_m in
    let ech = (p_ch &: (tick |: rs_ok) &: ~:es_park) |: off_start |: (p_cw &: ed_n &: a_zero) in
    (* the code table's sub-phase boundary: the end of phase 0 of 3 *)
    let esub = if ft.code then code_m &: k3 &: p_rd &: tick &: ~:sp else gnd in
    let erd = (p_rd &: tick &: ~:esub) |: (p_rw &: mux2 ck_m ed (rise |: fall)) in
    let c_start = ech &: cv &: ~:cs in
    let seg_start = c_start &: k_seg in
    let word_start = c_start &: ~:k_seg in
    let next_bit = ech &: cv &: cs in
    let wbit = word_start |: next_bit in
    let idle_end = ech &: ~:cv in
    let mrx = manch_m &: ~:k_tx in
    let last = left ==:. 0 in
    (* bit stuffing: the bit after k equal bits (eq) or k ones is a stuff
       bit, the complement of the last (eq) or 0 *)
    let stc = if ft.stuff then st_on else gnd in
    let stf_now = stc &: (run ==: st_k) in
    let stf_cur = if ft.stuff then mux2 wbit stf_now stf else gnd in
    let sval = st_eq &: ~:prv in
    let bcur = mux2 stf_cur sval (lsb sr) in
    let hunt_v = if ft.hs then hunt else gnd in
    (* a bit read that is not data: a stuff bit, or a hunted idle bit *)
    let skip = stf_cur |: hunt_v in
    (* the code table (section 7): the entry of the phase that begins (TX),
       the levels expected in the phase that ends (RX) *)
    let cm = if ft.code then code_m else gnd in
    let tab k = List.nth_exn xtab k in
    let half x dd = mux2 dd (select x ((2 * e_width) - 1) e_width) (sel_bottom x e_width) in
    let op_of e k = select e (k + 2) k in
    let cst_v = if ft.code then cst else gnd in
    let apply op cur = (bit op 1 &: cur) ^: bit op 0 ^: (bit op 2 &: cst_v) in
    let d_tx = k_tx &: bcur in
    let ph_next = mux2 esub (tab 1) (mux2 erd (mux2 k3 (tab 2) (tab 1)) (tab 0)) in
    let e_tx = half ph_next d_tx in
    let lvl_code = apply (op_of e_tx e_pin) (lsb lvl) in
    let ck_now = cpol ^: cph in
    let aux_code = apply (op_of e_tx e_aux) ck_now ^: cpol in
    let len_b = bit e_tx e_len in
    let ph_cur = mux2 (esub |: ~:k3) (tab 0) (tab 1) in
    let expect dd = apply (op_of (half ph_cur dd) e_pin) rl in
    let m0n = m0 &: (rx ==: expect gnd)
    and m1n = m1 &: (rx ==: expect vdd) in
    let dec = if ft.code_rx then mux2 (m0n ^: m1n) m1n rx else rx in
    let viol = if ft.code_rx then cm &: ~:m0n &: ~:m1n else gnd in
    let rl_rd = apply (op_of (half ph_next dec) e_pin) rx in
    let s_next = mux (mux2 k_tx bcur dec @: cst_v) (bits_lsb lut) in
    (* nrzi (x9 rel, inv): the cell is the read, or with rel the read XOR
       the line's level before it; the bit is the cell XOR inv *)
    let rxl = if ft.nrzi then mux2 rel_m (rx ^: rprev) rx ^: inv_m else rx in
    let rxd = mux2 cm dec rxl in
    (* the bit of this read (sent or read), the run after it *)
    let b_rd = mux2 k_tx bcur rxd in
    let run_inc = mux2 (run ==:. 7) run (run +:. 1) in
    let run_new = mux2 st_eq (mux2 (b_rd ==: prv) run_inc (of_int ~width:3 1)) (mux2 b_rd run_inc (zero 3)) in
    let pend_stuff = stc &: ~:skip &: (run_new ==: st_k) in
    (* lend (x9 end): a read of an RX word that sees net[esel] high ends
       the word there (that read is not a bit of it): its bits so far are
       deposited, the items queued are dropped, flag lost is set *)
    let lend_now = if ft.lend then end_m &: erd &: ~:k_tx &: k_keep &: net_at esel else gnd in
    (* ahead (F9): a hunting read that sees the net does not end the word;
       the hunt restarts there, as from idle *)
    let hrst = if ft.lend && ft.ahead && ft.hs then keep_m &: lend_now &: hunt_v else gnd in
    let lend_now = if ft.ahead then lend_now &: ~:hrst else lend_now in
    (* the word ends at its last data bit's read, unless a stuff bit follows
       (it ends at that one's read) *)
    (* trl: the stuff bit after the word's last data bit is current (a
       stuff bit before the last data bit is not the end) *)
    let trl_v = if ft.stuff then trl else gnd in
    let lastrd = erd &: last &: ~:hunt_v &: ~:pend_stuff &: ~:(stf_cur &: ~:trl_v) &: ~:lend_now in
    let erd_data = erd &: ~:skip &: ~:lend_now in
    let stuff_err = stc &: erd &: stf_cur &: ~:k_tx &: (rxd ^: sval) &: ~:lend_now in
    (* hunt: the last n bits read (newest at bit 0; before the hunt, idle
       levels) against the item's data, n = left + 1 while hunting *)
    let hw = if ft.hs1 then 1 else d in
    let hh = wire hw in
    let hh_new = if hw = 1 then rxd else select hh (d - 2) 0 @: rxd in
    let hmask = concat_lsb (List.init hw ~f:(fun j -> of_int ~width:lb j <=: left)) in
    let hunt_found = hunt_v &: erd &: ((hh_new ^: sel_bottom sr hw) &: hmask ==:. 0) &: ~:lend_now &: ~:hrst in
    (* readback *)
    let lost_now = if ft.mon then k_arb &: erd &: k_tx &: drv &: lv0 &: ~:rx else gnd in
    let mis_now =
      if ft.mon
      then k_mon &: erd &: k_tx &: drv &: (rx ^: lv0) &: ~:(k_arb &: lv0 &: ~:rx)
      else gnd
    in
    let mis_now = mis_now |: (erd &: k_keep &: viol &: ~:lend_now) |: stuff_err in
    let tx' = k_tx &: ~:lost_now
    and keep' = k_keep |: lost_now
    and rep' = k_rep |: lost_now
    and last' = k_last &: ~:lost_now in
    let pend = full &: ~:lost_now in
    (* the bus: an item goes into buf; the pending item's command into bk *)
    let blk = cv &: cs &: k_keep &: last &: ~:hunt_v in
    (* psel: a second pending item (slot 2) *)
    let psc = if ft.psel then ps_on else gnd in
    let full2_v = if ft.psel then full2 else gnd in
    let take_pre = full &: ~:lost_now &: (lastrd |: (c_start &: k_seg) |: ~:cv) &: ~:w_stop in
    (* ahead (F8): the result has its own register; neither a held result
       nor a keep word's last bit holds the buffer *)
    let res_blk = if ft.ahead then gnd else res |: blk in
    let txr = (~:full |: (psc &: ~:full2_v &: cv &: ~:take_pre)) &: ~:res_blk in
    (* lend drops the queue, an item written in the same cycle too (ahead:
       the queue stays) *)
    let lend_drop = if ft.ahead then lend_now &: ~:keep_m else lend_now in
    let item_ok = w_item &: txr &: ~:lost_now &: ~:lend_drop in
    let item_ok2 = item_ok &: full in
    let item_ok = item_ok &: ~:full in
    let f_idx = List.init lb ~f:Fn.id @ [ f_tx; f_keep; f_last; f_rep; f_seg ] in
    let f_idx = if ft.drive then f_idx else List.filter f_idx ~f:(fun k -> k <> f_tx) in
    let f_idx = if ft.mon then f_idx @ [ f_mon; f_arb ] else f_idx in
    let f_idx = if ft.tick > 0 then f_idx @ [ f_raw ] else f_idx in
    let bk =
      let tbl = List.zip_exn f_idx (store ~en:item_ok ~src:i.f ~src_q:i.f_q f_idx) in
      fun k -> Option.value (List.Assoc.find tbl k ~equal:Int.equal) ~default:gnd
    in
    let bk1 = bk in
    (* psel: slot 2, and the choice at the current word's last read: slot 2
       if both are full and the select bit is 1 *)
    let sel2 =
      if ft.psel
      then (
        let sbit = mux2 ps_net (net_at ps_sel) rxd in
        full2 &: sbit)
      else gnd
    in
    let bk =
      if ft.psel
      then (
        let tbl2 = List.zip_exn f_idx (store ~en:item_ok2 ~src:i.f ~src_q:i.f_q f_idx) in
        let bk2 k = Option.value (List.Assoc.find tbl2 k ~equal:Int.equal) ~default:gnd in
        fun k -> mux2 sel2 (bk2 k) (bk1 k))
      else bk1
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
    let frees = lastrd |: seg_start in
    (* ahead (F17, section 10): a gated segment (seg with rep) pending
       behind a repeating RX word, with x9 keep, waits for the lend end:
       the word repeats at its last read instead *)
    let gated =
      if ft.ahead && ft.lend then keep_m &: b_seg &: b_rep &: k_rep &: k_keep &: ~:k_tx &: ~:k_seg else gnd
    in
    let take_buf = pend &: ((frees &: ~:gated) |: ~:cv) &: ~:w_stop in
    let buf2 = if ft.psel then gr ~en:item_ok2 (sel_bottom i.wd d) else zero d in
    let buf_t = if ft.psel then mux2 sel2 buf2 buf else buf in
    let rpt = lastrd &: ~:take_buf &: rep' in
    (* es: an RX word starts at a selected edge after it is current. After
       an RX word's last read, when an RX word follows (its repeat, or the
       pending one taken), the port re-arms at once (the next start edge
       may come before b ends); after a TX word or a segment, at that
       item's end (es_park: the pin takes the RX word's release, then the
       word waits for its edge) *)
    let rearm = lastrd &: es_m &: ~:tx' &: mux2 take_buf (~:b_tx &: ~:b_seg) rep' in
    let tail = lastrd &: ~:take_buf &: ~:rep' in
    (* receive deposit, stamps *)
    let stamp_ev = st_m &: ed in
    let deposit = (lastrd &: keep') |: stamp_ev |: lend_now in
    let over_now = deposit &: res &: ~:(i.rd) in
    let dep_ok = deposit &: ~:over_now in
    (* the shift; a repeating TX word rotates the whole register (legal
       for n = d only, section 2) *)
    let rot = k_rep &: k_tx in
    let sr_sh1 = mux2 rot (lsb sr) rxd @: select sr (d - 1) 1 in
    let sr_sh =
      if ft.lanes
      then
        mux2
          ln_m
          (select sr (d - 5) 0 @: mux2 rot (select sr (d - 1) (d - 4)) (i.lane_s @: i.pin_s))
          sr_sh1
      else sr_sh1
    in
    sr <== gr ~en:(take_buf |: erd_data) (mux2 take_buf buf_t sr_sh);
    let kk =
      gr
        ~en:(take_buf |: erd)
        (concat_lsb
           [ mux2 take_buf b_tx tx'
           ; mux2 take_buf b_keep keep'
           ; mux2 take_buf b_last last'
           ; mux2 take_buf b_rep rep'
           ; mux2 take_buf b_seg k_seg
           ; mux2 (take_buf |: rpt) b_n (mux2 (skip |: (pend_stuff &: last)) left (left -:. 1))
           ; (if ft.mon then mux2 take_buf b_mon k_mon else gnd)
           ; (if ft.mon then mux2 take_buf b_arb k_arb else gnd)
           ; (if ft.tick > 0 then mux2 take_buf b_raw k_raw else gnd)
           ])
    in
    k_tx <== bit kk 0;
    k_keep <== bit kk 1;
    k_last <== bit kk 2;
    k_rep <== bit kk 3;
    k_seg <== bit kk 4;
    left <== select kk (4 + lb) 5;
    k_mon <== (if ft.mon then bit kk (5 + lb) else gnd);
    k_arb <== (if ft.mon then bit kk (6 + lb) else gnd);
    k_raw <== (if ft.tick > 0 then bit kk (7 + lb) else gnd);
    cv <== r (mux2 (w_stop |: lend_now) gnd (mux2 take_buf vdd (mux2 (tail |: seg_start) gnd cv)));
    cs <== r (mux2 take_buf gnd (mux2 rearm gnd (mux2 wbit vdd cs)));
    sg <== r (mux2 w_stop gnd (mux2 (ech |: es_park) seg_start sg));
    sraw <== (if ft.tick > 0 then r (mux2 ech (seg_start &: k_raw) sraw) else gnd);
    (* pair: the current segment drives aux = level (it had mon; the item
       flags are the next item's once a segment starts) *)
    same <== (if ft.pair then r (mux2 (w_stop |: lend_now) gnd (mux2 ech (seg_start &: k_mon) same)) else gnd);
    full <== r (mux2 w_stop gnd (mux2 item_ok vdd (mux2 (take_buf |: lost_now |: lend_drop) gnd full)));
    (if ft.psel
     then full2 <== r (mux2 (w_stop |: take_buf |: lost_now) gnd (mux2 item_ok2 vdd full2))
     else full2 <== gnd);
    let wdd = sel_bottom i.wd d in
    (* a word that ends at a trailing stuff bit has its last data bit in sr *)
    let sr_dep = if ft.stuff || ft.lend then mux2 (skip |: lend_now) sr sr_sh else sr_sh in
    let dep_val = if ft.stamp then mux2 stamp_ev (sel_bottom i.tbase d) sr_dep else sr_dep in
    let qr =
      if ft.ahead
      then (
        buf <== gr ~en:item_ok wdd;
        gr ~en:dep_ok dep_val)
      else (
        buf <== gr ~en:(item_ok |: dep_ok) (mux2 item_ok wdd dep_val);
        buf)
    in
    res <== r (mux2 w_stop gnd (mux2 dep_ok vdd (mux2 i.rd gnd res)));
    (* the timer *)
    let load_a =
      (wbit &: ~:ck_m &: ~:mrx)
      |: (p_cw &: ed_n &: ~:a_zero)
      |: (p_rd &: rs_ok &: ~:tick)
      |: (erd &: mrx &: ~:ck_m &: ~:rearm)
    in
    let load_b = erd &: ~:ck_m &: ~:mrx &: ~:rearm in
    (* with the code table, each phase's length is its entry's (a or b) *)
    let cev = wbit |: esub |: (erd &: ~:rearm) in
    let load_a = mux2 cm (cev &: ~:len_b) load_a
    and load_b = mux2 cm (cev &: len_b) load_b in
    let load = seg_start |: load_a |: load_b in
    cnt
    <== gr
          ~en:(load |: ((p_ch |: p_rd) &: wrap))
          (mux2 seg_start (sel_bottom sr w) (mux2 load_a a (mux2 load_b b (cnt -:. 1))));
    (if ft.tick > 0
     then pre <== r (mux2 load (zero ft.tick) (mux2 (p_ch |: p_rd) (pre +:. 1) pre))
     else pre <== gnd);
    let phc k = of_int ~width:3 k in
    ph
    <== r
          (priority_select_with_default
             ~default:ph
             [ { With_valid.valid = w_stop |: lend_now |: es_park; value = phc ph_off }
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
    let bit_now = bcur in
    let cell = if ft.nrzi then (rel_m &: lv0) ^: bit_now ^: inv_m else bit_now in
    let lvl_word1 = mux2 k_tx (cell ^: manch_m) idle_lvl in
    let lvl_word =
      if ft.lanes
      then mux2 ln_m (mux2 k_tx (select sr (d - 1) (d - 4)) (rep4 idle_lvl)) (rep4 lvl_word1)
      else lvl_word1
    in
    let mid = erd &: manch_m &: k_tx in
    let idle_now = w_stop |: (idle_end &: ~:sg) |: lend_now in
    let lvl_d =
      priority_select_with_default
             ~default:lvl
             [ { With_valid.valid = idle_now |: es_park; value = rep4 idle_lvl }
             ; { valid = seg_start; value = rep4 k_keep }
             ; { valid = wbit; value = mux2 (cm &: k_tx) (rep4 lvl_code) lvl_word }
             ; { valid = mid; value = rep4 bit_now }
             ; { valid = cm &: k_tx &: (esub |: erd); value = rep4 lvl_code }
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
    (* ---- R6' odr ---- *)
    (* the open-drain enable as a flop: drv & ~(od & lvl) of the next
       state (mode's od as written this cycle) *)
    let pin_oe =
      if ft.od && ft.odr
      then (
        let od_d = mux2 (cfgw r_mode) (bit i.wd m_od) od_m in
        r (drv_d &: ~:(od_d &: lsb lvl_d)))
      else if ft.od
      then drv &: ~:(od_m &: lv0)
      else drv
    in
    (* ---- end R6' ---- *)
    (* the clock out: cpol while no word bit is current; in a bit, cpha for
       [E_change, E_read), ~cpha for [E_read, next E_change) *)
    (if aux_out
     then
       cph
       <== r
             (priority_select_with_default
                ~default:cph
                [ { With_valid.valid = idle_now |: seg_start |: rearm |: es_park; value = gnd }
                ; { valid = cm &: (wbit |: esub |: erd); value = aux_code }
                ; { valid = co_m &: wbit; value = cpha }
                ; { valid = co_m &: erd; value = ~:cpha }
                ])
     else cph <== gnd);
    (* the code table's registers: sub-phase, state, the receive's level
       before the phase and its matches so far *)
    (if ft.code
     then (
       sp <== r (mux2 (wbit |: erd |: w_stop) gnd (mux2 esub vdd sp));
       cst <== r (mux2 idle_now gnd (mux2 (cm &: erd) s_next cst))));
    (if ft.code && ft.code_rx
     then (
       rl
       <== r
             (priority_select_with_default
                ~default:rl
                [ { With_valid.valid = c_start &: ~:k_seg &: (p_off |: sg); value = rx }
                ; { valid = esub; value = rx }
                ; { valid = erd; value = rl_rd }
                ]);
       m0 <== r (mux2 wbit vdd (mux2 esub m0n m0));
       m1 <== r (mux2 wbit vdd (mux2 esub m1n m1)))
     else (
       rl <== gnd;
       m0 <== vdd;
       m1 <== vdd));
    if not ft.code
    then (
      sp <== gnd;
      cst <== gnd);
    (* stuffing: the run (from the frame's first word), the last bit, this
       bit a stuff bit *)
    (if ft.stuff
     then (
       trl <== r (mux2 idle_now gnd (mux2 erd (erd_data &: last &: pend_stuff) (mux2 take_buf gnd trl)));
       run
       <== r
             (mux2
                (idle_now |: seg_start)
                (zero 3)
                (mux2 (stc &: erd &: (~:hunt_v |: hunt_found)) run_new run));
       prv <== r (mux2 (erd &: (~:hunt_v |: hunt_found)) b_rd prv);
       stf <== r (mux2 (idle_now |: seg_start) gnd (mux2 wbit stf_now stf)))
     else (
       run <== zero 3;
       trl <== gnd;
       prv <== gnd;
       stf <== gnd));
    (* hunt: an RX word starting from idle (or after a segment) with hs
       drops its reads until the last n equal its data (the pattern) *)
    let hunt_start = word_start &: hs_m &: ~:k_tx &: k_keep &: (p_off |: sg) in
    (if ft.hs
     then (
       hunt <== r (mux2 (w_stop |: hunt_found |: lend_now) gnd (mux2 hunt_start vdd hunt));
       (* the line before the hunt: idle_lvl bits, as decoded (nrzi: no
          change, so inv with rel) *)
       let hidle = if ft.nrzi then mux2 rel_m inv_m (idle_lvl ^: inv_m) else idle_lvl in
       hh <== gr ~en:(hunt_start |: (hunt_v &: erd)) (mux2 (hunt_start |: hrst) (repeat hidle hw) hh_new))
     else (
       hunt <== gnd;
       hh <== zero hw));
    (* a mode write may switch the edge source: the cycle after it compares
       the new source with its own level, not the old source's *)
    let esrc_new =
      let wb k = if mode_present k then bit i.wd k else gnd in
      let wcsel = wb (m_csel + 1) @: wb m_csel in
      mux2 (wb m_nsel |: wb m_ck) (net_at wcsel) i.pin_s
    in
    eprev <== r (mux2 (cfgw r_mode) esrc_new esrc);
    (* late: an item marked f_late (the barrel's @T guard) is accepted *)
    let late_now = w_item &: txr &: ~:lost_now &: ~:lend_drop &: bit i.f f_late in
    (if ft.nrzi
     then rprev <== r (mux2 hrst idle_lvl (mux2 erd rx (mux2 p_off idle_lvl (mux2 seg_start k_keep rprev))))
     else rprev <== gnd);
    let set = concat_lsb [ idle_end &: ~:k_last &: ~:co_m; over_now; mis_now; lost_now |: lend_now; late_now ] in
    let clr = mux2 w_clr (sel_bottom i.f nflags) (zero nflags) in
    fl <== r (set |: (fl &: ~:clr));
    let o =
      { O.pin_o = (if ft.od then lv0 &: ~:od_m else lv0)
      ; pin_oe
      ; lane_o = (if ft.lanes then select lvl 3 1 else zero 3)
      ; lane_oe =
          (if ft.lanes then drv &: ln_m &: (if ft.od then ~:od_m else vdd) else gnd)
        (* lanes are push-pull: with od (not legal with lanes) they stay
           released, no lane drives a 1 against a peer *)
      ; ck_o =
          (if ft.pair
           then mux2 pair_m (lv0 ^: ~:(sg &: same)) (ck_now &: ~:cod)
           else if aux_out
           then ck_now &: ~:cod
           else gnd)
      ; ck_oe =
          (if ft.pair
           then mux2 pair_m drv ((co_m |: cm) &: ~:(cod &: ck_now))
           else if aux_out
           then (co_m |: cm) &: ~:(cod &: ck_now)
           else gnd)
      ; q = qr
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
      ; k_mon
      ; k_arb
      ; b_mon
      ; b_arb
      ; cph
      ; xrnet
      ; xck
      ; xtab
      ; xcode
      ; esub
      ; sp
      ; cst
      ; rl
      ; m0
      ; m1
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
      ; xline
      ; rprev
      ; lend_now
      ; run
      ; stf
      ; same
      ; trl
      ; prv
      ; xstuff
      ; qr
      ; hrst
      }
    in
    o, m
  ;;

  let create i = fst (build i)
end
