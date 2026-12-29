# What goes into the frozen hardware (study, 2026-12-29)

At tape-out the ISA, the ports (tport), the condition unit, the channels
(bchan), the 1P arbiter and the pads freeze. The RTL freezes around
2027-01-10 (docs/reviews/tapeout.md §2). The language, the compiler and the
host driver can still change after that. This note collects every
hardware ask that is still open, merges asks that overlap, ranks them by
value per µm², and recommends a set that fits the routing budget.

## Budget

| package | yosys (hw/pkg_area.sh) | LibreLane synth | routed (r4-gds gds.md) |
|---|---|---|---|
| B | 356.2k | 344.7k | DRT 0, GRT overflow 248 |
| C | 330.7k | 321.7k | DRT 0, GRT overflow 0 |

The routing limit is ~330-350k of LibreLane synth. LibreLane comes out
~3% below yosys (B 0.968, C 0.973). The ask areas below use yosys numbers
(the barrel_area.sh method), so the LibreLane cost of an ask is about 0.97
times its listed area.
- **B has ~5k of room**, and it already routes with GRT overflow.
- **C has ~28k of room**. The working target is ≤ 340k LibreLane, which
  leaves 10k of margin.

The area numbers come from three sources:
- **meas.**: real RTL, synthesized (usb-fs.md, packages.md,
  cond-unit.md, area-levers.md);
- **sketch**: a Verilog sketch of the added logic alone, synthesized by
  docs/studies/asks/area.sh. No wires, no integration, ±30%;
- **est.**: a flop and gate count. Not synthesized.

New sketches in this study: thresh.v, cascade.v, pstart.v, peek.v,
rdly.v, cohold.v, resbuf.v, hostq.v / hostq_base.v. `bash
docs/studies/asks/area.sh` prints all the areas.

## Merged mechanisms

Several asks are the same mechanism. Each group below is one item in the
table.

- **Line coding (F2).** stuff, nrzi (with rel and inv), lend and pair, as
  built and proven on r4-usbfs (tport.ml §9, TPORT_LINE, formal/tport_line.sby).
  - It covers stuffing for CAN, HDLC and USB, and NRZI for HDLC, USB and NRZ-M.
  - Its inv bit is lang-ext ask 9 (inverted lines), so ask 9 needs no
    separate invert bits on this port.
  - Its lend bit ends a receive on a condition, such as USB's SE0 or an
    SPI target's CS.
  - With the any-pin mux one port is enough: any single-protocol board
    can put its line on that port. Port 1 (uio, which has the hunt) is the
    one, because USB needs the SYNC hunt and HDLC needs the flag hunt.
- **Port lookahead (F8 + F9).** These asks share one cause: the port's
  only item buffer also holds the result.
  - Held-out set 3's "1-bit RX item blocking" (S.BUS2).
  - r4-e2e-slots' "> 8 alone": fb_rx, sd_host, encoder_master.
  - rev-arch freeze risk 2.
  - USB's receive-ahead and send-after-receive-end. lend dropping the
    queued item is part of the same problem.

  Fix: a result register of its own (F8), plus two USB rules (F9). The
  first rule gates the hunt with ~SE0. The second makes lend keep the
  queued item, which then starts at the end of the packet. That is the
  reply after the EOP. A second pending item (psel's storage, F16) is the
  bigger version and is deferred.

  Built (r4-tier2-ahead, 2026-12-29): feature ahead, token +ahead on
  package C's port 1, tport.ml section 10, Tport 5. The result register
  is always on with the token; the two USB rules are one config bit, x9
  keep, so code that does not set it sees section 9's lend. Proven:
  tport_props' ghost extended from section 10's text (instance Ahead,
  formal/tport_ahead.sby, k-induction PASS; three RTL mutations each
  caught in the base case). Area (barrel_blocks, C's uio class): 14,811
  -> 15,532 um2 (+721: 16 flops, 2 latches), block path 4.80 -> 4.85 ns;
  whole chip C (hw/pkg_area.sh, against the same tree without the
  token): 334.85k -> 335.36k (+0.5k, inside abc's 1-2k spread), longest
  path 8.50 -> 8.39 ns. Port tests (test_tport.ml "ahead: ..."): the
  reply queued behind a token's EOP starts 13 cycles (2.6 bits) after the
  host's SE0-to-J at host clock x1.0, x1.0025, x0.9975 (USB: 10..32);
  the next packet's hunt queued behind the EOP reads a DATA0 sent 2 bits
  after it.
- **Channel cursor (F6).** One mechanism covers four asks:
  - take / rewind (flow.md §4);
  - lang-ext ask 3 (`stream ~keep` / `commit`: commit is COMMIT, keep is
    REWIND at the frame's end);
  - lang-ext ask 2 (`peek`: MARK, then i + 1 take-mode POPs, then REWIND
    reads word i and removes nothing). peek.v (2.2k) is therefore not
    needed;
  - the CHK imm16 encoding (rev-arch freeze risk 4).

  Byte rings (F7) are the same bchan revision: one bchan_props update and
  one Bisa version (5).
- **Start events (F12).** Three asks would share one start stamp: the
  port "started" event (lang-ext ask 6, the `~at` anchors of the other
  side's start), the cond stamps (F13) and exact `~elapsed`. All of them
  have a workaround (a cond edge watch, or polling PSTAT 2), so the group
  is deferred.
- **Condition unit (F4, F10).**
  - The counter cascade uses the tick select's spare code (ts = 3 today
    means 256, the same as ts = 2), so it needs no new config bit.
  - The I2C spike filter is the package's own `cond_filters` parameter (0
    on B and C today; set it to 2), plus a select that puts the filtered f
    on the port nets instead of L. With that, a port that reads SDA or SCL
    through a net is filtered.
- **Built (r4-tier2-chan, package C tokens `cursor`, `bytes`, `thresh`;
  in the chip since r4-intC, owner decision 2026-12-29).** F5-F7 as one bchan revision, Bisa 6 (not 5:
  the encoding is CHK's imm sub-op), Bhost 11, Cond 5 (renumbered at r4-intC: Tier 1 took Bhost 10 and Cond 4); flow.md §4 has the
  details and limits. Package C area (hw/pkg_area.sh C): 332.8k -> 350.8k
  µm² (+18.0k, 5.4%; the sketches summed to 10.6k), longest path 8.64 ->
  8.88 ns. One token at a time: cursor +1.9k, bytes +6.5k, thresh +4.3k. The default
  package's logic is unchanged (583.4k -> 581.8k, synthesis noise).
- **FIFO threshold (F5).** It also gives heldout-3 gap 20, a watch on
  `has_room & stable`. The threshold flags go on the cond unit's free
  source codes 40-47.
- **1P host (F3).** The reserved slot entry exists for one reason: a
  thread's request holds the data port even while the thread is blocked
  (data1p.ml: "t_req is X holding one, blocked or not"). If a blocked
  POP, PUSH, INC or OUTC yields the port to a pending host write, the
  image builder can drop the reserved entry, provided it shows that every
  8-cycle window has a cycle with no memory op (it inserts a NOP if not).
  The deeper host write queue (hostq.v, F22) is then not needed.
  `host_gap` (16 -> 10) is a host-driver constant and does not freeze. It
  needs only data1p's proof of the bound.
- **Clock-out hold and stretch (F11).** PS/2's t_hold in co mode and I2C
  clock stretching both touch co's change and release timing. They are
  one sketch (cohold.v).
- **Pads (rev-chip, R-items).** #6's hazard can be fixed with no added
  latency: compute pin_oe from the next-state values and register it in
  the port. lvl and drv are already flops, so the pin still changes in the
  same cycle (R6'). The 24-flop pad register (+1 cycle on every pin, an
  ISA timing change) is not needed.

## The ranked table

**Value points** are counted as follows:
- 2 points for a protocol a judge will recognise (CAN, USB, Ethernet,
  HDLC);
- 1 point for any other named board, e2e test or held-out protocol that
  the ask makes runnable or exact;
- half the points where a compiler workaround exists;
- for a shared unlock, the points go to the cheaper ask.

Rows are sorted by value per k: the "must" fixes first, then the
highest ratio.

**Value per k** is the points divided by the area in k µm², with a floor
of 0.1k on the area. **Tier** is the recommendation: 1 is in for B or C, 2
is in for C, D is deferred, and "must" are fixes that are not ranked. The
"risk" column covers both the verification and the routing risk.

| # | ask (sources) | unlocks | area | value / per k | risk | compiler workaround | overlaps | tier |
|---|---|---|---|---|---|---|---|---|
| F1 | rev-tport bugs 1-6. RTL: 1 rep+keep rotation, 3 es re-arm on a queued word's promotion, 4 eprev seeded on mode CFG. Compiler / contract: 2 refuse lanes+od, 5 minimum AT delay 5, 6 hold < change-to-sample on clocked RX | correctness: uart/chars receivers with two es words queued, constant-1 rep words, stamp-mode switches | ~0.1k est. | must | low (tport_props: the ghost model copies bug 1 and is fixed with it) | 2, 5, 6 are compiler-only | F8 touches the same buffer | must |
| F3 | 1P: a blocked thread request yields the port. Drop the reserved slot entry (packages.md §5, rev-arch risk 3) | can, can_arbitration (4 e2e cases on B: SKIP → run), stuffing/stx (8 entries), any 8-slot single thread on B/C | ~0.1k est. | 3 / 30 | medium: data1p_props needs rev-tport 7's integration asserts (no overwrite, hit at SPI sample); the t_ok → SRAM address path must be timed | the image builder's memory-run bound is the compiler half | F2 (CAN) | 1 |
| F4 | cond counter cascade, ts = 3 (flow.md §4, rev-arch risk 7) | dali's ~on 0.5 s bus-down; dmx512's 1 s timeout; sdi12 recorder/sensor (set 2: chains of 6-7 held entries > 4 counters); fewer counters for lin's 4 s | 0.31k sketch | 3.5 / 11 | low (cond.sby; Cond v4) | software long stable exists, but not under an ~on | none | 1 |
| R6' | rev-chip #6: od pin_oe registered from next state (no latency) | no sub-ns low pulse on SDA / 1-Wire / CEC lines (a false START) | ~0.1k est. | 1 / 10 | low-medium (tport pins prop checks oe exactly) | none | none | 1 |
| R5 | rev-chip #5: 8-flop byte snapshot for host reads | untorn host reads of counters, levels, counts (every host poll) | 0.12k (review) | 1 / 8 | low (host_spi only) | host re-reads | none | 1 |
| F27 | biphase mark = rel on Manchester TX | USB PD BMC TX, S/PDIF TX (USB PD's RX and resync stay open) | ~0.2k est., not designed | 1.5 / 7.5 | unknown until designed | yes: software BMC (slow) | F2's rel bit | D (study it, and take it only with F14) |
| F14 | tport small modes: ck on both edges (ask 10), the ck preload bit Pm 13 (ask 12), the release-at-E_read item flag (ask 11) | QSPI DTR target; field-first preload; RFFE / cJTAG park on their clock, SMBus ACK release | ~0.6k est. | 2.5 / 4.2 | medium: three more tport_props cases | 11: none if a seg item can already wait on a ck edge (to check) | F2's Tport v3 bundle | D (take only if Tport v3 closes early) |
| F2 | line coding stuff / nrzi / lend / pair on port 1 (usb-fs.md option a; rev-arch risk 1) | CAN (1-3 slots of software stuffing freed), usb_ls (> 8 → 1 slot), HDLC (> 8 → 1-2 slots, fewer words), usb_fs's port side, inverted non-period lines (S.BUS2, SDI-12), SPI target frames on CS (lend) | 2.12k meas. (B uio +2,078) | 7.5 / 3.5 | low: built, tests and tport_line.sby PASS; merge with dsl-v4's tport changes | software stuffing / NRZI: > 8 slots | covers ask 9 (inv); F3 (CAN) | 1 |
| F8 + F9 | port 1: result register apart from the buffer (resbuf.v); hunt gated by ~SE0; lend keeps the queued item (send after receive end) | S.BUS2 (heldout-3 #10), fb_rx, sd_host block read, encoder_master (biss / ssi), usb_fs receive-ahead and reply at EOP | 1.32k sketch + ~0.2k est. | 5 / 3.3 | **high**: the core txr / result contract changes (tport §3, Barrel_model, tport_props ghost) | none for these lines | F16 deferred; F2 | 2 |
| F12 | port started bit only (ask 6 without the stamp), 6 ports | `~at` windows from the other side's start (1553 RT, UPDI, PS/2 host, LIN response, KNX, IEC) | ~0.6k est. (with stamp: 1.24k sketch a port) | 1 / 1.7 | medium | a cond edge watch / PSTAT poll | F13 | D |
| F10 | I2C spike filter: cond_filters = 2, nets from f (verification-oracles.md) | i2c Fast-mode t_SP (fails a 20 ns spike today); a glitch filter on any line read through a net | ~1.1k est. (cond-unit: +2.0k on 4 entries) | 1.5 / 1.4 | low (cond props already cover filters; the default package has them) | none at 50 ns | F4 (cond) | 1 |
| R4 | rev-chip #4: uo idle-level register (7 flops) | no break or false select on uo lines during the load | ~0.4k est. | 0.5 / 1.3 (workaround) | low | **yes**: the image builder puts idle-high outputs on uio pins (released) and the docs ask for a pull-up | none | D (take the pin rule) |
| F7 | byte rings, 8 channels (flow.md §4) | ethernet, ethernet_collision (data 1586 → 829 words), hdlc's and dmx512's data SRAM | 3.4k sketch | 3.5 / 1.0 | medium (bchan_props; byte lanes on both sides) | none (whole-word POPs cannot pack eth_tx) | F6: one bchan revision | 2 |
| F6 | channel take cursor on 2 channels: MARK / COMMIT / REWIND in CHK's imm16 (Bisa 5) | fb_tx, ethernet_collision, can_fd retransmit, MDB peripheral (`stream ~keep`), IO-Link COM3 (`peek`) | 5.06k sketch | 5 / 1.0 | medium-high: an ISA change (formal-isa new classes, bdecode, TV) | none | asks 2, 3; F7 | 2 |
| F11 | co t_hold + clock stretching (cohold.v), 1 port (r4-e2e-clk) | ps2 device reply, od_fall tx, I2C controller with stretching targets | 1.64k sketch | 1.5 / 0.9 | medium (co timing in tport_props) | yes: a segment clock port + a ck data port with a = t_hold (one more port); software stretching | none | D |
| F5 | FIFO-room threshold, 2 channels, flags as cond sources 40-47 (heldout-3 #15, gap 20) | uart_flow RTS hysteresis (`has_room ~words:4`), `has_room & stable` watches | 2.09k sketch (+0.1k est. sources) | 1.5 / 0.7 | low (bchan + cond source mux) | none: a thread cannot see host pops | none | 2 |
| F15 | copy path, 1 entry | uart_proxy, copies, PSI5's copy variant | 3.0k sketch | 1.5 / 0.5 | low | yes: a copy thread (WAIT edge, DRV), latency well under the comparator's bit/8 | none | D |
| F16 | a second pending item a port (psel storage) | the residue of "steps between transfers" (heldout-3 gap 1, mostly a compiler fix) | 2.12k / port meas. | 1 / 0.5 | high | compiler: queue the next item early | F8 | D |
| F18 | pin synchroniser bypass (1 flop) | faster peer clocks (TDM BCLK floor P 10 → ~8; 12.288 MHz is still out) | ~0.4-1.2k est. | 0.5 / 0.5 | **high**: metastability can't be tested | none | none | D |
| F25 | chip-wide soft flags (ask 5) | SpaceWire full duplex, dual 1553 RT waits | ~1k est. | 0.5 / 0.5 | low | yes: a poll | none | D |
| F21 | relocatable code (port / channel base a thread) + 2-deep LR (rev-arch risk 5) | combos of repeated instances in 1024 words; less inlining (lin 1155, hdlc 1104, RDM 957, SWIM 976) | ~5.5k est. (B) | 2 / 0.4 | high (ISA: CALL / RET, formal-isa) | yes: code copies | none | D |
| F17 | run-time delayed read on our clock (rdly.v) | EnDat delay compensation (heldout-3 gap 22) | 3.44k sketch a port | 1 / 0.3 | medium | none | none | D |
| F19 | Ethernet DDR sampling of the rx pin | 10BASE-T's ±13.5 ns jitter (measured ±8-10 ns) | ~3k+ est. a port, a datapath rework | 1 / 0.3 | high | none | none | D |
| F26 | two ports on one pin, wired-AND (r4-e2e-clk i2c_pair) | i2c_pair on chip | ~1.5k est. | 0.5 / 0.3 | medium | yes: two pins tied on the board | none | D |
| F13 | cond stamps on 2 entries | exact `~elapsed` (timers e1 / e2) | ~2.1k (cond-unit: 4.2k on 4) | 0.5 / 0.25 | low | yes: a port in stamp mode | F12 | D |
| F22 | 2-deep host write queue (hostq.v) | host write rate | 2.38k sketch (4.42 - 2.04) | 0.5 / 0.2 | low | yes: F3 + host polling | F3 | D |
| F24 | port cell table + raw flag (asks 8, 4) | KNX TP1, DHT22 / PT2262 decode, S/PDIF, 1553 | ~9-10k est. a port | 2 / 0.2 | high | yes: LDX a bit, ~4 ops a bit | F2 | D |
| F20 | ~on entries 2 → 3 a thread | lin's 3rd ~on (lin still needs 7 counter entries) | 7.0k (B) / 4.6k (C) from area-levers | 0.2 / 0.03 | low | none | F4 | D |
| R2 | rev-chip #2: 2P B-port collision guard | correct host reads on a 2P data SRAM | 0.15k (review) | n/a | none | none | none | n/a for B / C (1P); must for any 2P package |
| — | chip ID register | silicon / image match | +55 µm² | landed (429ff96) | | | | done |

Ruled out, and why:
- **Software USB FS** cannot work at any slot count (usb-fs.md §3c).
- **A fixed USB SIE** works against the flexibility goal.
- **The code table as the coding path** costs ≥ 5.3k a port, for codes
  no board uses.

## Recommended set

**Tier 1** fits either package:

| item | area |
|---|---|
| F1 rev-tport fixes | 0.1k |
| F3 1P blocked-request yield | 0.1k |
| F4 cond cascade | 0.31k |
| R6' od oe from next state | 0.1k |
| R5 host byte snapshot | 0.12k |
| F2 line coding on port 1 | 2.12k |
| F10 I2C filter (cond_filters 2, nets from f) | 1.1k |
| **Tier 1 total** | **≈ 4.0k** |

**Tier 2** is for C (or B, if a routed GDS run shows the margin):

| item | area |
|---|---|
| F8 + F9 port 1 lookahead and USB rules | 1.52k |
| F7 byte rings | 3.4k |
| F6 take cursor, 2 channels | 5.06k |
| F5 FIFO threshold, 2 channels | 2.2k |
| **Tier 2 total** | **≈ 12.2k** |

| package | set | yosys | LibreLane (×0.97) | margin to 350k |
|---|---|---|---|---|
| C | Tier 1 + 2 (16.2k) | 346.9k | ≈ 337.4k | ≈ 12.6k (still ≥ 7.8k at +30% on the sketches) |
| B | Tier 1 (4.0k) | 360.2k | ≈ 348.5k | ≈ 1.5k: B already shows GRT overflow 248, so only with a routed run |
| B | Tier 1 + 2 | 372.4k | ≈ 360k | over |

**Recommendation: package C with Tier 1 + 2 (+16.2k).** On B, take Tier 1
only. Each item sits behind a pkg.ml feature token or parameter, so
dropping one after a failed GDS run is a one-line package edit, not an RTL
revert.

## Schedule before 01-10

The estimates are agent-days, each including the proof, the e2e and the
doc. tapeout.md's critical path takes the first GitHub GDS dispatch on
01-04, so the RTL lands in two drops, each with a GCE GDS run (~2 h,
~$0.3).

| drop | lands by | items | agent-days | proofs to rerun |
|---|---|---|---|---|
| 1 | 01-02 | F1 (1.5), F2 merge from r4-usbfs (1.5), F3 (1.5), F4 (0.5), F10 (0.5), R5 (0.3), R6' (0.5) | ~6, parallel in 3 worktrees: ~2 days | tport per class + tport_line, cond, data1p (+ integration asserts), formal-pkg C, eqy, e2e on C |
| 2 | 01-07 | F8 + F9 (3), F6 + F7 one bchan / Bisa 5 revision (3), F5 (1) | ~7, in 3 worktrees: ~3 days | tport, bchan, formal-isa (new CHK classes), TV, e2e |
| freeze | 01-10 | GCE GDS of drop 2: if hold / precheck / route fail, drop Tier 2 items by package token and rerun | 1 GDS run | |

The compiler side of every item can land after the freeze. For F3, F5,
F6 and F7 it already exists behind `JS_BARREL_CAPS` or the r4-usbfs
flags. The hardware only has to be there and proven. F8 is the one item
whose late failure is likely: if its proof is not closed by 01-06, ship
without it, and USB FS stays out.

## Deferred, explicitly

Each item below has a workaround, or no named protocol needs it at its
cost.
- F11 co t_hold and stretching: two ports, or software stretching.
- F12 start event and F13 cond stamps: a cond edge watch, PSTAT polling,
  or a port in stamp mode.
- F14 small tport modes and F27 biphase mark: both unproven; F27 is not
  yet designed.
- F15 copy path: a copy thread.
- F16 second pending item.
- F17 delayed read: EnDat only.
- F18 synchroniser bypass and F19 DDR sampling: rate limits we state as
  limits.
- F20 a third ~on entry.
- F21 relocatable code and the 2-deep LR: code copies.
- F22 deeper host queue.
- F24 cell table: software coding.
- F25 soft flags: a poll.
- F26 wired-AND pins.
- R4 uo idle register: take the uio pin rule instead.
- R2 does not apply to B or C.

Owner decisions:
1. The package. C takes the whole set; B takes Tier 1.
2. Whether pair (USB only, 377 µm² of F2) stays.
3. Whether F8 is attempted. It carries the most risk in the set.
4. The R4 pin rule against the 7-flop register.
