# A small DSL core with library idioms (study, r4-dslcore, 2026-12-29)

Question (owner, 2026-12-30): replace the DSL's growing construct set by a
small core with precise timed semantics, co-designed with general hardware
primitives so that lowering is mostly 1:1. Every protocol idiom becomes an
OCaml library function. Hints, if any, are annotations the semantics
ignores and the validator checks.

Base: origin/dsl-v4 d640727, issue variant C. Line concept:
docs/studies/linecode.md (r4-linecode e3e81bb). Prototype:
`docs/studies/dsl-core-src/` (its own dune library; the existing DSL is
untouched).

## 0. Answer

- **A core of 15 statements** (section 2) over 16-bit words, plus one
  port-configuration record (the coder) and two item kinds (Word, Seg).
  Everything else in proto.mli is either a field of these or a library
  function. Of 108 inventoried constructs, 62 map to a core statement or
  field, 26 become library functions, and 20 go (14 of them have no
  users).
- **Stretch, speculation, arbitration, timeouts and `~on` are not
  keywords.** Stretch is a coder field (`pause`), speculation is a
  Seg queued behind the receive plus `Abort`, arbitration is a Word's
  `check` plus a `Flag` event, a timeout is a `Wait` deadline, and `~on`
  is `On` plus handlers that re-arm (section 3).
- **Expressibility.** Sets 1-3, the examples and the fanout boards: 52 of
  66 rows fit, 4 in part (no fractional rate), 10 do not (all hardware
  limits that today's DSL also fails). Set 4: the core expresses every
  language gap L1-L6; what remains is hardware (anchor width, lanes, cond
  entries, SRAM). Section 4.
- **Intent recovery.** Nine places remain (section 5). Four go away with
  general hardware that is already proposed (exact stamps, F17's queue
  rule, F2/linecode coder on more ports, a queued-ahead result); the
  rest are scheduling choices the compiler makes and the validator checks.
- **Prototype (section 6).** uart, SPI target and host, I2C node and
  USB LS written in core + library and lowered to ISA A. Words are lower
  than today's compiler on every board (17/25/32/252/760 against
  17/28/40/325/1167). Slots are equal or better: I2C fits at 1 slot
  (today >8); USB LS: >8 in both, by 2 cycles in software destuffing
  at ≤7 slots, undecided at 8.
- **Migration (section 7).** The core is a new IR beside `Ir`; Proto's
  constructs become library functions building it; the interpreter
  becomes the core's interpreter (ports and conds are its only state);
  the certifying validator gets smaller, because certify.md's window
  semantics is already the core's.

## 1. Inventory of today's DSL

Sources: proto.mli (v16), ir.ml (v3), interp.ml, compile/barrel_lower.ml.
Users counted over 98 protocol files (examples, fanout, held-out 1-3).

| class | rows | what |
|---|---:|---|
| CORE | 62 | pins and kinds, levels, conditions (`is`, `rises`, `falls`, `stable`), vars/params/results, channels, `line` and its fields (idle, order, coding, period, clocked, clocked_by, resync), `field`, `reserved`, `skip`, `by_receiver`, `monitored`, `arbitration`, `crc`, `hunt`, `within`, `drive`, `:=`, `branch`, `hold`, `wait`, `fail`, `goto`, `machine ~on`, `pop`/`push`, tables, anchors, expressions |
| LIB | 26 | `send`/`receive`, `chars`, `expect`, `stream`, `Timing.pulses`, `field ~bits/~into/~order`, `crc ~ok`, `feed`/`sum_acc`/`checksum`, `wait ~elapsed`, `machine`, `forever`, `seq`, `mux`, `loop`, `~inverted`, `~de`, `stream ~into`, times (`us`, `ms`) |
| REMOVE | 20 | 0 users: min_gap, shared, clocked ~read, ~sample:Both, ~preload, ~release_at_edge, pulses ~others/~tol, raw cells, sym/syms, coded, crc_acc, park, stream ~keep/commit, peek, array ~host, receive ~on_edge, previous; target surface: Time cost rules, Limits, cycles_of ~min, Barrel/lint/Cost |

The heaviest lowering paths today are the word path (~900 lines), the
transfer and line setup (~720), pulses (~450), software stuffing (~340),
`machine ~on` (~300), anchors (~300) and assignment of wide values (~300).
In the core they are: Word and Get (1:1), Config (1:1), Seg lists, the
coder's table (linecode), On, Stamp + At, and library word splitting.

## 2. The core

The spec is `dsl-core-src/core.ml` (types + the semantics comment, 192
lines). Summary:

**Semantics.** Time is in 60 MHz cycles. Statements take zero logical
time except the blocking ones (Put on a full port, Get, Wait, Pop/Push,
Config on a busy port), which end at the cycle of the event they wait for.
Pins change only through ports. A port is a queue (one running, one
queued) of items on one pin under its coder. An item starts at the end of
the one before it if that one is still running; else as from idle: at
`now` (a window `[now, +inf)`: the target's latency), exactly at `At t`,
or at the coder's start event (`start_on` edge, `hunt` pattern). A read
Word's bits are the port's result; Get takes results in order; a result
not taken before the next one lands is an overrun. Port flags (under,
over, mis, lost, ended) and condition entries are events. Every time value
is a Stamp plus constants.

**Statements (15).**

| # | statement | meaning | barrel |
|---|---|---|---|
| 1 | `Set r e` | r := e (16 bits) | ALU ops (soft var: SFLG) |
| 2 | `Store t i e` | t[i] := e | ST |
| 3 | `Crc r spec e n` | CRC step over n bits | CRC |
| 4 | `If e a b` | branch | Bcc |
| 5 | `Goto l` | jump (a loop must pass a blocking statement) | JMP |
| 6 | `Config p coder` | the port's coder; waits for idle | PCFG |
| 7 | `Put p item (At t)?` | queue an item; exact start if t | OUT / DRV (+ SETT, AT) |
| 8 | `Get p r n` | the oldest result | IN |
| 9 | `Abort (Port p / Cond c)` | drop items, result, flags / clear Fired | PABORT / cond clr |
| 10 | `Wait [ev, label?] (deadline, label)?` | first event, or the deadline | WAIT (EVT loop over 2 sources) |
| 11 | `On [ev, label]` | arm preemption; an entry disarms when it fires | ON / OFF |
| 12 | `Push ch e` | blocks while full | PUSH |
| 13 | `Pop ch r` | blocks while empty | POP |
| 14 | `Stamp r (Rise c / Now)` | an entry's rise exactly; or a cycle >= now (window), exact for what is timed from it | CIN / TIME |
| 15 | `End (None / Some e)` | Done / Fail e | DONE / FAIL |

**The coder** (a port's configuration): `timing` = `Rate {a; b}` (change,
read a later, next change b later; a and b may be registers),
`Clock_in {clock; sample; hold; min_period}`, or `Clock_out {clock; a; b;
cpol; cpha; od_clock; pause}`; `code` = the linecode `Coder.t` (the
prototype still has `Nrz | Manchester | Table`); `od`, `idle`, `msb`,
`start_on`, `resync`, `hunt`, `read_from`, `until`. With linecode adopted,
`stuff` leaves the record (it is a table property) and `until` gains
`Violation`.

**Items.** `Word {v; n; drive; read; check = No|Mon|Arb; rep; last}`
(n ≤ 16, a constant or a register) and `Seg {level; len}`. With linecode,
Word gains `raw` (bypass the table: HDLC flags, Manchester violations).

**Conditions** are the cond unit's entries as data: two sources (pin,
another entry, soft flag), a LUT over (a, a', b, b'), a filter, a mode
(plain, held t, count, count to n). They are configured at load, like
the program.

**Window rule.** An unanchored start, a `Within d` deadline and `Stamp
Now` are windows, not exact cycles. This is certify.md section 2's
refinement semantics, so the interpreter picks the earliest point and the
validator proves the target lands inside. Exact time comes only from a
Stamp of a rise, or from At relative to a Stamp.

Rules found while mapping protocols, now part of the spec:
- `start_on` re-arms every queued or repeating read word (tport es), not
  only from idle (UART/MIDI/Modbus streams).
- On arbitration loss the running word becomes a read and the queued item
  is dropped (tport section 3).
- A Seg's level holds after it ends until the port's next item; End does
  not reset ports (ISO 7816 RST/VCC, PSX /SEL: set 4 L3).
- An `On` handler must Get a word that completed before it Aborts the port
  (the result-vs-abort race is then defined).

## 3. Stretch, speculation, arbitration, timeouts, `~on`

**Stretch on a clock we drive.** A coder field: `Clock_out ... pause =
Some m` means an item that arrives up to m cycles late pauses the clock
instead of failing (tport co's late-item pause). The peer is clocked by
us, so its view of the bits is unchanged; the semantics is a window on
each Clock_out item start, like any unanchored start. `pause = None`
means exact (an underrun is a failure). r4-fit-stretch measured the
value of making this the default where the protocol allows it: with
`~stretch:(us 100)` jtag, qspi and mdio fit at 1 slot and sd at 4;
without it all four need more than 8. The library sets it per protocol
(SPI host, JTAG, MDIO, SD, I2C controller: yes; a clock with a minimum
frequency: no). It is general: one field, every clocked-out protocol.

Peer stretching (an I2C target holding SCL low) is the other direction:
the od clock waits for the clock pin to read high before it counts
t_high. That is F11's stretch read. It is general for every od clock we
drive (i2c, smbus, ps2 host inhibit, cbm_iec), so it belongs in
`Clock_out` as the meaning of `od_clock = true`, not as a keyword.
F11's other half, `t_hold` (data changes t after the clock's change edge),
is a Clock_out field too (it already is in Clock_in); ps2 x2, odf_tx x3
and i2c x2 use it. Both are general.

**Speculative reply (USB FS turnaround).** In the core, the receive's last
word is a `rep` read with `until` = EOP. The library queues
`Put (dm, Seg {level = Released (or J); len = turnaround})` behind it,
decides while the Seg runs, then either Puts the reply (it starts at the
Seg's end, by the queue rule) or `Abort (Port dm)`. No `speculate`
construct: it is a 4-statement library function
`reply_after ~turnaround ~decide ~reply ~else_`.

The hardware primitive this needs is exactly the queue rule "an item
queued behind a word that ends by `until` starts at that end". That is
r4-usbspec's F17 (gated segment: one AND term in take_buf). Without F17
the port takes the queued segment at the word's last read, so the rule
would be false. Recommendation: adopt F17 as the definition of
`rep` + `until` + queue, not as a USB feature. Port-side select (psel,
+2.1k a port) is not needed: USB's choice is thread work (CRC5, address,
endpoint state), and "no reply" needs an abort anyway. What F17 does not
fix is the decision's own latency (about 17 ops at 8 slots, the abort
path about 105 cycles on RTL): that is a compiler/scheduling problem
(precompute per-endpoint reply kinds in Idle, as the USB LS prototype
precomputes `head_word` constants).

**Arbitration and readback.** `Word {check = Arb}` (a 1 sent, 0 read sets
`lost` and the word becomes a read) and `check = Mon` (any difference
sets `mis`). The program reacts through `Ev (Flag p)` in an `If`, or
`On [Flag p, l]`. I2C's controller (`byte_arb`, prototype p_i2c.ml) Gets
the byte, tests the flag, and on loss becomes a target with the address
already read: no "frame becomes a receive" keyword.

**Timeouts.** `Wait [events] (Some (Within d, label))`: one deadline per
wait (the thread's timer T). Inside a transfer, a timeout is a Wait on
`Result p` with a deadline between Gets (set 4 L5: BACnet's inter-char
abort, HDQ's per-bit max, ISO 7816's error-signal read). Watchdogs over a
whole machine (no answer in t) are `On` over a held condition, or over
T reached (C2 below).

**`machine ~on`.** `On [Fired c, label]` arms up to the package's entry
count; firing disarms the entry and cuts off the running statement. A
library `machine ~on` emits handlers that re-arm and Abort what they
must. The I2C target's START/STOP handling is 2 blocks of 5 statements.

## 4. Expressibility

### 4.1 Examples, fanout, held-out 1-3 (92 files, 66 rows)

- **52 fit**, most with one of the core fixes below (no new hardware).
- **4 in part**: spdif, iolink, crsf, pdm rate. No fractional Rate
  (a 1/n-cycle phase accumulator in tport would fix all four).
- **10 do not fit**, all hardware: can_fd BRS (rate change mid-grid),
  i3c / cjtag / rffe BPC (per-bit od/oe), qspi_dtr controller and pdm
  stereo (both-edge Clock_out, F14), usb_fs (needs F2 + F8/F9), endat
  delay compensation (F17-like), TDM at 12.288 MHz (pin latency floor),
  spdif TX at full speed. Today's DSL fails the same ten.

Core fixes found by the mapping, all reflected in core.ml or listed as
open:

| id | fix | status |
|---|---|---|
| C1 | soft-flag cond source and Set on a soft var | in core (`Soft`, `Sflag`) |
| C2 | T reached as an `On` event (watchdogs) | open (one line in `event`) |
| C3 | run-time cond threshold (`stable ~for_:(cycles_of r)`) | open: a Config-like statement for an entry |
| C4 | read a cond counter | open (expr `Count c`) |
| C5 | an exact time origin without cond stamps (packages B/C) | in core (`Stamp Now` + At); exact edge times need C6 or F13 |
| C6 | a coder whose results are edge stamps (tport stamp mode) | open (a `Stamps` timing) |
| C7 | a Seg's level holds; Seg `last` | in the semantics |
| C8 | start_on re-arms queued words | in the semantics |
| C9 | arbitration-loss rule | in the semantics |
| C10 | lanes groups; Clock_out with register a/b; a clock from a cond net | open (pin groups, expr fields) |
| C11 | Crc over a register pair (CRC-24/32) | done (W7d): `Crc (lo, Some hi, spec, e, n)`, the barrel's wide CRC; core_lower pairs lo:hi on an even register, else through r0:r1 |
| C12 | cond PAD output (copies, inversion, gated carriers) | open: process-level `conds` with an output pin (F15) |
| C13 | the package's event counts (2 WAIT sources, 2 On entries on C) | target check, not semantics |
| C15 | channel-threshold events | needs F5 |

### 4.2 Held-out set 4 (heldout-4.md, 16 protocols)

Every language gap of set 4 is expressible:

| gap | protocols | core + library |
|---|---|---|
| L1 run-time timing offsets | PECI MTN, CPPM widths, ISO 7816 guard N, LocoNet window, X10/AS-i | every time is an expression: `Seg.len`, `At t` with t = Stamp + `Set` arithmetic. No construct |
| L1 `stream ~words` expressions | LocoNet `cnt-3`, BACnet length | a library loop with a counter register |
| L2 carrier | SIRC | linecode `carrier net` (aux gating), or a cond PAD AND (C12) |
| L2 chars on cells | HART | chars is a library function over Words on any coder; the +0.08% whole-cell rate stays (no fractional Rate) |
| L2 raw cells, sync violation | DP AUX | Word `raw` (linecode OUT aux bit 3); the reader ends on `until Violation` |
| L2 resync / edge-to-edge decode | LTC 0.1×-10× | not by a coder (a speed-following biphase is not a table code); stamps per edge (C6 or F13) and a software classifier: about 2.4-24k edges/s, cheap on the barrel |
| L2 variable-rate pulses | PECI | Segs with register lengths (TX); stamps (RX) |
| L2 APM signed pulses | AS-i | `Coder.table ~aux:Own` on a pin pair (alternation in the state); needs the pair on two free pins (linecode, F3) |
| L3 `drive ~keep`, `output ~rest` | ISO 7816, PSX | the Seg-holds rule; the rest level is the coder's `idle`, loaded with the image |
| L4 hunt > 16 bits | POCSAG 32-bit sync | hunt 16 + a 16-bit read + If, re-hunt on mismatch; or a per-bit software sliding compare (1200 baud: free) |
| L4 CRC syndrome | POCSAG BCH(31,21) | `Crc` leaves the remainder in its register: the syndrome. 1-bit correction = a table lookup (`Idx`) |
| L4 frame repeat | POCSAG batches | `Goto` loop |
| L4 table reads cost as muxes | PECI CRC table | `Idx` lowers to one LD: 1:1, no mux |
| L4 shared arrays | CPPM | not in core: tables are per process. Across processes: a channel. Open (a one-writer shared table needs a memory rule) |
| L5 timeouts inside transfers | BACnet, HDQ, ISO 7816 | `Wait [Result p]` with a deadline between Gets; ISO's error signal is an At-placed read Word |
| L6 wired-OR (high wins) | PECI | `Od` + `Coder.inverted`, if the inv stage sits before od in the pad path (a linecode RTL detail to confirm) and the board has a pull-down |
| L6 ISO 7816 inverse convention | ISO 7816 | chars is library: complement and MSB-first on the data bits only |

What stays for set 4 is hardware: 16-bit anchors (H1: the library splits a
long At into T-relative deadlines then the At, which is exact because AT
counts from T), 6 ports for 8 servos (H2), cond entries for ISO's WT
(H3: a Count entry on a tick, or a software count of 9600 etu deadlines),
SRAM (H4), and the receive start stamp (F4 = C6/F13).

### 4.3 What does not fit at all

The 10 hardware rows of 4.1, fractional rates, lanes outside port 0,
shared tables across processes, and on package C: exact edge stamps (0
cond stamps; `Stamp Now` gives exact time only for what we start, not for
what we see).

## 5. Intent recovery that remains

| # | where | today | with general hardware |
|---|---|---|---|
| 1 | word boundaries: where a read word ends so a decision has its bits (CAN DLC, USB PID, SPI command) | compiler splits fields | none removes it (16-bit words). The library chooses n; the schedule check reports a miss. The SPI target prototype splits 3+5 explicitly |
| 2 | hoisting the next Put before work (ACK after a CRC verdict, replies, clock pauses) | compiler gap C1 of sets 3/4 (7 protocols) | F8 result register (a Put sits behind a held result); `pause` for our clocks. The core makes order explicit, so this is the library's job; the checker shows the slack |
| 3 | software form vs port feature (stuffing, hunt, lanes, coder) on fixed ports | compiler matches | linecode coder and hunt on more ports; or a package-aware library choice (the compiler then only allocates) |
| 4 | cross-port alignment (DE, JTAG TMS+TDI, D+/D-) | compiler infers | two `At t` with the same t are exact; a peer clock aligns for free; a pin pair (linecode aux) |
| 5 | exact times the port does not stamp (receive start, EOP, last stop bit) | rebuilt from the grid | F13 cond stamps, F12 started bit, or a second port in stamp mode on the same pin (free on the mux packages). `Stamp Now` covers what we start |
| 6 | long times (> 4095-cycle phases, > 2^15 anchors) | tick choice and rounding | the tick is a coder/cond field the library sets; long anchors as T-relative deadline chains |
| 7 | more events than WAIT/On sources | poll loops | an OR entry for pin events (library); F20 is poor value |
| 8 | the result-vs-abort race at a cut-off | unstated | the semantics rule in section 2; F2 lend/`ended` |
| 9 | Config junctions (START/STOP, single→quad) | bounded by the compiler | the queue rule could extend to a queued Config (not proposed) |

F11 (co t_hold + stretch reads), F15 (the copy path: copies, uart_proxy,
usb_ls's D+ copy) and F13 (2 cond stamps: timers, receive starts) are each
general primitives: a Clock_out field, a process-level condition output,
and an exact source for `Stamp`. None is a protocol special case. The
only USB-specific hardware asked for in this study is none: F17 is the
queue rule, and the linecode table replaces nrzi/stuff.

## 6. Prototype

`docs/studies/dsl-core-src/`:
- `core.ml`: the spec (types + semantics);
- `lib.ml`: declarations, operators, condition builders, waits, frames
  (`F`/`C`/`X` items packed into ≤16-bit words), send/receive (receive
  queued one ahead), CRC over items, UART char words;
- `lower.ml`: core to ISA A (register allocation weighted by loops, a
  load cache, direct branches, Sethi-Ullman temps; 418 lines);
- `ctime.ml`: the schedule check: explores op paths with the issue model
  (`Barrel_model.issue`), port timelines and obligations (Put before the
  previous item ends less accept; At 5 ahead; Get before the next
  deposit; Config at idle), at k = 1..8 slots;
- `p_uart.ml`, `p_spi.ml`, `p_i2c.ml`, `p_usb.ml`: the boards;
- `report.ml`: the table below (`LIST=1` dumps the ops, `CT_WHY=1` the
  per-k reasons).

Results (default package; today = jsc on the same boards at d640727):

| instance | core stmts | core words | core slots | today words | today slots |
|---|---:|---:|---:|---:|---:|
| uart transmitter | 8 | 17 | 1 | 17 | 1 |
| uart receiver | 15 | 25 | 1 | 28 | 1 |
| spi target | 25 | 32 | 1 | 40 | 1 |
| spi controller | 7 | 12 | 1 | (no board) | |
| i2c node (controller + target) | 175 | 252 | 1 | 325 | >8 |
| usb_ls device | 424 | 760 | >8 (see below) | 1167 | >8 |

USB LS: at 1 to 7 slots the data stream's bit loop misses by 2 cycles
(an overrun at the 1-bit read). The loop is software destuffing, 11 ops a
bit against a 40-cycle bit. At 8 slots the check does not finish (more
than 3M states, mostly in Idle's command/timeout loop), so the 8-slot
answer is open. What closed the other misses was library code, not
compiler inference: the PID's tests moved after the token's single 16-bit
read, the call's return index set while the hunt runs, the SE0 end taken by
`On` instead of a 2-source Wait in the bit loop, and the dispatch ordered
hottest first. With the linecode coder (NRZI + stuffing in the port,
section 0 of linecode.md) the bit loop goes and the stream is 16-bit
words, as for the other boards.

Caveats:
- The generated code is not run: no simulator or RTL e2e. The schedule
  check is the only evidence for slots. It treats `SETT` with an unknown
  T as unchecked (the USB reply's At after a Stamp), and channel ops as
  non-blocking at the earliest cycle.
- The I2C controller's `pause` (1.5M cycles) does not change its slot
  count; the target side was the bottleneck today.
- The prototype's coder still has `code = Nrz | Manchester | Table` and
  `stuff`; USB LS uses software stuffing on the code table's NRZI, as on
  package C without F2.

## 7. Migration

1. **Core IR beside `Ir`.** `core.ml` moves to `dsl/core/` with its
   interpreter. Nothing in dsl/src changes at first.
2. **The library re-implements Proto.** `send`, `receive`, `field`,
   `chars`, `stream`, `machine`, `stable`, `crc`, `expect`, `hold`,
   `wait` become functions building core blocks. Boards port one at a
   time; a board that ports is checked against its old interpreter bench.
   The removed constructs (section 1) are dropped when no board uses them.
3. **The interpreter becomes the core's.** Its state is the ports (item
   queues under a coder: linecode's reference `coder.ml`), the cond
   entries, registers, channels and T. The Cost model and the run rules go
   (zero-time semantics); the window rule replaces them.
4. **The compiler** becomes lower.ml's 1:1 pattern plus schedule check,
   plus the scheduling the library cannot do (register allocation,
   hoisting within the semantics' freedom, tick choice). barrel_lower's
   8865 lines shrink to the lowering of 15 statements and the coder.
5. **The certifying validator (certify.md, r4-cert2).** Its refinement
   relation already treats unanchored starts and deadlines as windows, so
   the core's semantics is its spec with no change. What it no longer
   needs: per-construct cases for chars, stream, pulses, stuffed, anchors
   and `~on` (each is now core statements). What it needs: the coder
   (linecode's one table rule, W1-W3) and the queue rules of section 2
   (F17's included). Hints (register placement, tick, word splits) are
   choices the semantics ignores; the validator checks the result, not the
   hint.
6. **Keep the existing DSL working** until every board in dsl/boards and
   the held-out sets passes its bench in the core form.

## 8. Open decisions for the owner

1. Adopt the 15-statement core and the migration plan (section 7).
2. Adopt F17 as the core's queue rule for `rep` + `until` (speculation as
   a library function), and drop psel.
3. Make Clock_out `pause` the library default where the protocol allows
   it (r4-fit-stretch: jtag/qspi/mdio 1 slot, sd 4), and put F11's
   t_hold and od-clock stretch read into Clock_out.
4. Exact edge times on package C: F13 cond stamps (2.1k), or a stamp-mode
   coder on a second port (free, costs a port). `Stamp Now` covers only
   what we start.
5. The open core fixes C2, C3, C4, C6, C10, C11, C12 (each a field or an
   event, no new statement).
