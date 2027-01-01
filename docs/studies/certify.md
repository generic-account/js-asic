# Certifying compiler: every program that compiles is proved

Goal (owner): every program that compiles is proved correct, functional
and timing, unbounded. The compiler emits a certificate with the
program; a validator checks it; output that does not check is refused.
Fuzzing can then find bugs only in the trusted base.

Status (r5 W6): the validator on the core, `verif/cert/cc.ml`
(`cc CCERT ...`), certificates from `corec -cert DIR` (compile/core,
compile/core/core_cert.ml), gate `make certify` (every instance of every
ported board; `CERTIFY_BOARDS` for some). The barrel-era validator
(verif/cert/cv.ml, its symbolic domain symd.ml and its own port model)
is deleted; its history (r4-certify, r4-cert2, r4-cert2-port) is in git.
`make prove` (verif/tv, the old compiler's untimed TV) is unchanged.

## 1. What is proved

Per instance (one core process on one ISA thread): for every behaviour
of the outside world (line levels and edges, the host's words, room and
pops, at any times), every execution of the ISA program, of any length,
makes the same commands as an execution of the core process that
core.ml's semantics allows, in the same order with the same values: per
port its configuration (mode bits, the timer's phases in cycles), its
items (flags, the bus word), its takes of results; per channel the words
pushed and popped; and the load-time idle levels (`boot`). Timing: every
item starts inside `Core.Window` (from idle at or after now + 3; queued
behind the item before unless that one is `last`), a take is before the
next deposit whenever the core's is (no overrun the core has not), both
overrun in the same cycle or neither.

The cc.ml header lists the pieces; in short:

- core side: `Core_interp.Make (D)` (the interpreter's statement rules)
  over Smt_comb, D hooks only at the blocking statements and leaves; the
  bus commands from `Core_interp.Cmd` / `coder_regs` (the interpreter's
  own encoding; `Port_spec.cfg_write` is the PCFG rule both use);
- ISA side: `Bisa_step.Make (Smt_comb)` issued by `Issue_rule.Track`
  with `Bisa.issue_facts`;
- ports: one timeline per port from the ISA's commands, timed by
  `Port_spec.Times` with `Pkg`'s pipe / sync / accept; the core is held
  to that timeline, differing only inside its windows;
- the world: fresh symbols, the same to both sides; times within 2^28 of
  each other; no stated parameter bounds: a range the program requires
  (`Lib.require`, e.g. uart's `baud_divisor <= 8192`, the port's 12-bit
  counts; qspi's `dummy` in 1..16, one word) is its own branch to `End`,
  which cc follows, and a mode keeps the bound where it holds at the cut
  (the `cfg_ok` rule, as core_time learns it); a param within its width (the host's contract, Core.Host: the image does
  not mask a narrower param's page word; found on qspi's 8-bit
  `address#1`).
- a mux package (C, R5: 6 ports): the thread's code runs on the ports
  `Barrel_image.map_op` allocates to its pins (a bijection; Bisa_step
  treats every port alike). Before r5 W6b every op blocked there, so
  `make certify` proved nothing at C / R5.

Proof: cuts at the core's blocking statements; a cut's mode is the state
abstracted (registers in their homes, each port's configuration and
items, times as now plus constants and phase multiples, intervals joined
and widened after 3 joins); from every mode every path to the next cut,
forked by the solver; each end must be covered by a mode of its cut (one
validity query), which gives induction with no depth bound. Solver:
yices (`JS_SMT` overrides; z3 hung on one query, bitwuzla slower).

## 2. Results (local, CHIP_PKG=C and R5, dsl-v4 19cee1b + r5-w6c)

| instance | C | R5 | first blocker / figures |
|---|---|---|---|
| uart.transmitter | PROVED | PROVED | 3 modes, 63 paths, 9 s |
| uart.receiver, uart_proxy.receiver | PROVED | PROVED | 4 modes, 95 paths, 32-35 s (Window.take, section 3) |
| qspi.flash_reader | PROVED | PROVED | 6 modes, 56 paths, 12 s |
| mdio.mdio_controller | PROVED | PROVED | 6 modes, 111 paths, 92-95 s (registers kept across the hold: terms; T past 2^15 from its stamp: a hold in steps) |
| dmx512.receiver, i2s_* audio_tx | REFUTED | REFUTED | Window.abort: the STOP of an Abort of a running port more than 5 cycles after the core's now (the schedule check does not hold it, core.ml; section 2.1) |
| biss.encoder_master | REFUTED | | 494 s: the ISA does not take the result where the core's Get on ma does (open: cc or compiler) |
| dmx512.transmitter (checked since W5d) | UNSUPPORTED | UNSUPPORTED | a soft flag (SFLG: a cond entry over a Flag the program sets; no window for its timing) |
| i2s_* audio_rx | UNSUPPORTED | UNSUPPORTED | a Clock_in read's timing |
| i2c_pair.i2c_node #1 #2 | UNSUPPORTED | UNSUPPORTED | an arbitrated word (arb) |
| wiegand.wiegand_reader | timeout (300 s) | timeout | paths: every report's Push races the Fault entry and the host's room |
| usb_ls.usb_device (R5) | | UNSUPPORTED | a coded line |
| sent.sent_transmitter | UNSUPPORTED | UNSUPPORTED | LDX (a table) |
| probe_and_can.swd_host | UNSUPPORTED | UNSUPPORTED | CALL |
| i2s_master.audio_clocks, jtag, lin, modbus, sd | UNSUPPORTED | UNSUPPORTED | no slot count: an unchecked image (W5d), never certified |
| spi_pair | | | not compiled since W5d (Core.Wiring: two instances on one pin) |

### 2.1 r5 W6c: condition entries, On, Abort

Each from its one definition:
- the image's entries (cert `cond` lines: sources, LUT, mode, threshold)
  against `Cond_spec.of_mode` / `pair` and the sources the core names;
- the world's events frozen per instant: what the core sees at now the
  ISA sees in the cycles after (a level, data, room: one fresh value per
  now; a fired bit: set at a rise, held until its clear; after a clear
  the next rise at now + 1 or later);
- an armed ON races each blocking ISA op (IN, OUT, PUSH, POP, WAIT,
  PCFG): the earliest slot of an entry's rise wins, ties to the lowest
  entry (Bisa_step's fire); the core's run loop checks the same entries
  before each statement (`Core_interp`'s new `armed` hook, the concrete
  interpreter's `event`); a Wait on one event (a port's, a channel's, an
  entry's) is the ISA's WAIT on that source;
- `Abort (Cond c)`: the ISA's PCFG ca_clr of that entry's bit;
  `Abort (Port p)`: PABORT, its STOP within `Core.Window.abort` of the
  core's now when an item runs past that (the obligation), the port's
  items, deposits and result dropped on both sides;
- a queued item on a Clock_out line with a stretch: `Window.paused`
  from the end before (core_time's rule: any lateness pauses); without
  a stretch, none;
- a run-time phase is exact (<= 4095, or a multiple of 16: core.ml); a
  zero count on a Clock_in only for a zero (Port_spec: a = 0 is the
  other edge);
- a run-time word count outside 1..16, or a Get the ISA waits on at IN
  with nothing due and nothing armed: the path ends (the reference
  refuses; the core is stuck there too);
- a var or result starts as the same unknown on both sides, within its
  width; a narrower var's home stays within the width at a cut when it
  does on the path (the core keeps the low bits);
- a register that is a term over other slots (e.g. a word built from two
  vars), or equal to the T register, is kept as that term at a cut;
- a run-time Config puts the pin at its idle level (core.ml): the ISA's
  DRV of that level right after its PCFGs (core_lower), its level the
  obligation; without one (core_lower's drv_free pins) only where no
  segment holds the pin. A load-time Config (Core.Load: the first of the
  pin in an entry block's prefix) is the image's boot. No window is
  checked for the idle's cycle (core.ml: "in the next cycle"; open);
- At_t (W5c's Window.at_t): T within [now, now + 2^15) exactly there,
  the obligation; a T already past at once (where the mode's ranges do
  not show it under 2^15 past: UNSUPPORTED). A SETT's T is the cycle
  within 2^15 of the SETT (mod 2^16), from a TIME or an earlier SETT's T
  (mdio's hold: 2^14 steps from one stamp).

Mutants (section 4): level-src, abort-drop, cond-clr, on-drop,
count-spill, idle-level, at-t-late.

Found by cc (fixed in compile/core): a run-time word count needing both
temps overwrote the word in temp 0 (i2s audio_tx's low word, `Shl (Ext
(s0, 0, 8), padded << 3)` with `8 + (padded << 3)` bits: the word sent
was `padded << 3`). The word is now spilled while the count is worked
out. Images: only i2s audio_tx / audio_rx change (2 words), and those
images do not load at C or R5 (core slot entries 9 / 17 > 8: the old
compiler's image runs), so no e2e changes.

Resolved (W5f, decision A1 and its lag): Window.abort counts the WAIT's
wake (abort_slack = 3 + port_pipe 4 = 7) and, as Window.take, takes the
image's lag (core_time's longest Abort cut at its slot count, cert line
`abort <lag>`, at most Pkg.take_lag); it holds only for items that drive
the pin (a read's STOP is not seen: cc and core_time agree). cc then
gets past the abort on dmx512.receiver (REFUTED next at a Within 60000
chunked deadline, chain_summary: open) and i2s audio_rx (REFUTED at a
Clock_in queued read's next edge: open); i2s audio_tx is UNSUPPORTED (a
driven word on a Clock_in line). Was: Open (owner): Window.abort. core.ml's 5 cycles are not held by the
schedule check; the measured lags are spi_target 75, i2c 23, i2s 17,
dmx512 139 cycles. Either the check holds it (slots) or the window
grows; until then every instance with an Abort of a running port
refutes.

Before (the gate run at fc4f956, `make certify` at C and R5): every
instance UNSUPPORTED (the uart ones: "op 9 ... blocks on what the
validator gave it", the mux packages' ports).

Constructs added in r5 W6b, each from its one definition: ADDT now+ /
T+ and WAIT on T (Within d: the deadline at or after now + d,
Window.within; a deadline past 2^15 in core_lower's chunks); TIME / SETT
(a T from a TIME plus a constant or a run-time offset under 2^15; the
core's Stamp is the ISA's TIME, at or after now; At_t: T is the core's
register, exactly its cycle); a Wait on a channel's data / room (the
world's cycle, seen in X), with or without a deadline; DRV (a 1-cycle
segment; its raw bit only counts cycles at no tick); a word of a
run-time count (one path per value, 1..16); a driven word read back
(keep) or checked (mon: its mis flag is only seen through flags, still
UNSUPPORTED); a word that neither drives nor reads (clocks); a lanes
line (its read net no observable); a paused clock in Window.paused.

### 2.2 r5 W11: every checked image at R5

The sweep: every certificate corec -cert writes at CHIP_PKG=R5 (130
instances), cc at 600 s each. Before: origin/dsl-v4 49fdd0a's cc
(local, one at a time). After: r5-w11's cc (burst, GCE c2d-standard-8,
8 at once).

| | before | after |
|---|---|---|
| PROVED | 57 | 75 |
| REFUTED (solver witness) | 12 | 26 |
| UNSUPPORTED | 47 | 10 |
| timeout (600 s) | 3 | 7 |
| unchecked (no slot count: never certified) | 11 | 11 |

Every image PROVED before is PROVED after. Newly PROVED (18): coded
m_sender, nrzi_sender, stuff_sender, table_sender, stuff_receiver,
manch_skipper; misc_fuzz manch_skipper, nbits_sender, nchars_sender,
nchars_receiver, nrzi_gridder, nrzi_stuffer (29 s), hunt_receiver;
misc_lower leader, three_sender; ps2_host_pre (7 s); spi target_reader
(13 s); dmx512.receiver (377 s; a spurious REFUTED before). The slowest
PROVED: dmx512.receiver 377 s, onewire_device 248 s, misc_paths.watcher
51 s, mdio 29 s; the rest under 30 s.

The rules added, each from its one definition:
- a coded line: each cell is Linecoder.Step over Smt_comb, with the row
  muxed by the coder state from the core's code (Linecoder.row_bits)
  and the data bit chosen by the bit count. The word ends by
  Port_spec.word_last, the bit count steps by Port_spec.gk_next, and a
  fresh coder state comes from Port_spec.coder_fresh. These three are
  now functions in Port_spec.Make, and the cycle machine's step calls
  them too. The state after a word is carried to the next word and
  through a cut (in the mode). `cc -selftest` (in runtest) checks the
  cells against Linecoder.encode: 19 codes x 200 words agree;
- a driven word on a Clock_in line: it changes at the other edge plus
  the a hold; queued behind the word before, it starts at that word's
  cko. A read word on a Clock_in, kept or not and repeating, reads at
  the next sample edges;
- hunting (hs) and resync reads: Port_spec's hunt_from, and the rsy
  re-timing of each read (a + 1 after the one before);
- the path condition sliced to each query's cone of variables. An
  obligation is checked again on the whole path before it refutes
  (CC_SLICE=0 turns slicing off);
- widening thresholds from the program's constants: the immediates and
  the Within deadlines, each ±1, beside the powers of 16 (CC_THR=0
  turns them off). This is what PROVED dmx512.receiver: its Within
  60000 had been widened to 2^14.

REFUTED after (each with the solver's values for the world; replaying a
witness through Core_interp + e2e is not automated yet, open):
- the compiler or library against the semantics (for W5g):
  - misc.long_timer, misc_lower.saturator, misc_lower.wider: At_t with
    T 32800-32808 past now. The library's until_long steps 2^15 from a
    Stamp that is later than now, so T lands outside Window.at_t;
  - spi spi_target, spi_pair spi_target x2, spi.mode1_target,
    ps2.keyboard_device: an abort STOP 8 cycles after now, where
    Window.abort allows 7. core_time's abort lag does not count the
    4-slot grid after an ON wake;
  - coded m_receiver and nrzi_receiver, misc.fb_receiver,
    misc_fuzz.s_receiver, eth_rx x2: a take later than Window.take, or
    an overrun. Under rsy the world can deposit reads a + 1 apart,
    faster than core_time's nominal grid, so the take lag core_time
    derives is not a bound;
- open, possibly cc's own imprecision (the mode's range for an item's
  base is loose): "continues the item before (queued)" on can_node x2,
  pulses.strip, ps2_host, ir_tx, misc_fuzz.s_sender; Within 4 on
  smbus; the Clock_in queued read's next edge on i2s audio_rx and
  misc_lower.target_reader; the word on ir_rx and fb_sender; a PABORT
  where the core waits on dali.controller.

Timeouts (600 s): sent (single yices queries take 11-55 s: linear sums
of the phases, shift-add multiples), wiegand (modes multiplied by the
tracker's `last` state, and every join re-runs the cut; about 490 runs
in 120 s), biss.encoder_master, and now i2c_node x3 and i2s audio_tx.
The last four were UNSUPPORTED before and now get past the driven word
on a Clock_in, into path growth.

UNSUPPORTED after (10): dmx512.transmitter (SFLG); eth_tx x2 (two shapes
at one cut); hdlc rx and tx (a coded word on a Clock_in); jtag,
misc_lower.blinker and pulses.esc_driver (a segment whose run-time length
may be 0); misc_paths.follower (a following segment); odf_sender (a
Put At outside Window.at).

Direction (1), certificates that carry invariants, was measured on the
three images the brief names:
- CC_CUT=all (cut at every blocking statement) loses cfg_ok and the
  time relations at the early cuts. It spuriously refutes uart tx/rx and
  qspi. So cc's own abstraction cannot place cuts freely; the
  invariants have to come from the compiler, which knows them;
- dmx512.receiver needed only the program's constants as thresholds
  (above);
- wiegand and sent are not closed by cc-only changes: wiegand is mode
  multiplication, and sent is solver hardness per query, not the
  number of paths.
A was chosen (the coordinator, 2027-01-01): section 2.3.

### 2.3 r5 W11: invariants in the certificate (A), witness replay

The sweep at dsl-v4 940ba8a plus r5-w11 (132 certificates, R5, burst, 600
s each): 79 PROVED, 25 REFUTED, 8 timeouts, 11 UNSUPPORTED, 9 unchecked.
W5g's 33a3b44 fixed long_timer, saturator and wider; can_fd_node and
can_fd_brs_node now get certificates (a timeout; a second rate pair).
runtest passes at the default environment.

The emission (Core_inv, compile/core): the schedule check runs once more
at the image's slots with one hook (Core_time.observe: every state it
reaches). The certificate then carries, per ISA pc:
- `inv <pc> r<k> lo hi`: a loop counter's values (kv) hulled over the
  states, and a var's home within the var's width where it is live;
- `inv <pc> T lo hi`: T after the check's lnow, where every state has one;
- `dead <pc> mask`: the registers, T and the flags that no path from the
  pc reads before writing.

cc (CC_INV=1): a new mode starts at the hints (a dead slot Free, unless a
term or a home names it; a counter or a home at its range), and a slot
that grows at a join goes straight to the tightest hint holding it.
Still only a widening: every cut is checked covered by its mode, so a
wrong hint costs precision or time, never soundness.

Measured:
- the same 132 verdicts on and off. dmx512.receiver 378 -> 293 s;
  onewire_device 200 -> 451 s (Free slots fork more paths);
- wiegand: joins 26 -> 4 (the registers start at their fixed point),
  but it still times out. The cost is paths per mode: one Pulse mode's
  exploration is 625 runs of about 0.35 s, from the Fault On's race at
  every blocking op, the host's room at each report's two Pushes, and
  the chunked 1.5 M-cycle Within. Hints on slots do not cut paths;
- sent: the slow queries (11-58 s each) are on the path from the start,
  before any cut, so an invariant at a cut cannot reach them. They are
  bit-vector queries over shift-add multiples of the run-time phases,
  with T's grid mod 8;
- a bug found on the way (fixed, always on): a threshold of 2^16 on a
  16-bit slot wrapped to 0 in the cover check, so the join never
  covered the state. wiegand had no fixed point at CC_WIDEN=0 because of
  it. A bound past the slot's width now holds of every value.

So A as hints on the mode's slots does not close the timeouts. What would:
- wiegand, biss, i2c_node, i2s audio_tx: fewer paths per mode. That
  means summarising a race (an armed On against a blocking op: one path
  with the On's slot a range, not one per op), the way chain_summary
  already summarises a long Within;
- sent: times over integers (LIA) for the phase multiples, or a Lin-level
  decision (interval arithmetic over the phases' ranges) before the
  bit-vector solver.

Witness replay (the owner's rule: a REFUTED replays or it is a cc bug):
- CC_WIT=DIR makes cc write each REFUTED's model to
  `<board>.<inst>.cwit` (params, the vars' starting values, the host's
  words, every other symbol);
- `e2e_run cwit:<file>` replays it with Gen's bench. The params take the
  model's values, and the one host channel's words are pushed at the
  model's data cycles (data#k - c#0). A FAIL is REPLAYED.

misc_fuzz.s_sender's "continues the item before (queued)" replays: the
host's third word comes at 656, the ISA's OUT misses the running word's
end, and the RTL raises an underrun that the reference does not. This is
the class core_time's header names: an external event just before a
queued item's end leaves the reference in time and the chip late; the
check does not refuse it. It needs a window decision (a lag for a Put
after an external wait, as Window.take has), not a cc fix.

Every REFUTED replayed (burst, 25 witnesses):
- FAIL, so REPLAYED (4): misc_fuzz.s_sender, misc.fb_sender,
  can.can_node and pulses.esc_driver_bidir. The last two fail near the
  bench's 100000-cycle end, so they still need their plain gen: run to
  tell a replay from the bench;
- PASS, not reproduced (17). Mostly receivers: the bench makes none of
  the model's line world (cells, edges, levels), and its peer sends none
  (0 pin changes on m_receiver, nrzi_receiver, eth_rx, fb_receiver,
  s_receiver, audio_rx, ir_rx, target_reader);
- no verdict (4): a multi-instance board's file name (probe_and_can,
  spi_pair) is not mapped to its registry key yet.

Next for the replay: the model's line world as the bench's drive. Each
cc symbol of the world (a cell's read, an edge's cycle, a level at an
instant) would be logged with its pin and time, so a scenario (.scn:
levels per cycle, the host's calls) can be written from the model.

### 2.4 r5 W11: the 32-bit times wrapped (spurious REFUTEDs), the replay's key

Six REFUTEDs were cc's own bug. Each world delay was bounded (2^28 after
its `from`), but a chain of 16 resync reads, each 2^28 after the one
before, spans 2^32, so the times wrap and the orders the obligations read
are wrong. The witnesses showed it: reads 2^28 apart, and no model with
delays under 2^20. Now every event of a run between two cuts is within
2^29 cycles (9 s) of the run's first time, a world assumption the header
states.

Sweep (burst, 132 certificates; before is 2.3's):

| | before | after |
|---|---|---|
| PROVED | 79 | 85 |
| REFUTED | 25 | 9 |
| timeout | 8 | 14 |
| UNSUPPORTED | 11 | 15 |

- Now PROVED: coded.nrzi_receiver, misc.fb_receiver (203 s),
  misc_fuzz.s_receiver (188 s), misc_lower.target_reader (238 s),
  smbus.smb_target, spi.mode1_target (485 s). Every prior PROVED stays.
  Mutants: 17/18 killed as before (count-spill still times out).
- Now a timeout (were REFUTED through the wrap): can_node x2, i2s
  audio_rx, spi_target x3.
- Now UNSUPPORTED: coded.m_receiver, eth_rx x2, misc_paths.eth_reader
  ("a coded word with no end within N cells": a world whose cells never
  end the word, code violations forever; the cell unroll needs a cut).

Also:
- a REFUTED's witness is the smallest the solver finds with every world
  delay under 2^8 .. 2^20, where there is one;
- cc's queries are cached by term (they are hash-consed, and a run's
  symbols are named the same on every run). On wiegand that is 5400 hits
  in 120 s, but only 12% more runs;
- feasibility queries ask no model (Smt.Solver.check ~model:false);
- the .cwit carries the registry key (`key`), so probe_and_can and
  spi_pair replay.

The 9 REFUTEDs replayed:
- REPLAYED: misc.fb_sender (its plain gen: passes) and misc_fuzz.s_sender
  (its plain gen fails too, later-start latency);
- pulses.esc_driver_bidir: its plain gen fails too (a telemetry pop).
  Not separated from the bench;
- not reproduced: dali.controller, ir_rx, ir_tx, ps2.keyboard_device,
  ps2_host, pulses.strip. Their worlds are line levels and edges, which
  the bench does not drive from the model yet;
- can_node's earlier "replay" was the bench's end: its plain gen fails
  the same way at cycle 100155. It is now a timeout, no witness.

The timeouts' forks: on wiegand, 63% of the forks are at the two report
PUSHes (the host's room against now, the On's slot and T), not at the On
race. One path per room order is the cost; a summary there (room before
the issue / after it, one path each) is the next step.

## 3. The Get's timing: Core.Window.take

Push / Pop block on both sides: the host's room / word cycle is a world
symbol, the ISA's PUSH / POP goes at its first slot at or after it, and
the core's now after it is that op's X. A Get ends, in the core, when
its result is valid; the ISA's IN takes it after the code between, which
the reference runs in zero time. So a deposit in that lag (a host that
stalls the receiver's Push while characters arrive) overran on the ISA
only (REFUTED before W6b).

The semantics has the window: a Get ends anywhere in
`Core.Window.take ?lag ~now = (now, now + lag)` from the cycle it may; a
deposit before the take overruns, so one inside the window may or may
not. The lag is the image's (r5 W6, INT2's late-take item): core_time's
longest IN lag behind the reference's take on any path, at the image's
slot count and grid (Issue_rule), so the tightest true bound; at most
Pkg.take_lag = Pkg.take_ops (16) ops at the slowest grid (8) = 128, the
default for an image with none (unchecked). The compiler's result
carries it (Core_time.result.take, Core_barrel.compiled.take), the
certificate states it (`take N`), and:
- Core_interp: takes at the window's start (CORE_TAKE=late: at its end,
  the image's lag from e2e's compile);
- core_time: every IN held to Pkg.take_lag, from the deposit as timed and
  from lnow with the deposit at any earlier phase; the lag it measures is
  the image's;
- cc: the obligations "the image's take lag within Pkg.take_lag" and "the
  take within <the cert's lag> cycles of the core's" (a cert that states
  less than the code takes is refuted at that IN).

R5 lags: dmx512.receiver 107 (1 slot), i2s audio_rx 116 (1), qspi 43 (1),
mdio 26 (2), swd_host 25 (4), uart rx 20 (1), biss 17 (8), dali.monitor
15, hdlc rx 14, i2c_node 8 (4); every other image 0 (no IN).

CORE_TAKE=late at R5 (the core reference, E2E_CORE=1), against INT2's 27
PASS->FAIL at 128: with the image's lag every one passes but mdio and
CAN. The bench was stricter than the spec on pin timing: the reference
at the late take is one legal run, the chip another, up to the lag
apart, so e2e (E2e_rules.tolerances ~take) widens each core instance's
pins' edge slack by its lag at CORE_TAKE=late (qspi, qspi_errors, m1t:
"interval 33 < 53", Clock_out's may-only-stretch against a late
reference). Two boards were wrong (a Get raced CS's rise On: the result
taken late is lost): spi_target (the last write byte: the Write block
waits on Result before CS's rise, no On) and spi.mode1_target reply_on
(the 2 after the byte: the On disarmed after the Get). Still failing:
mdio (the bench's host stimulus is timed by its own copy: the late copy
is still in the first poll when the second starts; the test says so),
CAN (can_b, can_arbitration x2: can_node is unchecked, so 128 and no
derived lag: open). CC_TAKE_WINDOW and CC_HOST_LATE are deleted.

## 4. Mutants

`bash verif/cert/mutants.sh OUT [name...]`: each patches compile/core
(`FILE:SED`, several per mutant), recompiles its boards (uart by
default; one PROVED image that has the construct for the others, named
as corec names them: registry program.instance) with their
certificates, and runs cc. At R5 (W11): 17 of 18 killed; count-spill
is undecided (cc times out on i2s audio_tx, mutated or not). A board
name corec compiles nothing for is reported NO BOARD. Until W11 such a
name counted as "KILLED (compiler refuses)": the old names qspi, biss,
dmx512, mdio and i2s_slave had stopped matching, so 8 mutants were
bogus kills.

| mutant | image | killed by |
|---|---|---|
| narrow-drop (no mask after a write to a narrow register) | uart | tx: the item's word |
| in-align (IN MSB / LSB swapped) | uart | rx: the pushed word |
| last-flag (last flipped) | uart | both: the item's flags |
| out-count (OUT n + 1 bits) | uart | both: the item's flags |
| od-flip | uart | both: load idle bits |
| idle-high (High idle without idle_lvl) | uart | tx: load idle bits |
| ltu-cc (Ltu / Geu condition codes swapped) | uart | the schedule check (both unchecked: the swapped require lets the port's phase be 0) |
| in-late (150 NOPs before each IN, core_time's take check off) | uart | rx: the image's take lag 158 within Pkg.take_lag 128 (Window.take) |
| drv-flip (DRV Low / High swapped) | qspi.flash_reader | put cs_n: the item's flags |
| level-src (a Level entry read as its fired bit) | misc_fuzz.neg_edger | WAIT on other sources than the core's |
| abort-drop (no PABORT) | misc_fuzz.wait_leader | structure: OUT where the core takes a result |
| cond-clr (the CLR of the next entry) | misc_fuzz.rx1_receiver | abort cond: the CLR of its fired bit |
| on-drop (no ON) | misc_paths.watcher | structure: WAIT on other sources than the core's |
| count-spill (the spill of section 2.1 off) | i2s.audio_tx | undecided: cc times out (600 s) on the image |
| idle-level (a run-time Config's idle DRV Low / High swapped) | glitch.glitcher, spi.spi_controller | DRV 1 after a Config of pulse_out, its idle is 0 |
| at-t-late (At_t's SETT at T + 1) | mdio.mdio_controller | At_t: T is the core's deadline |
| out-late (300 NOPs before each word's OUT, core_time's start check off) | misc_fuzz.chars_sender | put o: continues the item before (queued) |
| coder-din (the coder's row word xor 2) | coded.m_sender, stuff_sender | put tx: the port's configuration |

out-late kills only through a queued word. An item put on an idle port
may start at any time from now + 3 (Core.Window.start: max_int), so a
late start from idle is the schedule check's to bound, not cc's. With
the check off, uart tx and misc_lower.three_sender still PROVE under
this mutant.

Found on the way (fixed in compile/core): a register narrower than 16
bits was not masked after a write (uart tx: a host word >= 256 sent its
high bits); Config's PCFG rule is now one function
(`Port_spec.cfg_write`) shared by the cycle machine and the validator.

## 5. Trusted base

| piece | lines | status |
|---|---|---|
| cc.ml (pairing, modes, obligations, certificate reader) | 2191 | trusted |
| Core_interp (statement rules, Cmd, coder_regs) | 904 | shared with the interpreter |
| Core (semantics, Window) | 342 | the definition |
| Bisa_step / Bisa | 482 / 749 | = RTL by make formal-isa |
| Issue_rule (with Go, the blocked op's slot) | 152 | = RTL by make formal-isa (ISSUE); Go: not yet a proved property |
| Port_spec | 625 | = RTL by make formal (tport_props) |
| Pkg (stages, pipe, accept, take_lag, FIFO depths) | 247 | the package's figures |
| Barrel_image.map_op (pins to ports) | 20 | trusted (the image builder's) |
| Smt_comb + solver | 47 + yices | trusted |

The certificate is not trusted: it proposes homes, windows and the slot
count; a wrong one can only refute. Second definitions: cc's are gone
(X / W from Pkg's stages, the blocked op's slot from Issue_rule.Go, the
IN's readable lag from Port_spec.readable). One left outside cc:
core_time's Issue_rule.Track.wait restarts the grid at the cycle a
blocked op can go (the event at the thread's slot), where the barrel's
rule (Go) is its first slot at or after it; core_time adds the g - 1 for
the take window only (open: moving core_time to Go may change slot
counts).
