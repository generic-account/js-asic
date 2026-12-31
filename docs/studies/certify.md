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
(`FILE:SED`, several per mutant), recompiles its boards (uart; qspi,
biss, i2s_slave, dmx512, mdio for some) with their certificates and runs cc (16/16
killed at R5; ltu-cc by the schedule check):

| mutant | killed by |
|---|---|
| narrow-drop (no mask after a write to a narrow register) | tx: the item's word |
| in-align (IN MSB / LSB swapped) | rx: the pushed word |
| last-flag (last flipped) | both: the item's flags |
| out-count (OUT n + 1 bits) | both: the item's flags |
| od-flip | both: load idle bits |
| idle-high (High idle without idle_lvl) | tx: load idle bits |
| ltu-cc (Ltu / Geu condition codes swapped) | the schedule check (both unchecked: the swapped require lets the port's phase be 0; was cc: the port's configuration, under the registry's assume) |
| in-late (150 NOPs before each IN, core_time's take check off) | rx: the image's take lag 158 within Pkg.take_lag 128 (Window.take) |
| drv-flip (DRV Low / High swapped) | qspi: put cs_n: the item's flags |
| level-src (a Level entry read as its fired bit) | biss: WAIT on other sources than the core's |
| abort-drop (no PABORT) | biss: the core ends with commands the ISA has not made |
| cond-clr (the CLR of the next entry) | i2s: abort cond: the CLR of its fired bit |
| on-drop (no ON) | i2s: structure (OUT where the core takes a result) |
| count-spill (the spill of section 2.1 off) | i2s audio_tx: the item's word |
| idle-level (a run-time Config's idle DRV High as Low) | dmx512 tx: DRV 0 after a Config of dmx_tx, its idle is 1 |
| at-t-late (At_t's SETT at T + 1) | mdio: At_t: T is the core's deadline |

biss and i2s refute unmutated (Window.abort, section 2.1); their
mutants are killed by another obligation, earlier on the path (biss in
0.0-0.7 s against 6 s, i2s in 0.1-2.8 s against 7 s).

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
