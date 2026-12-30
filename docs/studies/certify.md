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
  each other; a board's `assume` bounds (`Registry`, e.g. uart's
  `baud_divisor <= 8192`: the port's 12-bit counts; a run-time parameter
  the compiler cannot refuse; qspi's `dummy` in 1..16: one word); a
  param within its width (the host's contract, Core.Host: the image does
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

## 2. Results (local, CHIP_PKG=C and R5, dsl-v4 + r5-w6b)

| instance | C | R5 | first blocker / figures |
|---|---|---|---|
| uart.transmitter | PROVED | PROVED | 3 modes, 63 paths, 10-15 s |
| uart.receiver, uart_proxy.receiver | PROVED | PROVED | 4 modes, 95 paths, 50-120 s (Window.take, section 3) |
| qspi.flash_reader | PROVED | PROVED | 6 modes, 56 paths, 11-17 s (timers, channel-room wait, DRV, run-time count, readback / mon, lanes) |
| mdio.mdio_controller | REFUTED (cc) | REFUTED (cc) | an ISA register (r0, the frame word from the params) kept across the At_t wait: the mode abstraction drops it (cc's limit, not a compiler bug) |
| biss.encoder_master, i2c_pair.i2c_node #1 #2 | UNSUPPORTED | | a Wait on a condition entry (Level / Fired: Cond_spec not yet in cc) |
| dmx512.receiver, i2s_* audio_rx / audio_tx, usb_ls (R5) | UNSUPPORTED | | cond PCFG (Cond_spec) |
| spi_pair.spi_target #1 #2, wiegand | UNSUPPORTED | | PABORT / Abort (Window.abort) |
| sent.sent_transmitter | UNSUPPORTED | | LDX (a table) |
| probe_and_can.swd_host | UNSUPPORTED | | CALL |
| dmx512.transmitter, i2s_master.audio_clocks, jtag, lin, modbus, sd | UNSUPPORTED | | no slot count: an unchecked image (W5c), never certified |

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

The semantics now has the window (one figure, Pkg.take_lag): a Get ends
anywhere in `Core.Window.take ~now = (now, now + take_lag)` from the
cycle it may; a deposit before the take overruns, so one inside the
window may or may not. take_lag = Pkg.take_ops (16) ops at the slowest
grid (8 cycles) = 128. Read by:
- Core_interp: takes at the window's start (CORE_TAKE=late: at its end);
- core_time: every IN held to it, from the deposit as timed and from
  lnow with the deposit at any earlier phase (the event lnow is from may
  come at any phase); at take_lag = 128 no slot count changes at C or R5
  (the certificates are byte-identical);
- cc: the obligation "the take within 128 cycles of the core's".

The figure is an owner decision (open): the longest such lag of the
ported boards at their slot counts is 107 (dmx512.receiver at 1 slot;
i2s audio_rx 100 at 1, usb_ls 90 at 4, spi_target 59 at 1, biss 43 at 2,
uart rx 20 at 1). A tighter window costs slots: at 64, i2s audio_rx and
dmx512.receiver go 1 -> 2 slots and usb_ls 4 -> 8 (R5); at 24, also
spi_target 1 -> 4, biss 2 -> 8, and dmx512.receiver is refused (34 at 8).
CC_TAKE_WINDOW and CC_HOST_LATE (the diagnostics) are deleted.

## 4. Mutants

`bash verif/cert/mutants.sh OUT [name...]`: each patches compile/core
(`FILE:SED`, several per mutant), recompiles its boards (uart; qspi for
drv-flip) with their certificates and runs cc (9/9 killed at C):

| mutant | killed by |
|---|---|
| narrow-drop (no mask after a write to a narrow register) | tx: the item's word |
| in-align (IN MSB / LSB swapped) | rx: the pushed word |
| last-flag (last flipped) | both: the item's flags |
| out-count (OUT n + 1 bits) | both: the item's flags |
| od-flip | both: load idle bits |
| idle-high (High idle without idle_lvl) | tx: load idle bits |
| ltu-cc (Ltu / Geu condition codes swapped) | both: the port's configuration |
| in-late (150 NOPs before each IN, core_time's take check off) | rx: the take within 128 cycles (Window.take) |
| drv-flip (DRV Low / High swapped) | qspi: put cs_n: the item's flags |

Found on the way (fixed in compile/core): a register narrower than 16
bits was not masked after a write (uart tx: a host word >= 256 sent its
high bits); Config's PCFG rule is now one function
(`Port_spec.cfg_write`) shared by the cycle machine and the validator.

## 5. Trusted base

| piece | lines | status |
|---|---|---|
| cc.ml (pairing, modes, obligations, certificate reader) | 1725 | trusted |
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
