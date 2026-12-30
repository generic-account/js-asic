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
  the compiler cannot refuse).

Proof: cuts at the core's blocking statements; a cut's mode is the state
abstracted (registers in their homes, each port's configuration and
items, times as now plus constants and phase multiples, intervals joined
and widened after 3 joins); from every mode every path to the next cut,
forked by the solver; each end must be covered by a mode of its cut (one
validity query), which gives induction with no depth bound. Solver:
yices (`JS_SMT` overrides; z3 hung on one query, bitwuzla slower).

## 2. Results (local, load ~30 on 8 cores)

| instance | result | modes | paths | queries | time |
|---|---|---|---|---|---|
| uart.transmitter | PROVED | 3 | 63 | 1326 | 19-50 s |
| uart.receiver, uart_proxy.receiver | REFUTED (section 3) | | | | 240-590 s |

UNSUPPORTED (never PROVED; `make certify` fails on it), first blocker
per instance (dsl-v4 at INT1 0820f3f, 24 certificates; usb_ls is not
compiled on the default package: nrzi needs the R5 coder bank):

- PABORT / Abort: spi_pair.spi_target #1 #2, wiegand.wiegand_reader;
- timers (ADDT): i2c_pair.i2c_node #1 #2, biss.encoder_master,
  qspi.flash_reader;
- condition entries (cond PCFG): dmx512.receiver, i2s_master.audio_rx /
  audio_tx, i2s_slave.audio_rx / audio_tx;
- no slot count, i.e. an unchecked image (corec's schedule check fails
  at every k; core_barrel's 8-slot fallback runs it unchecked, cc never
  certifies it: At from a
  Stamp it cannot follow, At_t late, an Abort after an overrun):
  dmx512.transmitter, i2s_master.audio_clocks, jtag.jtag_host,
  lin.lin_node, modbus.master, sd.sd_host;
- mdio.mdio_controller (a word that drives and reads), sent (a run-time
  word count), probe_and_can.swd_host (CALL).

## 3. The receiver and the Get's timing (open)

Push / Pop block on both sides: the host's room / word cycle is a world
symbol, the ISA's PUSH / POP goes at its first slot at or after it, and
the core's now after it is that op's X (Core_time's lnow). A Get then
ends, in the core, at the result's valid cycle; the ISA's IN takes it a
few slots later. Core has no window for a take, so a deposit landing in
that lag (a host that stalls the receiver's Push while characters keep
arriving) makes the ISA overrun where the core does not:

    uart.receiver  REFUTED: port rx: an overrun the core has too, in the same cycle

That is a semantics question, not a compiler bug: no implementation
takes in zero cycles. Diagnostics (not the gate):

- `CC_TAKE_WINDOW=L`: a Get takes anywhere in [now, now + L]. uart.receiver REFUTED at L = 16 (the take window), PROVED at L = 24
  (4 modes, 95 paths, 4382 queries, 100 s), 32 and 64; the `in-late`
  mutant REFUTED at L = 64.
- `CC_HOST_LATE=1`: the core's now after a channel op as late as the
  ISA's next write / take: uart.receiver PROVED (4 modes, 77 paths, 3791
  queries, 564 s), but vacuous for the Get's timing (the `in-late`
  mutant, 40 NOPs before each IN, proves).

The fix belongs in `Core.Window` (one definition, with W5b's At margin):
a take window derived from the issue model, then cc reads it.

## 4. Mutants

`bash verif/cert/mutants.sh OUT [name...]`: each patches
compile/core/core_lower.ml, recompiles uart with its certificates and
runs cc (`CC_TAKE_WINDOW=24`, see 3; all 8 killed after r5-w5b):

| mutant | killed by |
|---|---|
| narrow-drop (no mask after a write to a narrow register) | tx: the item's word |
| in-align (IN MSB / LSB swapped) | rx: the pushed word |
| last-flag (last flipped) | both: the item's flags |
| out-count (OUT n + 1 bits) | both: the item's flags |
| od-flip | both: load idle bits |
| idle-high (High idle without idle_lvl) | tx: load idle bits |
| ltu-cc (Ltu / Geu condition codes swapped) | both: the port's configuration |
| in-late (40 NOPs before each IN) | rx: the take within 24 cycles (SURVIVED under `CC_HOST_LATE`) |

Found on the way (fixed in compile/core): a register narrower than 16
bits was not masked after a write (uart tx: a host word >= 256 sent its
high bits); Config's PCFG rule is now one function
(`Port_spec.cfg_write`) shared by the cycle machine and the validator.

## 5. Trusted base

| piece | lines | status |
|---|---|---|
| cc.ml (pairing, modes, obligations, certificate reader) | 1512 | trusted |
| Core_interp (statement rules, Cmd, coder_regs) | 813 | shared with the interpreter |
| Core (semantics, Window) | 289 | the definition |
| Bisa_step / Bisa | 482 / 739 | = RTL by make formal-isa |
| Issue_rule | 95 | = RTL by make formal-isa (ISSUE) |
| Port_spec | 609 | = RTL by make formal (tport_props) |
| Pkg (pipe, sync, accept, FIFO depths) | 178 | the package's figures |
| Smt_comb + solver | 47 + yices | trusted |

The certificate is not trusted: it proposes homes, windows and the slot
count; a wrong one can only refute. Second definitions left in cc: the
ISA's X / W offsets from the issue cycle (`x_of`, `w_of`: pipe - 1,
pipe), the slot-grid rule for a blocked op (`go_at`), and the readable
sync after a deposit, each a line over `Pkg`'s figures.
