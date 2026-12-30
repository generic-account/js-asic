# Certifying compiler: every program that compiles is proved (study, r4-certify)

Goal (owner): every program that compiles is proved correct, functional
and timing, unbounded. The compiler emits a certificate with the program;
a validator checks it; output that does not check is refused. Fuzzing can
then find bugs only in the trusted base.

Status: prototype on the UART board (transmitter and receiver), in
`verif/cert/cv.ml` (`cv DIR [prefix]`), certificates from
`jsc -target barrel-a -cert DIR`. Both instances PROVED, functional and
timing, unbounded (induction over cuts, no path or depth budget). The
compiler mutants in `verif/cert/mutants.sh` are refuted, each with a
counterexample (section 7). Not in the compile path yet, and not yet run
on other boards (section 8).

## 1. What is proved

For one instance (one engine thread, one port), with the certificate's
cut points C (the IR states' ISA addresses plus the entry):

For every cut c in C, every mode m of c (the port's shape at c, below),
every ISA path from c to the next cut, and every IR path from c's state
to the next state:
if the relation R(c, m) holds at the start and both paths are feasible
under the same inputs (host words, line levels at the read cycles, the
character start falls), then:

- the two paths emit the same observable events: per line the same
  number of bit slots, each with the same drive (oe), the same level
  sent, the same name for the level read, and the same cycle, where the
  ISA's cycle is computed from the issue rule and the port contract and
  the IR's is any cycle in the DSL's window for that slot (section 4);
- the same host words are pushed (bit-equal, at the channel width) and
  the same number popped, in order;
- no port fault can happen on the ISA path (an RX result not taken
  before the next character's deposit, an IN with no armed RX word, a
  PCFG on an armed port);
- both reach the same next cut, in a mode m' of it, with R(c', m') true
  at the end.

R(c, m) relates: each live IR variable to its home (register or memory
word, from the certificate's `home` lines, bit-equal at the variable's
width); the port's configuration (a, b) to the line's read point and bit
time; the port's queue (idle, a TX item finishing at `fin`, an RX word
armed to hunt from `x`) to the IR's time (the IR run may end no later
than the ISA's, the IR's next start window opens at the same cycle the
port can start); and a bound on the thread's lag after a re-arm (the
`armf/armc K` modes) that makes the next IN take its result in time.

Since the entry mode holds at reset (the cert's `entry` mode, checked as
a cut with no assumption but the reset state), induction gives: every
execution of the ISA program, of any length, against any host and any
line, is an execution of the IR program that the DSL allows, with the
same events at the same cycles. Functional and timing, unbounded.

Numbers (this machine at load ~40, bitwuzla; GCE numbers in section 9):

| instance | words | cuts | modes | ISA+IR paths | pairs | SMT queries | time |
|---|---|---|---|---|---|---|---|
| uart/transmitter | 17 | 2 | 3 | 7+3 | 7 | 7 | 10-75 s |
| uart/receiver | 28 | 2 | 3 | 13+7 | 37 | 37 | 170-400 s |

The time is noisy (shared host): most queries take < 2 s, a few took up
to 150 s before the named-time abstraction (section 5.3).

## 2. The design as refined

The design brief (per cut pair: loop-free symbolic execution of both
sides, same observable events with times, relation at the end, induction)
is kept. Refinements, each with the reason:

1. **Modes per cut.** A cut is not one relation but a few: at the
   transmitter's loop head the port is idle (first character) or busy
   (a character still going out); at the receiver's it is armed with the
   RX word re-armed at the first start fall (`armf`) or at a later one
   (`armc`). The certificate lists them (`tmode addr port kind K`); the
   validator checks that every end lands in some listed mode (an end
   relation picks the mode by the port's shape). Reason: one relation
   with disjunctions makes every query a case split the solver redoes.
2. **The IR side is a window, not a cycle.** The DSL lets a run take
   "the target's time" (proto.mli); the interpreter picks one schedule
   but the language allows a set. Each timed step's start is an
   existential in a window `[lo, inf)` (a character send starts at or
   after the later of the previous character's end and the word's
   arrival), or exact (a continuing bit). The ISA's cycle is the witness:
   the validator substitutes the ISA's first slot cycle for the IR's
   start variable and checks it is in the window. This makes timing a
   refinement (ISA times are among the allowed ones), not an equality
   with one interpreter schedule.
3. **Time is 32-bit with range facts.** Every time variable is < 2^28,
   so sums of a few bit times (< 2^17 each) do not wrap. Bit times are
   `P = max(min, floor, v)` (the DSL's period clamp); the read point `P/2`.
4. **Unit names.** The port's `a` and `a + b` are named variables
   (`u<p>.a`, `u<p>.bt`), defined from the config registers. Two lemmas
   (`the port's a = the line's read point`, `a + b = the line's bit
   time`) are proved in the same query, and every other obligation is
   rewritten from the IR's bit-time terms to the names. Reason: slot
   cycles are `s + j * bt`; proving `s + j*(a + b) = s + j*P` from
   `a + b = P` is a multiplier-equivalence problem for a bit-blasting
   solver (z3 hung, bitwuzla seconds to minutes). With the names it is
   syntactic.
5. **Named times with abstract first try.** The RX word's last read
   (`Rlast`) is a named variable with its definition kept apart; the
   query is first tried without the definition (sound: a weaker
   hypothesis), then with it if the first try finds a model. The lag
   bound and the over check only need `Rlast` as an atom. This took the
   receiver's worst query from 150 s to < 2 s.
6. **One query per pair.** All obligations of a pair go in one query
   (path conditions of both sides, not (all obligations)); a model names
   the broken ones and prints both event traces with cycles and the
   inputs. `CV_SPLIT=1` checks each obligation alone on its cone of
   influence (diagnosis; a slice's model is re-checked on the whole path
   condition, so it never refutes alone).

## 3. Answers to the four hard parts

### (1) Several threads sharing channels and the host

Not in the prototype (UART's instances are one thread each, one port,
one channel each way). The plan, rely/guarantee per thread:

- Each thread's certificate is checked alone, under a **rely**: the
  other threads touch only their own ports and registers (true by
  construction: the barrel's threads have disjoint register files and
  the compiler assigns ports; the validator checks the port sets are
  disjoint), and shared memory/channels behave per their contract with
  symbolic timing.
- The shared resources are the 1P SRAM, the host channels, and the issue
  slots. Issue slots are not shared state: the slot table fixes each
  thread's slots (the issue rule already takes the slot gap). The 1P
  SRAM wait bound is the data1p contract (formal/: data1p props): an
  access by one thread waits at most W cycles for the others; the rely
  is "each LD/ST completes within W", the ISA side's LD/ST get a
  symbolic delay in [0, W] (an adversarial input, like the line's).
- Channels: per channel one producer and one consumer (the compiler's
  channels are point-to-point); the **guarantee** of the producer is the
  sequence of words with times, which the consumer's rely is exactly
  (a POP returns the next word, at a cycle no earlier than its push).
  The IR side already has this shape (its channel is a queue between
  instances), so the per-thread proofs compose by the usual
  assume-guarantee rule: the rely of each is implied by the others'
  guarantees, with no circularity because the guarantee is about past
  events only (a word is popped after it is pushed).
- The host: pops of host words see adversarial arrival times (the
  prototype does that: a POP from the host blocks until a symbolic
  cycle >= the thread's), pushes assume room (stated assumption; the
  host contract `bhost` says the host drains at least one word per
  N cycles, which would turn it into a lag bound like the RX one).

### (2) Compiler optimisations in the relation

The relation is per cut and is the certificate's, not the validator's
guess, so optimisations that move work across cuts are expressed by
the relation, not by the validator knowing the optimisation:

- **Hoisting across states** (a value computed before the state's cut,
  used after): the certificate's `home` gives the IR expression a
  register holds at the cut, not just a variable (`home r5 = v3 & 0xff`
  or `= params.divisor >> 1`); the validator relates the register to the
  expression. The prototype uses this for the port config (a, b at the
  cut are functions of params), done by the mode's `tcfg`.
- **Packing** (several IR variables in one register, or a variable
  split across words): `home` lines name a bit range
  (`home 44 7:0 v12`); the prototype's reader already takes the bit
  range (`home 44 0 p2`). Relation = bit-slice equality.
- **Dead variables**: a liveness pre-pass on the IR (done) relates only
  variables live at the cut.
- **Code motion inside a segment** (scheduling, the outliner, shared
  else blocks): free, because a segment is compared on its observable
  events, not instruction by instruction.
- **Changing the cut set** (loop unrolling, the outliner merging states):
  the cut set is in the certificate; any set works as long as every
  cycle in the ISA's control-flow graph passes a cut (the validator
  refuses a path of 200 ops without one) and every cut has an IR state.

What stays hard: an optimisation that changes timing across a cut (e.g.
an RX word armed one state early). That is a mode with a time relation,
like `armf/armc`; the compiler must emit it. The prototype's modes are
emitted for the two shapes the compiler uses (TX queue, repeating RX
word); new shapes need a mode kind and its relation in the validator
(trusted-base growth, small, reviewed once).

### (3) The DSL's time semantics, symbolically

The DSL fixes, per timed step, a window, not a cycle:

- a bit of a period line: exact, `s + j*P`, once the run's start `s` is
  chosen; `P = max(min, floor, v)`; the read at `P/2` after the bit's
  start, and a receive hunts from the previous read + 1 (the scan);
- a run's start: `[lo, inf)` where `lo` is the later of the last event
  and the data's availability (a word from the host: its arrival, a
  symbolic input);
- a receive: the start fall is an input, any cycle at or after the scan
  (the prototype: `fall >= x`, with the ISA's re-arm `x` related to the
  IR's scan by the obligation `the port hunts from the IR's scan`);
- tolerances (`~tolerance`, `Within`) would be windows `[t - e, t + e]`
  on the same variable (not used by UART).

The interpreter is one schedule in these windows; the symbolic form
replaces each `now` and each tick loop by a fresh time variable and the
window constraint. Section 3(4) is how to get that from the interpreter
itself.

### (4) Functorising the effectful timed interpreter

`Ir_eval` is already a functor over `Hardcaml.Comb.S` (interp:
`Make (Bits)`, Irsem and cv: `Make (Smt_comb)`), so expressions are
single-source today. The effectful part (`dsl/interp/interp.ml`, 2476
lines: a fiber per instance, `Tick` effects, a pin-history ring, `now`
compared in ~95 places) is not, and cannot be by swapping `Bits`:
its control flow branches on time (`while now < t do tick`).

Plan, keeping the concrete interpreter byte-identical:

1. Abstract the time operations the interpreter uses into a module
   `T` with `now`, `advance_to t`, `wait_until (edge on pin)`,
   `window lo` (start anywhere at or after lo), `before a b`. Concrete
   `T`: today's code (advance = tick loop, window lo = lo, before = the
   comparison). Symbolic `T`: `advance_to` sets `now := t`, `window`
   makes a fresh variable with its constraint, `wait_until` makes a fresh
   edge time (an adversary input), and `before` forks the path (the
   symbolic executor's branch).
2. The pin history ring (edges in the past) becomes, symbolically, the
   list of edge variables with order constraints; the ring's scans
   become existentials over that list.
3. The fiber's effects stay; the symbolic handler collects events
   instead of ticking.
4. Then `cv`'s IR walker (section 5.2) is replaced by
   `Interp.Make (Sym_time)`, and `verif/lib/irsem.ml` is retired (it is a
   second, untimed IR semantics: docs/single-source.md A5).

This is a large edit on a hot file (10 commits in 3 days on dsl-v4);
it should be done when the DSL freezes, behind the e2e and interpreter
tests as the byte-identity check. The prototype did not do it (section
5.2 says what it uses instead).

## 4. Hardware side: what the ISA path's cycles come from

- Instruction semantics: `Bisa_step.Make (Smt_comb)` (hw/src, the one
  definition, proved equal to the RTL by `make formal-isa`): exec at X,
  finish at W, flags, memory.
- Issue cycles: `Barrel_model`'s issue rule (`R.issue`, slot gap,
  `pipe = 4`, `accept = 2`, `sync = 3`) on op offsets from the segment's
  origin; a blocking op restarts the origin on the slot grid at a
  symbolic cycle `T`, `r <= T < r + g`, `T - t0 = 0 mod g`.
- Port: `hw/src/port_spec.ml` (r4-cert2-port's tport_contract, merged into Port_spec in r5 W1), the contract's one
  executable definition, over Comb.S: a TX item written at W starts at
  `max(due, W + accept)` (due: the last read + b), its slots at
  `s + j*(a + b)`, a read `a` after its change; a and b are w-bit counts
  (0 = 2^w, w = 12 on the chip); txr again from the cycle after the
  item left the buffer, `max(W + 1, the head's last pop)`, + 1; an RX
  word re-armed at the last read + 1 deposits at its last read, result
  valid `R + 1`, over at a deposit before the take. tport_props' ghost
  computes its txr, flags, loss and phase lengths through it, and checks
  each event time of the plain timer against it (`timing_*`), so
  make formal proves the RTL against the same functions cv calls.
  The transcription it replaced had two errors: txr from the item's
  start + 1 (the RTL frees the buffer b cycles earlier for a queued
  item: the thread's later issue cycles were not the chip's), and a, b
  as 16-bit values (the port has 12-bit counts: section 9, the uart
  divisor finding).

## 5. The prototype

### 5.1 Pieces

- `compile/barrel_cert.ml`: emits, after the TV certificate's lines, a
  timing part: `slots k`, `tcfg port mode`, `tmode addr port kind K`
  (entry, idle/busy for a TX port, armf/armc K for a port whose machine
  arms a repeating RX word, `K = ops * issue_gap + sync + slot_gap`).
  The TV reader ignores the new lines.
- `verif/cert/cv.ml` (860 lines): the validator; `cv DIR [prefix...]`,
  `cv -mutants CERT` (ISA-level mutants), `CV_TRACE=1`, `CV_SPLIT=1`,
  `JS_SMT=bitwuzla` (default z3; z3 proves the transmitter in 88 s).
- `verif/cert/mutants.sh OUTDIR [name...]`: compiler mutants.

### 5.2 The IR walker (a stand-in)

`cv` walks the IR (machines, states, steps) itself, with `Ir_eval.Make
(Smt_comb)` for expressions and its own transfer rules for the UART
subset (Chars send/receive with parity, stop, `~else_`; Push/Pop;
Assign; Branch; Goto; Fail). This is a second reading of the DSL's
timed semantics, i.e. it is in the trusted base until section 3(4)
replaces it with the interpreter's functor. It is ~250 lines against
the interpreter's 2476 for the subset; the e2e (RTL against the
interpreter) is what ties it to the reference meanwhile.

### 5.3 Prototype subset and assumptions

- one machine per instance, no `~on`, no stop, one port, NRZ period
  lines (Chars), slot gap >= 3 (the issue rule's case);
- the host has room on push (no back-pressure);
- the port is idle at a transaction start and its config is written
  once at the entry (`tcfg`);
- the RX port's mode is es on the fall (`1536`/`1537`).

Outside the subset `cv` says `unsupported: ...` (not PROVED).

## 6. Trusted base

| piece | single-source status |
|---|---|
| `Bisa_step` / `Bisa_sem` (ISA) | one definition, = RTL by make formal-isa |
| issue rule (`Barrel_model`) | one definition (hw/pkg/issue_rule.ml, `separation`), proved against the RTL: make formal-isa task ISSUE (k-induction; cover c_ISSUE). Op facts: Hz's decode (RTL) vs barrel_time.facts (ops) not yet linked |
| port contract (tport section 3) | one definition, `hw/src/port_spec.ml` (was tport_contract.ml); tport_props' ghost uses it and checks the plain timer's event times against it (make formal); cv and isa_exec call it. Barrel-side figures (pipe, sync) stay Barrel_model's (A8) |
| `Ir_eval` (expressions) | one definition (functor) |
| IR side of cv | the interpreter itself, `Interp.Make (Symd)`; the walker is deleted |
| `Symd` (the symbolic domain, verif/cert/symd.ml) | trusted, ~190 lines: terms for values and times, a branch a fork (solver-pruned), the outside world's inputs (wire at a cycle, the cycle of an edge, a host word and its cycle) and run lengths as fresh symbols |
| witnesses (cv) | not trusted: a wrong witness can only refute |
| the outside world (assumed) | host words' cycles below 2^28, a channel's words in order; run lengths below 2^30; to_host room (no slow host yet, section 9.2) |
| obligation generator (cv's pairing) | trusted, ~250 lines |
| certificate reader | trusted, small; a wrong certificate can only refute |
| SMT solver (bitwuzla / z3) | trusted; can cross-check by running both |

What the certificate does not need to be trusted for: it only proposes
cuts, modes and homes; a bad one fails to prove (refused output), never
proves a wrong program.

## 7. Mutants (refuted, with counterexamples)

See section 9 for the table (compiler patches of
`compile/barrel_lower.ml`, the uart board recompiled with its
certificate, cv run).

The brief's "drop a hold" has no UART instance (no hold on a UART
line); its timing analogue here is `drop-clamp` (the divisor is not
clamped to the DSL's bit-time floor) and `read-point` (the RX read at a
quarter bit, not the half).

## 8. Plan to scale

1. **All boards.** Per board, extend the IR walker and the ISA port
   model with the line kinds used (period bits outside Chars, clocked
   lines, NRZI, stuffed, CRC, lanes, open drain/arbitration), each with
   its window rule and its port contract case; modes for each queue
   shape the compiler uses. Rough order by reuse: spi, i2c (clocked +
   open drain), can (stuffed, arbitration), usb (NRZI). Multi-machine
   and `~on` need the rely/guarantee of 3(1) inside one instance
   (machines share a thread: a cut per machine state product, or per
   state with the other machines' homes untouched).
2. **Fuzzer programs.** `make fuzz-dsl` programs go through
   `jsc -cert` then `cv`; a program that compiles must prove; a
   refutation is a compiler bug with a counterexample (or a trusted-base
   bug, which is what fuzzing is then for). Run on GCE (per program
   seconds to minutes, embarrassingly parallel).
3. **Compile path.** `jsc` runs `cv` on each instance before writing
   the image and refuses (exit 2, the counterexample) when it does not
   prove; `unsupported` is a refusal too once all boards are covered.
   Cost: the proof time per build (minutes per board today); cache by
   the certificate's hash.
4. **Retire.** verif/tv (tv.ml, isa_exec.ml) and verif/lib/irsem.ml
   once cv covers their boards: cv's ISA side reuses `Bisa_step` as TV
   does, its cut/home format is TV's (`Cert` is shared), and it adds the
   timing TV does not have. Keep `make prove`'s spec layer (it proves
   other things).

## 9. Results

Proofs (bitwuzla, this host at load ~40; the existing TV still proves
both instances, 0.8 s, untimed):

    PROVED uart/receiver: 2 cuts, 3 modes, 3 segments, 13+7 paths, 37 pairs, 37 SMT, 173 s
    PROVED uart/transmitter: 2 cuts, 3 modes, 3 segments, 7+3 paths, 7 pairs, 7 SMT, 10-76 s

Compiler mutants (`bash verif/cert/mutants.sh OUT`), all killed, each by
a counterexample (first broken obligations, both traces with cycles):

| mutant (compile/barrel_lower.ml) | instance | broken obligation |
|---|---|---|
| keep-revert (e9b65ea reverted: PABORT + new RX item on ~else_) | receiver | at the end: the IR's scan = the port's re-arm (framing error, push 258; the port re-arms late) |
| tx-bit-order (BREV on an LSB line) | transmitter | line slot 4, 5: the level sent (host word 239) |
| rx-bit-order | receiver | channel push 0: the same word |
| tx-parity (odd for even) | transmitter | slot 9 (parity) level |
| rx-parity | receiver | channel push 0: the same word (257 vs byte) |
| tx-stop (stop bit 0) | transmitter | slot 10 (stop) level |
| read-point (a = d >> 2) | both | the port's a = the line's read point |
| drop-clamp (divisor not clamped to the floor) | both | the port's a / a + b = the line's read point / bit time (v < floor) |

Example (tx-bit-order):

    REFUTED from 9 (idle), ISA path to 9, IR path to state 0:
     broken: line 42/43/- slot 4: driven alike; line 42/43/- slot 5: driven alike
     ISA: pop45; tx=0@268435525; tx=1@268485452; tx=1@268535379; tx=1@268585306; tx=0@268635233; tx=1@268685160; ...
     IR:  pop45; start>=1; tx=0@268435525; tx=1@268485452; tx=1@268535379; tx=1@268585306; tx=1@268635233; tx=0@268685160; ...
     inputs: s2.host[45]#0=239 ...

### 9.1 With the proved port contract (r4-cert2-port)

cv's port model is now `Port_spec` (was `Tport_contract`) (section 4). Both uart
instances are **REFUTED**, by a real bug the transcription hid: the
port's a and b are 12-bit counts (0 = 4096), the compiler writes
`a = d >> 1`, `b = d - a` from the 16-bit `baud_divisor` with no tick
select, so a divisor above 8192 (below ~7324 baud at 60 MHz: 4800 baud
is 12500) times every bit wrong on the chip:

    REFUTED from 0 (entry), ISA path to 10, IR path to state 0:
     broken: the port's a + b = the line's bit time
     inputs: s1.v44.0=8193
    REFUTED from 9 (idle), ISA path to 9, IR path to state 0:
     broken: the port's a = the line's read point; the port's a + b = the line's bit time
     ISA: pop45; tx=0@1048606; tx=0@1052327; ...   (a 5956, b 5957 count as 1860, 1861: bit time 3721)
     IR:  pop45; start>=1048544; tx=0@1048606; tx=0@1060519; ...   (bit time 11913)
     inputs: s2.hpush[45]#0=524264 s2.v44.0=11913

With the divisor below 8192 (a diagnostic run with that assumption
added at the cuts, not committed) both PROVE, so nothing else in the
switch to the contract (txr from the buffer's release, the start rule,
the RX re-arm and over) refutes:

    PROVED uart/receiver: 2 cuts, 3 modes, 3 segments, 13+7 paths, 37 pairs, 37 SMT, 88 s
    PROVED uart/transmitter: 2 cuts, 3 modes, 3 segments, 7+3 paths, 7 pairs, 7 SMT, 46 s

The fix is the compiler's or the board's (owner): a tick select chosen
at run time from the divisor, or a `~max` on the divisor (the checker
then rejects a larger one), or an 8192-cycle cap in the DSL's period.

### 9.2 The interpreter as the IR side (r4-cert2)

`Interp.Make (D)`: the interpreter over a domain (values, bits, times,
levels; `D.symbolic` splits only where time passes or the outside world
is read). `Interp` is `Make (Concrete)`: test_interp, test_ext, heldout
and heldout -jitter give the same outputs and the same per-test hashes
of every drive, read, pop and push as before. cv's walker is deleted;
its IR side is `Interp.Make (Symd)`, run from each cut (`segment`).

Findings on the way (each a fault of the old walker, i.e. of having two
definitions):
- the IR's time at a cut is its earliest, not its only: a segment starts
  with a run (a pop that tests its FIFO before the word comes would
  otherwise take the slow path and start the frame a cycle after the
  previous one's release, where the chip starts it back to back);
- a var is compared at a cut only if live there (read before written on
  some IR path from it, or live at the next cut through its value);
- bitwuzla's incremental mode: one pair query took 5 s alone and over
  10 minutes after the prune queries; cv now uses a fresh solver per
  pair query.

With the 16-bit transcription of a / b (before 9.1's merge) uart's
transmitter PROVED (503 s locally, nice'd). With 9.1's contract both
instances refute on the divisor (9.1); with the divisor below 8192
assumed for a diagnostic run, see the hand-back.

Step 1(d), the host FIFOs: not done. The DSL drops a word pushed into a
full to_host FIFO (and flags it), the ISA's PUSH blocks while full: no
finite FIFO model can make both agree for a slow host. The core
(docs/studies/dsl-core.md) defines Push as blocking, which removes the
difference. Today each segment starts with an empty to_host FIFO (the host has drained it: an assumption) and cv checks no push in it is dropped; that is
the stand-in until then.

## 10. Open questions for the owner

1. The IR walker in cv is a second reading of the timed DSL until the
   interpreter is functorised over time (3(4)): accept it in the trusted
   base meanwhile, or functorise first (a large edit on the hottest file)?
2. The port contract is transcribed (as TV's isa_exec does); make
   `tport_props`' ghost the executable definition both read (A6), before
   scaling?
3. The issue rule is trusted, unproved against the RTL (A8): add a
   formal proof (an SBY property on the barrel's issue) as part of this?
4. Host back-pressure: assume room on push (now), or prove it from a
   host drain bound (needs a host contract with a rate)?
5. Refusal in the compile path costs minutes per board per build: OK
   with a cache keyed by the certificate, or a separate `make certify`
   gate first?
