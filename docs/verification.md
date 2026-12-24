# Formal verification: the chain

Goal: a protocol running on the barrel engine does what its standard says,
for all inputs and adversarial lines. That is split into four layers. Each
one is a separate proof with its own tool, and they compose because they
share their interfaces (the ISA semantics, the IR semantics, the bit slot).

```
 standard ── (3a) frame monitors ──┐
                                   │  Irsem: the IR's event semantics
 DSL program (IR) ─────────────────┤  (verif/lib/irsem.ml; one copy)
                                   │
 ISA A program ── (2) translation validation (verif/tv) ──┘
      │
 (1) RTL refines ISA (hw/src/bisa_spec.ml + per-instruction SBY; other job)
      │
 (3b) line lemmas: bit slots <-> waveforms (verif/spec/line_*.ml)
 timing: deadlines per slot (compile/barrel_check.ml, xcheck; separate)
```

`make prove` runs layers 2 and 3. Without dune, use `make prove-hand`
(it builds with `verif/handbuild.py` into `_build/hand`).

## What each layer proves

### (1) RTL refines the ISA (not this job)

`hw/src/bisa_spec.ml` plus per-instruction SBY proofs. The one connection
to the rest is the module signature `Isa_sem.SEM` (verif/tv/isa_sem.ml):
the data semantics (ALU, condition codes, CRC step) that TV uses. Today
the implementation is `Barrel_check_sem`, a symbolic copy of
`compile/barrel_check.ml`'s interpreter. A differential self-test checks
it against that interpreter on every run (19 ops x 400 random operand
sets). When bisa_spec lands, it replaces `Barrel_check_sem` behind the
same signature, and layers 1 and 2 then share one ISA semantics.

### (2) Each compiled program equals its DSL source (verif/tv)

`jsc -target barrel-a -cert DIR` writes a certificate per instance
(compile/barrel_cert.ml; the hook in barrel_lower.ml is two refs). A
certificate holds:

- the program words;
- each transaction's entry address;
- where each DSL var word lives at every block boundary (a register or a
  data-page word);
- the port, channel, pin, watch and CRC tables;
- the block correspondence: the address of each machine state and ~on
  handler;
- the receive split's late INs.

The checker trusts none of it. A wrong home or state address makes a
proof fail; it can't make one pass.

The checker `tv` (verif/tv/tv.ml) cuts both programs at these points: the
transaction entries, the certificate's state addresses and the handlers.
From each cut it explores every ISA path symbolically (isa_exec.ml) and
every IR path (Irsem, stopping at the IR states the certificate names).
It then pairs paths whose decisions agree: each wait's outcome, and
whether a word was available. For each pair it asks the SMT solver
whether some input can satisfy both path conditions and break an
obligation (`sat(pc_isa ∧ pc_ir ∧ phys ∧ ¬obligation)`). The obligation
holds when that is unsat:

- **Steps:** the same sequence of drives, waits (and their outcomes),
  holds, hunts, pops, pushes and stream availability. Pushed values are
  equal in the channel's width.
- **Ports:** per line, the same number of bit slots. In each slot, the
  same output enable, and the same value whenever we drive.
- **Ends:** the same end. On done, every result and every var live at the
  entry is equal. On fail, the same error code. On reaching a state, the
  ISA address is that state's, and every var word live there is equal in
  its home.

Inputs are named by stream and position: rx[line]#k, host[ch]#k,
smp[pin]@run, param#id, and v<id>.<k> for var words at a cut. Both sides
read the same symbol when they read the same input, which is what "for
all inputs" means here. Constants that registers and flags hold at a cut
are found by a Houdini fixpoint: a candidate is kept only if every path
into the cut re-establishes it. Each cut is therefore an inductive
invariant, and the result is not bounded: TV covers the whole program,
every iteration.

Order and content are proven. Timing is not: when a slot or step happens
is the barrel checker's job, a separate check (compile/barrel_check.ml,
xcheck).

### (3a) Each DSL program implements its protocol (verif/spec/frames.ml)

A monitor is written from the standard: an encoder/decoder over tokens.
The tokens are each line's bit slots (what we drive, what we read), our
pin drives, waits, pin samples, host words popped and pushed, and how
the path ended. Monitors use only `Frame_kit` and `Smt`; they never use
compiler or DSL code. The DSL program runs under Irsem with every input
symbolic. The adversary owns:

- every bit read from the line, which covers bit flips, a NACK, lost
  arbitration and a corrupted stop bit or parity;
- every host word, and whether one is there;
- every wait's timeout, which covers clock stretching past its limit and
  a stuck bus;
- every ~on cut at any timed point, which covers CS rising mid-byte.

Each claim must hold on every path. The solver checks `pc ∧ assume ∧
¬claim` is unsat. Each monitor also runs once with one deliberate error
(odd parity, error codes swapped, LSB first, ACK high), and that run must
be refuted. This "teeth" check shows the claims aren't vacuous.

| subject | claims | bound | paths / SMT / time |
|---|---|---|---|
| uart/transmitter | every popped byte goes out as 0, d0..d7, even parity, 1, back to back, driven; nothing else | 2 characters | 1 / 0 / <0.01 s |
| uart/receiver | each 11 bits read give one rx_data word: 0@byte if parity and stop are good, 1@1 on parity error, 1@2 on framing error (framing first); never drives | 2 characters, all 2^22 waveforms | 9 / 9 / 0.03 s |
| spi_pair/spi_target | no bit before CS falls. Command byte: MISO released. Write: one (cmd, byte) word per whole data byte, none for a partial byte, MISO released. Read: one host word per data byte begun (at most one ahead), driven MSB first, 0s on underrun; no writes | 3 messages, CS rises at any timed point | 79 / 163 / 0.09 s |
| spi_ctrl/spi_controller | CS low before the first bit and high after the last; 8 bits MSB first = the popped word; the pushed word = MISO's byte | the transaction | 1 / 0 / <0.01 s |
| i2c_pair/i2c_node read_register | Done: exactly S, dev+W, A, reg, A, Sr, dev+R, A, 8 bits released, NACK, P, with all ACKs low and `value` = the bits read. Nack: the last byte's ACK read high, then STOP. Arbitration_lost: a released bit read low, a monitored mismatch, SDA low before Sr, or SDA stuck at STOP. Bus_busy: nothing on the bus. Stretch_timeout: SCL held low. Target role entered only after a loss in an address byte. Always: whole 9-bit transfers, and **never pull SDA low after losing within a byte** | the transaction; the target role up to its first state | 18 / 23 / 0.4 s |

Depth: `JS_FRAMES_DEPTH=n` gives n messages per path (the default is 2,
which is what `make prove` runs).

| depth | uart rx | spi target |
|---|---|---|
| 4 | 81 paths, 0.18 s | 5 bytes: 299 paths, 0.26 s |
| 8 | 6561 paths (all 2^88 waveforms by class), 67 s | 9 bytes: 4411 paths, 7.6 s |

Bounds and the induction they leave open: a path ends at a machine state
entry once it has its messages (2–3 host words) or after an ~on cut. The
state entered there is the machine's start state, and every var the
state reads is written before it is read. For the UART and SPI machines
this makes one bounded run an induction step. That argument is checked
by inspection, not mechanically. A follow-up would assert it by
comparing the live vars at the stop point with the cut invariant TV
already computes.

The advisory claim (`frames advisory`): the UART receiver rejects a
false start (a start bit read 1). It is **refuted**: the DSL's `chars`
waits for the fall and never checks the start bit at mid-bit. A glitch
longer than the pin filter but shorter than half a bit therefore gives a
character. 16550-class UARTs do check it. This is a DSL feature
question; it doesn't break 8E1 as a standard.

### (3b) Line lemmas: slots vs waveforms (verif/spec/line_*.ml)

See the section below. Here a "bit slot" is what the port shifts. The
claim is that under the adversarial line model each slot's rx is the
bit the standard's receiver would sample, and each slot's tx makes the
waveform the standard's receiver accepts. Covered: glitches below the
filter width, jitter and drift within tolerance, clock stretching, and
arbitration.

### (4) Composition

For a protocol P on the barrel chip:

1. Layer 1: the chip runs the ISA A program as Isa_sem/Isa_exec say. This
   holds when bisa_spec equals the `SEM` implementation, which the
   self-test checks against barrel_check today.
2. Layer 2: every ISA trace over the named inputs equals an Irsem trace
   of the DSL program over the same inputs: same steps, same slots, same
   host words, same end.
3. Layer 3a: every Irsem trace of the DSL program satisfies P's monitor.
4. Layer 3b: on a line within the adversary's tolerances, the waveform
   seen and made by each slot sequence is the one P's standard decodes
   to those bits.
5. Timing: every slot and step meets its deadline (barrel_check).
   Without this, a slot may be late, and 3b's premise fails.

Therefore every behaviour of the chip on such a line satisfies P's
monitor. The interfaces each pair of layers shares, and the check behind
each:

| interface | shared object | check |
|---|---|---|
| 1↔2 | `Isa_sem.SEM`, plus the port/channel model in isa_exec.ml (bisa.ml sections 1–3) | selftest vs barrel_check; port model by review |
| 2↔3a | Irsem, one implementation; TV and spec both call it | by construction |
| 3a↔3b | the bit slot: one per port shift, rx = the sample, oe/tx = the drive | line lemmas state it in these terms |
| 2↔timing | ISA program and certificate addresses | xcheck (barrel_check vs compiler bound) |

## Assumptions (all of them; each is a place a proof can be wrong)

IR semantics (Irsem, where the DSL leaves room):

- An item's ~else_ (expect, chars, stuffing, monitored) runs at the end
  of the item. Only arbitration acts at the bit.
- One run of steps sees a pin once: between two timed events, all
  samples of one pin are one value.
- A stream underrun sends 0s, as the host-FIFO rule says.
- ~on cuts happen at timed events only: slots, waits, holds, pops.

ISA port model (isa_exec.ml):

- An OUT's bits are slots in wire order. An IN takes the oldest captured
  (cap) bits, or the next bits on the line in a receive.
- In a receive, an OUT's bits are pending until a non-late IN, a WAIT, a
  drain or the end. A late IN (certificate `late`) reads the bits
  received before the pending ones.
- A port event (lost ∨ bit error) can fire an armed ~on only where the
  thread can see it: an IN, a WAIT or PCFG 7 on that port. The handler
  runs before that op.
- **PCFG p, 7 (the "drain" after arbitration) is assumed to mean: drop
  the captured bits nobody read.** Neither bisa.ml nor tport.ml defines a
  CFG field 7: barrel.ml passes aux[1:0] = 3, which is undefined. The
  arbitration lowering needs this meaning, because its won path never
  reads the frame's captured bits. Without it, the following ACK's IN
  reads the address's first bit. **The ISA should define it.**
- Line physics, applied to both sides of every TV pair: a line whose tx
  and rx are the same pin reads its own level when push-pull, and low
  when it pulls low open-drain (wired-AND).
- TIME, TSMP, LDX and PSTAT are not modelled (see stubs).

Spec layer:

- I2C SDA/SCL are wired-AND: our pull-down reads low.
- START/STOP are decoded from our drives with SCL released. Another
  controller's START during ours is not modelled.

## Results (this run)

Layer 2 (tv), certificates from `jsc -target barrel-a -cert`:

| instance | result | cuts | ISA+IR paths | pairs | SMT | time |
|---|---|---|---|---|---|---|
| uart/transmitter | PROVED | 2 | 2+2 | 2 | 0 | <0.01 s |
| uart/receiver | PROVED | 3 | 9+9 | 27 | 21 | 0.05 s |
| spi_ctrl/spi_controller | REFUTED (bug 1) | 1 | 1+1 | 0 | 1 | 0.01 s |
| spi_pair/spi_target#1,#2 | REFUTED (bug 2) | 8 | 14+14 | 13 | 11 | 0.03 s |
| i2c_pair/i2c_node#1,#2 | REFUTED (bug 3) | 71 | 163+166 | 121 | 102 | 0.5 s |

The isa_sem self-test PROVED each run (0.3 s). For the run over every
board, see "All boards" below.

Layer 3a (frames): all five subjects above, plus their teeth checks.
Everything is PROVED except i2c read_register's "never pull SDA low
after losing" claim (bug 4) and the advisory false-start claim.

### Bugs found

1. **Compiler** (barrel_lower, `field ~into` in a send): the OUT has no
   cap flag (cap = arb ∨ ¬oe), but the read-back IN expects the captured
   bits. The IN blocks for ever. Seen in spi_ctrl's
   `send spi [field out_byte ~into:in_byte]`. TV: "the ISA blocks for
   ever: IN p0, 8: a send's port has 0 captured bits".
2. **Compiler** (barrel_lower `stream`): for a channel at most 8 bits
   wide, `pair` mode rounds the word count up to pairs: iters = (n+1)/2,
   with 16 bits per pass. A stream of one word (the default, no
   ~words/~until) therefore pops 2 host bytes and sends 16 bits. In
   spi_target, each Read state takes two host bytes per byte slot, and a
   CS rise after one byte loses a host byte. The same applies to
   i2c_node's Reading. TV: "steps differ: ISA pop, pop / IR pop".
3. **Compiler** (barrel_lower `Monitored`): the lowering emits ON, then
   OUT mon, then OFF, with nothing in between that waits for the bits.
   OFF disarms the handler before the port has shifted anything, so the
   monitored ~else_ can never fire. In i2c, the register byte's bit
   error is ignored, the ACK is read and the transaction goes on. The
   arbitration lowering has a drain before its OFF; the monitored one
   needs one too. TV: the IR fails Arbitration_lost where the ISA reads
   the ACK. The same bug hits dali/controller: its forward frame's
   collision detection (`monitored ~else_:[goto Collision]`) never fires.
   TV: "ISA reaches 84, IR state Collision".
4. **DSL program** (dsl/examples/i2c.ml, read_register): the register
   byte is `monitored`, not `arbitration`. After a bit we released reads
   low (another controller writing a different register of the same
   device), we keep driving the rest of the byte and pull SDA low, which
   corrupts the winner's byte. UM10204 3.1.8 says a controller that
   loses switches its output off. Fix: `arbitration ~won` for the
   register byte too, or a monitored that releases at the bit.
5. **ISA gap**: PCFG field 7 is undefined (see Assumptions).

Not bugs: the UART false start (advisory, above).

### All boards (TV coverage survey)

`.hub/tmp/tvall.sh` runs TV on every certificate jsc writes. Per
instance, the result is one of:

- PROVED;
- REFUTED, with the first counterexample;
- STUB: some paths use what TV does not model yet, so those paths are
  unchecked (the report lists which);
- timeout.

ALLBOARDS_TABLE

## Known TV incompleteness (false alarms; a refutation is not always a bug)

- **Relational invariants.** Houdini only finds constants. If the
  compiler keeps a var in the register that holds a param it always
  equals, a cut doesn't know var = param. i2s_master/audio_clocks:
  `clk_tdm := tdm` shares r6 with `tdm`, so a cut gives "values differ".
  Fix: add var=param and var=var equality candidates to the Houdini
  fixpoint.
- **Wide words popped in pieces.** The ISA pops a >16-bit word's second
  entry later, with its own availability test. The IR pops the word at
  once (i2s audio_tx). This needs the assumption that the host FIFO holds
  whole words, or a TV normalisation that merges the entries.
- **Path explosion.** can_fd, dmx512 tx, eth tx and hdlc time out at 40 s
  per instance. TV explores all ISA paths of a block, and these have
  many branches per bit. Fix: merge paths at join points, or use
  smaller cuts (the certificate can name more block boundaries).

## Stubs: what is not modelled yet

- IR: pulse lines, `wait ~elapsed`, streams with ~until/~count/~into,
  run-time field widths.
- ISA: TIME, TSMP, LDX (data tables), PSTAT, PUSH of a pair, WAIT on two
  sources.
- A path that uses any of these reports STUB with the list. The rest of
  the instance is still checked.
- TV ~on cuts: TV cuts at handler addresses, but on the IR side ~on
  firing is not explored (`oracle.cuts = false`). An ~on taken at an
  arbitrary point is checked by the spec layer only.
- Layer 1 is the other job's; TV's `SEM` is barrel_check's semantics
  until bisa_spec replaces it.
- CAN: no frame monitor yet (follow-up).

## How to add a protocol monitor

1. Write the program (dsl/examples, dsl/fanout, or verif/protocols for a
   board only the proofs use; verif/protocols/verif_boards.ml lists
   those).
2. Add a subject to `Frames.subjects`: board, instance, transaction, the
   bound in words, fuel, whether ~on cuts are explored, and after how
   many host words a path ends at a state entry.
3. Write the monitor in frames.ml from the standard, not from the DSL
   program. It is a function `path -> (claim name, 1-bit term) list`
   over `Frame_kit` tokens: `bits_of line`, `pops ch`, `pushes ch`,
   `Drv`, `Waited`, `Sampled`, `p.ending`, `param`, `var`. Claims about
   lengths are OCaml booleans (`S.of_bool`); claims about values are
   terms. Put assumptions about physics in `~assume`.
4. Make one deliberate error in the monitor under `!mutant`, so the
   teeth check has something to refute.
5. Add it to `Frames.all`. To see what the program does, use
   `frames -dump NAME`, which prints every path's tokens.
6. Get TV on the same board: it needs no per-protocol work. Add the
   board to `PROVE_BOARDS` in the Makefile, or use `tv -gen` for
   verif/protocols boards.

New ops and constructs go in as follows. A new ISA op is a case in
`Isa_exec.step`, with data ops in `Isa_sem`. A new IR node or item is a
case in Irsem's `step`/`item`, which both layers then use. A new
certificate fact is a line in `Barrel_cert.write` and a field in
`Cert.t`. A new obligation is a conjunct in `Tv.run_instance`'s `obl`.

## Running

```
make prove                      # dune; PROVE_BOARDS=..., JS_SMT=z3|bitwuzla|cvc5|yices|boolector
make prove-hand                 # same, built by verif/handbuild.py
tv [-v] CERT_DIR [BOARD.INSTANCE ...]   # layer 2
tv -gen DIR [BOARD ...]         # certificates for verif/protocols boards
tv -dis FILE.cert               # disassemble a certificate
spec [frames] [lines]           # layer 3
frames [-dump NAME] [NAME ...] [advisory]
JS_LINES=uart,spi spec lines    # a subset of the line lemmas
```

Solvers: z3 is the default. bitwuzla, cvc5, yices-smt2 and boolector
also work through the same incremental pipe (verif/lib/smt.ml), from
~/.local/opt/oss-cad-suite/bin.

LINES_SECTION
