# Formal verification: the chain

Goal: a protocol running on the barrel engine does what its standard says,
for all inputs and adversarial lines. That is split into four layers. Each
one is a separate proof with its own tool, and they compose because they
share their interfaces (the ISA semantics, the core's thread rules, the
port spec).

The chain is the core's: "The chain on the core" below. `make certify`
runs layer 2 (cc over corec's certificates, verif/cert/cc.ml), `make
prove` layer 3 (3a: Core_frames; 3b: the line lemmas; verif/spec).

**History:** the old DSL's chain (the diagram below and the sections from
"What each layer proves" on) was removed at W10c (2a9cbf0): TV
(verif/tv, tvgate.sh, tvall.sh) is replaced by cc (`make certify`); the
old timing check (the checker's deadlines against the compiler's,
xcheck) by core_time's schedule check (compile/core/core_time.ml) and
cc's Window obligations; Irsem by Core_interp.Make; packages default, A,
A8, B, B8 and C by R5 alone. Those sections stay as the record, numbers
included.

The old chain:

```
 standard ── (3a) frame monitors ──┐
                                   │  Irsem: the IR's event semantics
 DSL program (IR) ─────────────────┤  (verif/lib/irsem.ml; one copy)
                                   │
 ISA A program ── (2) translation validation (verif/tv) ──┘
      │
 (1) RTL refines ISA (hw/src/bisa_step.ml + per-instruction SBY: make formal-isa)
      │
 (3b) line lemmas: bit slots <-> waveforms (verif/spec/line_*.ml)
 timing: deadlines per slot (compile/barrel_check.ml, xcheck; separate)
```

## The chain on the core (r5 W10b)

The owner's rule: every guarantee of the old DSL's chain (below, from
"What each layer proves") carries over to the core before the old DSL
is deleted (W10c). This section is the core's chain and the inventory of
what has carried over. The old DSL was deleted at W10c (2a9cbf0); the
old sections stay as the record.

```
 standard ── (3a) frame monitors (frames.ml, unchanged) ──┐
                                                          │ Core_interp.Make: the core's
 core program (dsl/core: Core.process) ───────────────────┤ thread rules, one copy
                                                          │ (3a: Core_frames' untimed domain;
 ISA A image (corec) ── (2) cc: core vs ISA, timed ───────┘  cc: Dsym)
      │                         │
 (1) RTL refines ISA            └─ Core.Window: the core's timing freedom (cc's obligations)
      │
 Port_spec (the port's cycle machine) ── tport (Port_spec <- RTL: test/props)
      │
 (3b) line lemmas on Port_spec: the port's bits <-> waveforms (line_core.ml)
 gates <- RTL: eqy (unchanged)
 chip miter: the chip running a core image against monitor + adversary (verif/e2e_hw)
```

### Composition on the core

For a protocol P whose board instance has a core version:

1. Layer 1: the barrel runs each ISA A instruction as Bisa_step says
   (unchanged: the ISA and RTL are the same; `make formal-isa PKG=R5`
   is to be run, the proofs exist for default, B and C).
2. Layer 2 (cc, verif/cert, docs/studies/certify.md): every ISA trace of
   the corec image is a trace of the core program under Core_interp's
   rules, with each port command and take inside the core's
   `Core.Window` of the core's time (functional + timing, unbounded).
   This replaces TV *and* the timing check (barrel_check / xcheck).
3. Layer 3a (Core_frames): every Core_interp trace of the core program,
   every input symbolic, satisfies P's monitor. The monitors are
   frames.ml's, unchanged (Frame_tok: the tokens and the checker, split
   out of Frame_kit; Frame_kit and its Irsem runner were removed at W10c).
4. Layer 3b (Line_core): Port_spec, configured as Core_interp's
   `configure` does (Core_interp.port_params, idle_pin: one definition)
   and fed the program's items (Core_interp.Cmd.item), makes and reads
   the waveforms the positional samplers (Line_kit) describe; the old
   positional lemmas (line_uart.ml) then hold for the core's port at its
   own sample point.
5. Port_spec <- RTL: tport refines Port_spec (the port props; unchanged).
6. Gates: eqy (unchanged).

The chip miter (verif/e2e_hw) checks the composition end to end for a
few scenarios, bounded: the chip (RTL) running the corec image, set up
by the host sequence, against a protocol monitor and an adversary.

| interface | shared object | check |
|---|---|---|
| 1↔2 | Bisa_step / Bisa_sem | by construction (cc runs Bisa_step over Smt_comb) |
| 2↔3a | Core_interp.Make (the thread rules), Core_interp.Cmd (the bus words) | by construction: cc and Core_frames instantiate the same functor |
| 3a↔3b | a port's bits in wire order (Cmd.item / Cmd.result) | Line_core feeds Port_spec Cmd.item's words and reads Cmd.result's value |
| 2↔3b | Core.Window (when a command lands) and Port_spec.Times | cc proves the ISA inside the window; Line_core's T is Window.start_lat |
| 1↔gates | the RTL Verilog | eqy |

### Inventory: old guarantee -> core counterpart

Status at W10b, before the removal. Since then the 3a "to port" rows are
ported except can_tx's arbitration stuff bits (docs/old-dsl-removal.md
section 3), and the old column's checks were removed at W10c.

Status: **covered** (the core check exists and passes), **ported**
(this work: the check restated on the core, passing, with teeth),
**to port** (the gap, with what it needs), **n/a** (with why).

| layer | old guarantee (per protocol) | core counterpart | status |
|---|---|---|---|
| 1 | RTL refines ISA, every class, packages default/B/C (formal-isa) | the same (ISA, RTL unchanged) | covered; PKG=R5 run: to do (GCE, ~1.5 h task time) |
| 2 | TV: 31 PROVED of 48 instances (uart tx/rx, spi_ctrl, spi_target, i2c_node, ... survey) | cc (timed, unbounded) | covered: uart tx/rx, uart_proxy rx, qspi flash_reader, mdio (PROVED, C and R5). To port (W6c, cc): dmx512 rx, i2s tx (Window.abort, owner), biss (REFUTED); dmx512 tx (SFLG), i2s rx (Clock_in), i2c_node (arb), usb_ls (coded), sent (LDX), swd (CALL) UNSUPPORTED; wiegand timeout; spi_pair.spi_target UNSUPPORTED (a clocked read's timing; it compiles on the core now) |
| timing | barrel_check + xcheck: every slot in its deadline | core_time's schedule check + cc's Window obligations | covered where cc PROVED |
| 3a | uart/transmitter | Core_frames uart_tx (Uart.transmitter) | ported: PROVED, teeth killed |
| 3a | uart/receiver | uart_rx (Uart.receiver) | ported: PROVED, teeth killed |
| 3a | spi_pair/spi_target | spi_target (Spi.target; MISO/MOSI ports zipped) | ported: PROVED, teeth killed |
| 3a | spi_ctrl/spi_controller | none: the proof-only board verif/protocols/spi_ctrl has no core version; the core Spi.controller takes params / results, not the monitor's pops | to port: a monitor variant for Spi.controller's interface (or a core version of the proof board) |
| 3a | i2c_pair/i2c_node read_register (controller) | none | to port: START / STOP are orders of SDA vs SCL edges on two ports; the untimed abstraction does not order two ports' drives. Needs Port_spec time in the token producer (or one-port SDA/SCL) |
| 3a | i2c_pair/i2c_node target | i2c_target (I2c.node "target") | ported: PROVED, teeth killed |
| 3a | probe_and_can can_node receiver, receiver ext, transmitter, transmitter ext DLC 9, arbitration (5 subjects) | none | to port: the core's CAN puts stuffing in the coder (Linecoder: a coded line), so the token producer must run the coder's cells (Linecoder rows) to make line bits; the frames over fixed inputs then carry over |
| 3a | onewire command, search_first | none | to port: write slots are Seg lengths (a pulse), the monitor wants bits: a decode of Seg (t0/t1 lengths) to a slot |
| 3a | qspi fast_read_quad | qspi_read (Qspi.flash_reader; lanes) | ported: PROVED, teeth killed |
| 3a | qspi wait_ready | qspi_poll | ported: PROVED, teeth killed |
| 3a | dmx512/transmitter | dmx_tx | ported: PROVED, teeth killed |
| 3a | dmx512/receiver | none | to port: the BREAK is an On plus software counting of ~1000 ticks per path: past the fuel; needs a loop cut (a count invariant) in Core_frames |
| 3a | advisory: uart false start (refuted) | the core receiver (start_on fall, no mid-bit check) | n/a: same finding, a program feature question, not a guarantee |
| 3b | uart/rx, rxlim (+teeth) at p=16, the DSL's read point | core/rx16: Port_spec's result = the positional reads at the port's sample point, found by search: s=8 (bridge at +/-4%, past the limit, so one s holds), teeth s=7 and s=9 refuted; then Line_uart.rx and rx_limit at s=8: +/-2.8%, teeth at 2.9% (the old figures) | ported: PROVED, 180 s |
| 3b | uart/tx, txlim, txbmc (ideal waveform premise) | core/tx16: Port_spec's pin = ideal 8E1 from T = Window.start_lat, 2 chars back to back, teeth at T+1; Line_uart.tx / tx_limit apply as stated (their premise) | ported: PROVED, 0.2 s |
| 3b | uart/rx64, rxlim64, tx64 (p=64) | core/rx64 (bridge at +/-6%: s=32 = p/2, teeth s=31, s=33; rx and rx_limit at s=32: +/-4.1%, teeth 4.2%) and core/tx64 (T=3, teeth T=4) | ported: PROVED (rx64 ~17 min: the bridge 468 s, run twice with the search) |
| 3b | uart/rxbmc, cyc | positional / per-cycle samplers at s = p/2: the core's sample point (core/rx16) | covered (no DSL in them) |
| 3b | uart/g1..g6 (glitches, maj3/maj5 pad filters), cyc, at the DSL's read point p/2 = 8 | the core's sample point is the same s=8 (core/rx16), so these positional lemmas hold for the core's port as they stand | covered (by core/rx16's bridge) |
| chip | e2e_hw scenarios on the old jsc image: uart_tx_p16_n2, uart_rx x5, spi_target x3 (BOUNDED / PASS), each with its mutant (one expected bit flipped: FAIL) | the same scenarios on the corec image (gen.ml `image`: Core_barrel, chip package R5; E2E_HW_OLD=1 for the old) | ported: all 9 scenarios on the core image at R5, no assertion fails in any bound reached; uart rx mutants killed by bmc3, uart_tx's in sim; spi mutants not yet reached (results below) |
| gates | eqy per block and top | unchanged | covered |

Mutants (teeth). 3a: each core subject also runs with its monitor's
deliberate error (Frames.mutant: odd parity, LSB first, ACK high, ...),
which must be refuted (14/14: 7 claims, 7 teeth). 3b: the bridge
refuted one cycle either side of the sample point and one cycle late
on tx. Chip: `gen -mutant` flips an expected bit, its bmc3 must FAIL.
cc's own mutants: docs/studies/certify.md section 4 (16/16).

### Chip miter on the core image (R5): results

`burst sweep` on Colab high-mem (2 workers x 3 tasks, bmc3 on the miter
and on its mutant at once, 5400 s each; Colab is ~2x slower a frame than
the GCE c2d of the old rows in verif/e2e_hw/README.md), dsl-v4 ebe9805 +
r5-w10b. The setup is longer on the core image (10.2k cycles uart, 13.3k
spi, against 6.5-8.6k): the solver starts at the board's cycle 0 either
way.

| scenario | miter (bmc3) | mutant (bmc3) | smoke (sim) |
|---|---|---|---|
| uart_tx_p16_n2 | BOUNDED 211 (5400 s) | not reached (209 frames; the mutant's first bad bit is at cycle 213 in sim) | holds; mutant fails at 213 |
| uart_rx_p16_n2_d2 | BOUNDED 216 (the first word, written by ~193) | FAIL rx_word_exact frame 185, 525 s | holds; mutant fails |
| uart_rx_p16_n2_d2_g | BOUNDED 192 | FAIL frame 185, 241 s | holds; mutant fails |
| uart_rx_p16_n2_d0_brk8 | BOUNDED 352 | FAIL frame 185, 238 s | holds; mutant fails |
| uart_rx_p16_n1_d0 | BOUNDED 252 of 296 (old image: PASS to 295 in 2043 s on GCE) | FAIL frame 185, 153 s | holds; mutant fails |
| uart_rx_p16_n1_d2 | BOUNDED 192 (word by ~194: not quite) | FAIL frame 185, 332 s | holds; mutant fails |
| spi_target_rd_..._r40 | BOUNDED 124 | not reached (122; old: frame 134 at ~4800 s) | holds; mutant not hit in 400 random cycles (as on the old image) |
| spi_target_rd_..._r12 | BOUNDED 125 | not reached (120) | as above |
| spi_target_..._r40 | BOUNDED 118 | not reached (124) | as above |

No assertion fails on the core image in any bound reached. The uart rx
mutants are killed (teeth); uart_tx's and spi's mutants need more frames
than 5400 s gave: a second run (4 h each) is queued (w10b-chip2).

### Assumptions the core chain adds or changes

- The untimed abstraction (3a): between two blocking statements every
  event and pin has one value (an instant); a Put ticks the instant only
  when 2 items are outstanding on its port (the port holds 2: a Put
  blocks only behind 2). When a bit happens is not in 3a.
- Zipped lines (3a): a line whose slots come from two ports (SPI's MISO
  and MOSI) is the two ports' bit streams zipped in order: that they
  stay in step (both clocked by the same SCK edge) is assumed, not
  proved (Port_spec / timing's).
- Bounds (3a): a path ends at a block entry with n host words, after a
  cut, or at a re-entry of a named block; the induction across that
  stop is by inspection, as in the old chain. Count bounds are stated
  per subject (`restrict`, `pop_restrict`: dmx lengths <= 2 or > 512,
  qspi length <= 2, dummy 1..8, max_polls <= 2), each a branch the
  program takes alike for larger values.
- Run-time counts (3a): a word of a run-time bit count forks over 1..16.
- Line lemmas (3b): the bridge is for one character from an idle port;
  each later character starts from the same port state (the receive
  word repeats: Port_spec back at its hunt), by inspection. The pad's 2
  synchroniser cycles are outside (pin_s is the synchronised input).
- The chip miter on core images: package R5 (one coder bank), and the
  host sequence of e2e/rtl.ml (unchanged) for the core image's params
  (Core.Host: name#k words).
- The old chain's IR assumptions (Irsem) no longer apply; its ISA port
  model assumptions (isa_exec.ml) are replaced by cc's (certify.md
  section 1).

### What is left before the old chain can be deleted

As it stood at W10b. The old chain was deleted at W10c (2a9cbf0); the
status of each item since: docs/old-dsl-removal.md.

- cc for the instances it does not prove (W6c; Window.abort is an owner
  decision): until then layer 2 on the core covers 5 instances, TV 31.
- 3a: spi_ctrl, i2c controller, CAN x5, onewire x2, dmx512 rx (the
  "to port" rows).
- Chip miter: the uart_tx and spi mutants killed by bmc3 (deeper runs);
  depths to the old PASS (uart_rx_p16_n1_d0: 295).
- formal-isa at PKG=R5.

## What each layer proves

**History (the old DSL's chain, removed at W10c, 2a9cbf0).** Layer (2)
TV, (3a) on Irsem, the old timing check (xcheck) and
the packages other than R5 named below are gone; the current chain is
"The chain on the core" above.

### (1) RTL refines the ISA (hw/src/barrel_isa_props.ml, `make formal-isa`)

The barrel (issue rule C, the only one; `BARREL_VARIANT` is gone) runs each ISA A
instruction as the ISA says. The reference is `Bisa_step` (hw/src/
bisa_step.ml): one instruction of one thread at the barrel's buses (data
SRAM, channels, port and cond commands, the result it takes), built on
`Bisa_sem`, the one executable definition of the data semantics that
barrel_check and TV also use. Its decode is `Bisa.decode_a`'s: fields a
word's op does not read are don't-cares, so a decoder that reads them is
caught (the bugs below).

Method: `Barrel.create_probed` (the chip's barrel plus probes; the chip
netlist is unchanged) with every input free, a symbolic thread T
(anyconst c_tid), SBY k-induction (smtbmc bitwuzla, depth 6). For T's
instruction in X (not cancelled):

- its address is the ghost next pc (the previous op's next pc, a W
  retry's own address, the host's start pc), or, if it came from an ~on
  vector, the vector of the lowest armed entry whose source was high at
  issue;
- pre-state: T's context at X, the RF with W's write of the same cycle
  (an older op of T) applied;
- X: data SRAM writes, channel and cond-read requests equal the spec's;
  each read the spec makes is made;
- X+1 (W): port and cond commands (op, flags under the spec's mask, the
  word under its mask when used), the taken result, the retry (replay),
  and T's flags, T, LR, ~on entries, run state and error equal the spec's;
- X+2: T's registers equal the spec's.

The infra task proves the lemmas the classes use as induction strengthening:
frame (T's state changes only by T's ops or the host), the ghost pc against
the RTL's pc and D's pcd, a cancelled op does nothing, the time base, T
reached. The cover task shows each class reaches its X+2 check from reset
(the proofs are not vacuous).

Assumptions: the host starts or stops T only with nothing of T in F, D, X,
W, and starts it only when it is not running (bhost's protocol: a restart
racing an issue would run the old pc's word); T's words are encodable
(`Bisa_step.encodable`: no port op on 20..23, only the cond ops on 24..31,
no DRV level 3, no wide CRC on an odd rd); bchan's t_ok answers a request
only. ~on: a fire is checked for soundness (armed, source high, lowest
entry), not for promptness (fire_ok may defer it: timing's).

Results: see "Layer 1 (this run)" below. Bugs found are listed there.

### (2) Each compiled program equals its DSL source (verif/tv)

**Removed at W10c** (verif/tv, `jsc -cert`, compile/barrel_cert.ml):
replaced by cc over corec's certificates (`make certify`,
verif/cert/cc.ml, docs/studies/certify.md); timing by core_time's
schedule check and cc's Window obligations. The record:

`jsc -target barrel-a -cert DIR` writes a certificate per instance
(compile/barrel_cert.ml; the hook in barrel_lower.ml is two refs). A
certificate holds:

- the program words;
- each transaction's entry address;
- where each DSL var word lives at every block boundary (a register or a
  data-page word);
- the port, channel, pin and CRC tables, and the LDX tables;
- the condition unit's entries (`cent`: sources, LUT, held, threshold,
  tick select) and the soft flags' vars;
- the block correspondence: the address of each machine state and ~on
  handler;
- the receive split's late INs;
- per entry, the image's pre-run (Barrel_image.setup_segment: which ops
  of the setup segment run before go).

The checker trusts none of it. A wrong home or state address makes a
proof fail; it can't make one pass. The condition entries are recomputed
from the IR (Cond_net.prescan, the same numbering the lowering uses) and
a difference refutes; TV names a WAIT's or EVT's source by the
condition it stands for (cond k, pin low, data / room of a channel), as
Irsem names the IR's conditions, so a wrong source number is a
different wait. The pre-run is checked by running the segment both ways
from one symbolic state: registers, flags, the page, each port
register's last PCFG and the steps must end equal.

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
all inputs" means here. Constants that registers, flags, port flags
(lost, mis) and soft flags hold at a cut are found by a Houdini
fixpoint: a candidate is kept only if every path into the cut
re-establishes it. A second fixpoint, on the IR side, finds relations
var = param and var = var (same width) at IR cuts: kept when every IR
path into the cut ends with them, assuming the source cut's (none at an
entry or a handler target, and none at all when an IR path is
unexplored). They are assumed at the cut, so a lowering that keeps
`clk_tdm` in place of `tdm` is proved. Each cut is therefore an inductive
invariant, and the result is not bounded: TV covers the whole program,
every iteration.

Order and content are proven. Timing is not: when a slot or step happens
is the barrel checker's job, a separate check (compile/barrel_check.ml,
xcheck).

### (3a) Each DSL program implements its protocol (verif/spec/frames.ml)

**At W10c** the Irsem runner (Frame_kit) and the DSL subjects were
removed; the monitors (frames.ml, over Frame_tok's tokens) run on core
programs through Core_frames (verif/spec/core_frames.ml). The record of
the old runner:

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
| i2c_pair/i2c_node read_register | Done: exactly S, dev+W, A, reg, A, Sr, dev+R, A, 8 bits released, NACK, P, with all ACKs low and `value` = the bits read. Nack: the last byte's ACK read high, then STOP. Arbitration_lost: a released bit read low, a monitored mismatch, SDA low before Sr, or SDA stuck at STOP. Bus_busy: nothing on the bus. Stretch_timeout: SCL held low. Target role entered only after a loss in an address byte. Always: whole 9-bit transfers, and **never pull SDA low after losing within a byte** | the transaction; the target role up to its first state | 18 / 26 / 0.1 s |
| i2c_pair/i2c_node target (UM10204 rev 7) | No bit before a START. The address byte read with SDA released (3.1.10); the ACK slot pulled low iff the address is `my_addr` (3.1.6); another address: nothing more until a START. Write (R/W 0): the register byte and each data byte ACKed low, each data byte to the host as (register + k, byte). Read (R/W 1): each byte a host word (0 on underrun), driven MSB first (a 1 released), the 9th clock released and the controller's ACK read; its NACK ends the read. START / STOP (3.1.4) at any timed point. The register pointer is the device's convention, not UM10204's. No controller-side register *write* transaction exists in dsl/examples/i2c.ml (only `read_register`); writes are covered from the target side | 2 host words; START / STOP at any timed point | 198 / 588 / 0.2 s |
| probe_and_can/can_node, receiver (ISO 11898-1:2015) | The bus carries F's encoding (SOF, ID, RTR, IDE, r0, DLC, data, CRC-15 0x4599 over SOF..data, stuffing after 5 equal bits SOF..CRC (10.5), CRC del, ACK, ACK del, EOF 7 recessive), from the standard, not from the program. No flip: F delivered once (the compared fields), then intermission; the ACK slot driven dominant and no other bit (10.4.2.7). Any one bit flipped: nothing but F is ever delivered; no delivery => an error flag follows (error detection, 10.9); never a dominant bit outside the ACK slot | one base data frame (ID 07F, DLC 1, data 00); every single bit flip or none, each run with all inputs fixed (57 runs) | 58 / 0 / 0.3 s |
| probe_and_can/can_node, receiver, extended | as above for an extended remote frame (SRR, IDE, 18-bit ID, r1 r0, RTR 1: no data) | ID 400 / 3FFFF, DLC 2, RTR; every flip or none (71 runs) | 72 / 0 / 0.3 s |
| probe_and_can/can_node, transmitter | One host frame taken. Alone on the bus (rx = the wired-AND of what we drive and recessive), no flip, ACK dominant: the wire SOF..EOF is F's encoding with stuffing (incl. a stuff bit in the CRC), all driven but the ACK slot; pending cleared. ACK recessive: an ACK error flag (10.9.6). Any flipped bit outside the ACK slot: an error flag (bit monitoring 10.9.2, also a dominant bit read recessive in the arbitration field; a recessive read dominant there is a loss, then a stuff error). A loss in the arbitration field (recessive sent, dominant read): no dominant bit after it | one base data frame; ACK either way x every single flip or none (114 runs) | 114 / 0 / 0.4 s |
| probe_and_can/can_node, transmitter, extended DLC 9 | as above; DLC 9 sends 8 data bytes (10.4.2.4: DLC 9..15 = 8 in a classical frame) | ID 155 / 0F0F0, DLC 9; 276 runs | 276 / 0 / 1.6 s |
| probe_and_can/can_node, arbitration | We send ID 123, another node ID 122 (bus: the wired-AND): we lose at the first bit where we send recessive and read dominant (in the arbitration field); up to it our frame, driven; after it no dominant bit but the ACK slot (now a receiver, the winner's CRC good); the winner's frame delivered; our frame still pending | one pair of frames | 1 / 0 / 0.2 s |
| onewire/onewire_master command (Maxim AN126, AN27; DS18B20, DS2431) | Reset (AN126 "Reset"): dq sampled high, driven low, released, the presence sample; Bus_short iff dq low before the reset or after the presence pulse; No_presence iff no presence pulse; no slot after a failed reset. Done: the ROM command byte (CC Skip, 55 Match, 3C Overdrive Skip, 69 Overdrive Match) LSB first, driven; Match: the 64-bit ROM id LSB first; [writes] host bytes LSB first (0s on underrun); [reads] read slots undriven, their bytes to the host LSB first (crc_last: all but the last, and crc_ok = (AN27 CRC-8, reflected 0x8C, of the bytes = the last byte)); pullup: after the write slots the bus is seen high, spu on, then off, before the read slots (DS18B20 strong pullup); pullup 0: spu never driven. The speed (standard / overdrive) and slot shapes are line timing (3b), not claimed | writes <= 1, reads <= 2; every ROM command, crc_last, pullup; standard speed at the start | 123 / 844 / 0.6 s |
| onewire/onewire_master search_first (AN187) | Reset as above; F0 (EC with alarm) LSB first, driven; per id bit: two read slots undriven; both 1 => No_devices and nothing more; else the direction written: the bit where they differ, 0 at a discrepancy (first pass: LastDiscrepancy 0). `search_next` (LastDiscrepancy, the previous id) and the id's CRC-8 / family-code check at the end are not claimed | the command and the first 4 of 64 id bits; either speed | 67 / 255 / 0.2 s |
| qspi/flash_reader fast_read_quad (JESD216 1-1-4; W25Q128JV 6Bh) | length 0: Bad_length, nothing on the bus. Done: CS# low before the first clock, high after the last; 6Bh then the 24-bit address MSB first, driven on IO0; [dummy] clocks with IO0 undriven; IO2 (WP#) high from before CS# falls until after the address, released before the data; [length] bytes read (8 slots each, undriven), each pushed MSB first | length <= 2, dummy <= 8 | 19 / 37 / 0.2 s |
| qspi/flash_reader wait_ready (W25Q128JV 05h) | CS# frames it; 05h MSB first, driven; whole status bytes, undriven; done: the last status has WIP (bit 0) = 0 and the ones before 1; Busy_timeout: max(1, max_polls) bytes, all WIP | max_polls <= 2 | 4 / 4 / 0.1 s |
| dmx512/transmitter (ANSI E1.11-2008) | The RS-485 driver enabled first. Length > 512: refused (Bad_length), nothing sent. Else: at most 512 slots; BREAK (low) then MAB (high), then the slots; START code + [length] slots, each 11 bits: 0, data LSB first, 1, 1, driven, = the host's bytes in order (0s on underrun; the program waits for the whole packet first, which Irsem does not track). BREAK / MAB / break-to-break times are Table 6 timing (3b) | one packet; length <= 2 or > 512 | 15 / 29 / 0.2 s |
| dmx512/receiver (ANSI E1.11-2008) | Never drives. Host words, in order: a MAB shorter than the minimum => Short_mab; the START code other than `start_code` => Other_code(code); slot k of the packet in [first_slot, first_slot + footprint) => its byte, LSB first; a stop bit read 0 => Framing_error(slots so far); a BREAK or the 1 s timeout at any timed point (the tail may then be missing). Slot 512's report and Packet at the next BREAK are past the bound | a packet to its 2nd slot; BREAK / timeout at any timed point; first_slot, footprint <= 512 | 201 / 104 / 0.2 s |

Times of the new rows are the process's CPU seconds for the claim and
its teeth run, start-up included (the report's column is wall time,
3-5x more on the loaded machine of this run). The whole layer (34
obligations with the teeth) took 2.5 s of CPU, 9.6 s wall.

Bounds beyond "n messages": a subject may cut a run-time count or width
by a condition on a var or param (`restrict`, e.g. DLC, writes, length;
an SMT check per fork drops the other side), fix vars at the start
(`start`), end paths at given states (`stop_states`, `stop_at`), and
model the environment: `env` (conditions on the tokens so far, assumed
and used to prune) and, for CAN, `bus` / `inputs`: an rx slot's value
from its index and what we drive (a wired-AND with the other nodes'
bits), run once per `variant` (each bit flip). With fixed inputs a run
has no forks, which is how a stuffed frame (a fork per bit when
symbolic) stays small. The CAN rows are therefore checks of the frames
named in the bound against every single-bit error, not proofs over all
frames: a symbolic 11-bit ID alone gives thousands of stuffing paths.

Not claimed for CAN: error flags' content and delimiters, overload
frames, the error counters and fault confinement (error passive, bus
off, recovery), intermission and suspend timing, two-or-more-bit
errors, remote/data frames with symbolic content, CAN FD
(dsl/fanout/can_fd.ml). Resynchronisation and the sample point are line
lemmas (3b).

SPI modes: at the slot level a mode is only the bit order, framing and
word size, which spi_target, spi_ctrl and the qspi rows claim. The
clock phase and polarity (CPOL/CPHA) are a line-timing fact (3b): every
SPI program here is mode 0 (CPOL 0, sample on the rise):
`Timing.clocked_by ~sample:Rise sck` (dsl/examples/spi.ml), `Timing.clocked
~sample:Rise ~t_low:(cycles 10) ~t_high:(cycles 10) sck`
(verif/protocols/spi_ctrl.ml) and `Timing.clocked ~sample:Rise sck
~t_low:t_half ~t_high:t_half` (dsl/fanout/qspi.ml). No board has a mode
1-3 SPI program (only dsl/interp tests do), so those modes have no
subject.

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

The old chain's (history); the current one: "Composition on the core".

For a protocol P on the barrel chip:

1. Layer 1: the barrel runs each ISA A instruction as Bisa_step says
   (make formal-isa, all classes proved, variant C; packages default,
   B and C: make formal-isa PKG=X), with Bisa_sem's
   data semantics, the same functor TV (isa_sem.ml) and barrel_check
   instantiate. The port/channel side of Bisa_step and TV's isa_exec.ml
   are two readings of bisa.ml sections 1-3 (not one definition yet).
2. Layer 2: every ISA trace over the named inputs equals an Irsem trace
   of the DSL program over the same inputs: same steps, same slots, same
   host words, same end.
3. Layer 3a: every Irsem trace of the DSL program satisfies P's monitor.
4. Layer 3b: on a line within the adversary's tolerances, the waveform
   seen and made by each slot sequence is the one P's standard decodes
   to those bits.
5. Timing: every slot and step meets its deadline (barrel_check).
   Without this, a slot may be late, and 3b's premise fails.
6. Gates: the chip's gate netlist is the RTL (`make eqy`,
   verif/eqy/README.md): eqy per block (sched, bchan, the four tports,
   barrel, bchip_noports) and for the chip top, against a LibreLane-style
   synthesis on CMOS5L cells, flops cut and matched (by name, then by
   simulation), every partition proved (top: 62/62 partitions, 24 454
   obligations, 3 712 / 3 652 flops); the pad synchronisers checked; a
   one-gate mutant caught. The taped-out netlists: `make eqy PKG=C` /
   `PKG=B NETLIST=` the GDS runs' (dvC, dvB-d48) post-PnR final/pnl and
   synthesis final/nl netlists against the current RTL: equivalent, C
   31/31 partitions (12 337 obligations), B 35/35 (13 813), with the FSM
   state invariant and one refinement round (verif/eqy/README.md). Not
   covered: the FSM re-encoding step (yosys `fsm`, its check has no
   teeth yet), latch and SRAM macro behaviour (cut at their pins),
   timing. The default package's blocks and top were last checked on
   dsl-v4 13bd8af.

Therefore every behaviour of the chip on such a line satisfies P's
monitor. The interfaces each pair of layers shares, and the check behind
each:

| interface | shared object | check |
|---|---|---|
| 1↔2 | `Bisa_sem` (data: one functor for RTL proofs, TV, barrel_check); the port/channel model: Bisa_step (RTL side) and isa_exec.ml (TV side), both from bisa.ml sections 1–3 | data by construction; port model by review |
| 2↔3a | Irsem, one implementation; TV and spec both call it | by construction |
| 3a↔3b | the bit slot: one per port shift, rx = the sample, oe/tx = the drive | line lemmas state it in these terms |
| 2↔timing | ISA program and certificate addresses | xcheck (barrel_check vs compiler bound) |
| 1↔gates | the RTL Verilog (gen.exe, barrel_blocks.exe) | eqy (make eqy) |

## Assumptions (all of them; each is a place a proof can be wrong)

The old chain's list: its IR, TV and per-package entries went with it at
W10c. The core chain's additions and changes: "Assumptions the core
chain adds or changes".

IR semantics (Irsem, where the DSL leaves room):

- An item's ~else_ (expect, chars, stuffing, monitored) runs at the end
  of the item. Only arbitration acts at the bit.
- One run of steps sees a pin once: between two timed events, all
  samples of one pin are one value.
- A stream underrun sends 0s, as the host-FIFO rule says.
- After a lost arbitration the rest of the frame is a receive: its
  fields, crc, stuffing checks and by_receiver slots are a receiver's
  (Proto.arbitration; Irsem forks on the loss at the arbitration's end).
  Inside a monitored arbitration, a 0 sent and a 1 read is a bit error
  (the interpreter's `checked`); a 1 sent and a 0 read is the loss.
- ~on cuts happen at timed events only: slots, waits, holds, pops.
- Pulse lines (`Pulses` timing; ws2812, dshot, onewire, cec, sent): a
  bit is its segments. Driving bit b emits segments of b's lengths
  (cycles, ite(b, t1, t0)); on the ISA side OUT seg (tx: driven at its
  level, keep = high) with its length in port ticks, compared after
  `Barrel_model.in_ticks` of the line's tick. A released segment (no
  tx) is timing: not compared, and it does not start a new run. A read
  bit is its first segment (when we initiate) then a slot whose rx is
  the bit. In the spec layer a pulse bit stays one slot.
- NRZI (usb_ls, dshot_bidir): the level grid goes on across items of
  one line in one run; a fresh receive starts from the rx pin's sample,
  a fresh send from idle. Receives decode levels, they do not encode.
- `wait ~elapsed:v`: v := the time since the wait began, `time@run`
  (one symbol per run, TIME reads it on the ISA side), clamped to v's
  width (all ones past it). Time is 16 bits and wraps at 2^16 cycles.
- Streams with ~until / ~count (dali, eth_rx, hdlc_receiver): per word,
  first the condition (a wait outcome, the same key as the ISA's WAIT
  on the port's rxv source with the condition as its second source):
  fired ends the stream and sets the count; else a word is read and
  pushed while count < max (the count saturates). ~into is still a
  stub.
- Run-time field widths (~bits:v) fork per value of v (1..16); skips
  and streams of a run-time count are counted loops (zero test per
  pass).

- Streams are sent with POP? (OUTC left ISA A at Bisa 6): the 0s rule
  on an underrun holds and TV checks it.

ISA port model (isa_exec.ml; versions in docs/flow.md's interface table):

- An OUT / OUTC / AT / DRV is an item. Its bits are slots in wire order
  (msb: the register's high bits first); an RX word (no tx) reads the
  line in its slots. A word with keep leaves a result; an IN takes the
  oldest result and aligns it (Lsb / Msb / Raw, as tport's q). With rep,
  the word repeats while no item follows: an IN with no result takes a
  new instance of it. An IN with no result and no repeating word
  blocks for ever (refuted as "the ISA blocks").
- An armed receive (barrel_lower r3-a, machine_armed): a repeating
  RX word (keep rep, no tx) drives nothing, so its slots are its reads,
  made when an IN needs its result, or once when an item follows it on
  the port (OUT, AT, DRV: it goes out once, then the item); the first
  instance too, not at the OUT. The machine arms it ahead of the receive (at its start, at each
  goto) and keeps it across passes; a PABORT (stop_open, rearm) stops
  it with no slots. A hunt word is still made at its OUT.
- Pins rest when a transaction ends (proto.mli Pins, the reference's
  rest_all): on the IR side a done or failed path ends with a drive of
  each pin a `drive` moves that is no line's tx or clock, to its rest
  (an output low, else released), as barrel_lower's DRVs before DONE /
  FAIL (r3-b1). A line's tx and clock pins rest at its idle (the port).
- A word queued ahead of its tests (barrel_lower hoist_after_in: an RX
  word after the IN of a tested bit, before the branch to the ~else_)
  that the ~else_ block stops with `WAIT txr; PABORT` has no slots: the
  WAIT ends when the word becomes current (the tested bit is through),
  and the PABORT lands in its first bit's first phase, before any edge
  of it but the bit boundary (the rest's). Assumed timing (r4-tvfix,
  bug L): the abort is 2 ops after the word's start, within t_low (mdio:
  12 cycles). A WAIT on txr otherwise is no event.
- A condition's level read before its WAIT (Barrel_lower.level_first,
  r4-fuzzfix D8: `EVT r, level k; BNEI r, #0, ok; WAIT .. fired k ..`):
  the level high is that WAIT firing at once (the IR's wait fired), with
  the WAIT's key; low goes on to the WAIT (r4-tvfix; cec refuted at
  t0.m0.s0 @4 without it).
- PCFG on a port waits for idle. A repeating word is never idle, so a
  PCFG while one is current blocks for ever (refuted). (`JS_TV_LENIENT=1`,
  which let the PCFG stop it, is deleted in r4-noflags: bug A is fixed.)
- Arbitration (arb word): a driven 1 read as 0 sets lost; the word goes
  on as a repeating RX word (kept); the pending item is dropped. Bit
  error (mon): mis. A port event (lost or mis, source 64 + p) fires an
  armed ~on at the thread's next IN, INC, PCFG, PSTAT or WAIT on any
  port; the handler runs before that op. PSTAT returns lost and mis, the
  rest of its bits as the timing contract has them (over, under, late
  0; busy, rxv, txr as the port model knows them).
- A hunt word (mode bit 12) on an idle port hunts: a Hunt step.
- Lines on two ports (tx and rx pins on different ports): the tx port's
  driven slots in order; the rx port's reads named per read; released
  slots are not compared (where they fall is timing). Lines sharing one
  port (a send-only and a two-way line on one pin) are one line.
- Host channels: a word over 16 bits is its entries popped back to back
  (one step); the host writes a word's entries together, so a POP?
  after a word's first answers as the first did. A pair POP takes two
  bytes, the first low. The host pushes values of the channel's width:
  an entry's bits above the channel's are 0 (Bhost.push_ops does not
  mask them; a host that pushes 0x807D into an 8-bit channel gives the
  ISA's parity a ninth bit: modbus 8E1, round 4).
- Condition unit (cond.ml's observable semantics, assumed): a WAIT, ON
  or EVT on a fired or level source (84-87, 116-127) is the condition
  that entry stands for, by name, as Irsem names it; entries chained
  through E sources are the IR's and/or. The held-time counters, ticks
  and thresholds are timing (not checked); a CIN is a wait for the
  entry's condition plus a value TV does not know (its stamp / count).
  SFLG writes a soft flag that a later source reads. The cert's entries
  are checked against the IR's prescan, not against the RTL.
- Tx pin levels: a line's tx pin is at its idle at a transaction entry
  and after a frame; a DRV to the level the pin is known to have is
  dropped, on both sides (jtag's run_test with 0 clocks drives TMS to
  its idle). At the other cuts the known levels are a fixpoint over the
  IR paths into the cut (start: every tx pin at idle; a level stays
  while every IR path into the cut ends with it); handler targets know
  none. A pin the ISA program only ever DRVs to its line's idle is at
  idle at every cut (between items the port drives idle): jtag's TDI.
- A lanes port (mode bit 15, qspi's data phase): IN raw returns the
  reads MSB first in the low bits (Bisa: "lanes shift MSB first into the
  low nibbles"); the lane split of the slots is not modelled (a
  4-lane read is its bits in order on one line).
- A repeating hunt word (OUT keep rep on a hunting port, eth_rx): the
  Hunt step stands for the pattern; the words after it are made when an
  IN needs them, as an armed receive's.
- Loop-head cuts (the certificate's `loop` lines, written through
  Barrel_lower.on_loop): at a run-time skip or stream loop the IR's loop
  state (frame state, passes left) is generalised to fresh symbols, and
  the ISA's registers / page words are related to them by candidates
  (zero-extended, MSB-aligned, a flag of the count) kept by a
  model-based Houdini: a relation stays only if every path into the cut
  re-establishes it. Constants of the IR loop state are found the same
  way. A loop cut is then an inductive invariant like a state cut.
- Path merging: ISA paths that reach the same pc with the same event
  shape (same steps, slots and port queue shape) are merged into one,
  values as ite on the branch condition (always on: `JS_TV_MERGE=0`,
  `JS_TV_IR_MERGE=0` and `JS_TV_LOOPS=0` are deleted in r4-noflags).
  Sound: the merged path stands for both; only the solver work changes.
- Line physics, applied to both sides of every TV pair: a line whose tx
  and rx are the same pin reads its own level when push-pull, and low
  when it pulls low open-drain (wired-AND).
- TIME is `time@run` (the run's time, the IR's elapsed source); the
  cond stamps and counts are values TV does not know (fresh per use).
  OUT / IN of a run-time bit count fork over 1..16 (the field's width).
  STX of a constant index writes the table word; a run-time index is
  unsupported (the lowering emits none). WAIT with a port's rxv source
  (Bisa.decode_src S_rxv) and no second source is no event (the IN
  after it takes the word); with a condition second, falling through
  is "not fired", the target "fired" (a stream ~until). LDX reads the certificate's table (an index past it reads
  the last word, as the mux it lowers does).

Spec layer:

- I2C SDA/SCL are wired-AND: our pull-down reads low.
- START/STOP are decoded from our drives with SCL released. Another
  controller's START during ours is not modelled.

## Results (this run)

**History (before W10c, 2a9cbf0):** the TV, Irsem 3a and package rows
are the old flow's, kept as they were. Current runs: `make certify`
(cc.txt) and `make prove`.

Layer 2 (tv), certificates from `jsc -target barrel-a -cert` (Bisa 3,
dsl-v4 at 22d094f):

| instance | result | cuts | ISA+IR paths | pairs | SMT | time |
|---|---|---|---|---|---|---|
| uart/transmitter | PROVED | 2 | 2+2 | 2 | 1 | 0.03 s |
| uart/receiver | REFUTED (bug A); PROVED with `JS_TV_LENIENT=1`; round 3: bug A fixed, PROVED with the armed receive modelled | 2 | 4+4 | 10 | 8 | 0.01 s |
| spi_ctrl/spi_controller | PROVED (was bug 1; after round 3 refuted until TV modelled the pins' rest at DONE: the ISA's DRV cs_n low after the PUSH is r3-b1's rest, a TV false alarm) | 1 | 1+1 | 1 | 0 | <0.01 s |
| spi_pair/spi_target#1,#2 | PROVED (was bug 2) | 6 | 8+7 | 9 | 5 | 0.05 s |
| i2c_pair/i2c_node#1,#2 | REFUTED (bug B); round 4: bug B fixed, PROVED | 37 | 88+87 | 256 | 190 | 0.15 s |

The isa_sem self-test PROVED each run (21 ops x 400, 0.2 s). `make
prove` listed the two i2c nodes in `TV_XFAIL` until round 4 (r4-int: TV_XFAIL is ethernet/eth_rx, mdio, sent: bugs F, H, I; uart/receiver left it in round 3) (shown,
not failing the gate; tv prints XPASS when one proves, and the entry
should then go).

Layer 3a (frames): all 17 subjects PROVED with their teeth checks
(34 obligations; i2c's register byte is an `arbitration` now, so old
bug 4's claim holds); the advisory false-start claim is still refuted.

Layer 1 (`make formal-isa`, barrel variant C, SBY k-induction depth 6,
smtbmc bitwuzla; GCE c2d-standard-16, 8 tasks per machine; r4-hwformal
on dsl-v4 2a9b746): every class PROVED (unbounded), 86 tasks,
4600 s of task time, the longest 259 s. `_r` / `_i`: the ALU op's
register / immediate form; UNDEF: every undefined opcode (FAIL #255);
NOP: the zero word. With yices the ALU classes and CRC did not finish in
6000 s (boolector also proves them, 30-400 s).

| class | result | time | class | result | time | class | result | time |
|---|---|---|---|---|---|---|---|---|
| infra | PROVED | 21 s | ADD_r | PROVED | 259 s | ADD_i | PROVED | 68 s |
| ADDC_r | PROVED | 248 s | ADDC_i | PROVED | 85 s | SUB_r | PROVED | 217 s |
| SUB_i | PROVED | 92 s | SUBC_r | PROVED | 137 s | SUBC_i | PROVED | 96 s |
| AND_r | PROVED | 119 s | AND_i | PROVED | 46 s | OR_r | PROVED | 134 s |
| OR_i | PROVED | 42 s | XOR_r | PROVED | 171 s | XOR_i | PROVED | 44 s |
| ANDN_r | PROVED | 162 s | ANDN_i | PROVED | 43 s | SHL_r | PROVED | 90 s |
| SHL_i | PROVED | 65 s | SHR_r | PROVED | 84 s | SHR_i | PROVED | 71 s |
| SAR_r | PROVED | 75 s | SAR_i | PROVED | 61 s | CMP_r | PROVED | 59 s |
| CMP_i | PROVED | 30 s | CMPC_r | PROVED | 57 s | CMPC_i | PROVED | 38 s |
| TST_r | PROVED | 34 s | TST_i | PROVED | 26 s | MOV_r | PROVED | 40 s |
| MOV_i | PROVED | 42 s | SEL_r | PROVED | 53 s | SEL_i | PROVED | 37 s |
| SET_r | PROVED | 24 s | SET_i | PROVED | 25 s | EXT_r | PROVED | 61 s |
| EXT_i | PROVED | 58 s | INS_r | PROVED | 119 s | INS_i | PROVED | 121 s |
| BREV_r | PROVED | 64 s | BREV_i | PROVED | 64 s | PAR_r | PROVED | 28 s |
| PAR_i | PROVED | 25 s | LDI | PROVED | 24 s | CRC | PROVED | 84 s |
| LD | PROVED | 25 s | ST | PROVED | 26 s | LDX | PROVED | 28 s |
| STX | PROVED | 29 s | PUSH | PROVED | 24 s | POP | PROVED | 25 s |
| CHK | PROVED | 25 s | OUT | PROVED | 33 s | AT | PROVED | 24 s |
| DRV | PROVED | 24 s | IN | PROVED | 48 s | CIN | PROVED | 24 s |
| PCFG | PROVED | 26 s | PCFGI | PROVED | 27 s | PCFG_C | PROVED | 25 s |
| PSTAT | PROVED | 27 s | PSTAT_C | PROVED | 22 s | PABORT | PROVED | 25 s |
| PABORT_C | PROVED | 25 s | OUTC | PROVED | 25 s | INC | PROVED | 25 s |
| TIME | PROVED | 24 s | SETT | PROVED | 27 s | ADDT | PROVED | 29 s |
| RDP | PROVED | 23 s | EVT | PROVED | 24 s | B | PROVED | 25 s |
| BEQI | PROVED | 25 s | BNEI | PROVED | 23 s | BLTUI | PROVED | 25 s |
| DBNZ | PROVED | 31 s | JMP | PROVED | 23 s | CALL | PROVED | 23 s |
| RET | PROVED | 23 s | DONE | PROVED | 24 s | FAIL | PROVED | 24 s |
| WAIT | PROVED | 25 s | ON | PROVED | 23 s | OFF | PROVED | 25 s |
| NOP | PROVED | 25 s | UNDEF | PROVED | 24 s |  | |  |

Non-vacuity: each class's cover task c_<class> (depth 18) REACHED its X+2
check from reset, all 85 in step 13 (reset, the host's start of T, F, D,
X, W, X+2), 64 s at most.

Round 4, r4-hwproof (dsl-v4 f894300 + r4-hwproof; same engine and depth;
GCE c2d-standard-16 x3, 10 tasks per machine): `make formal-isa` and
`make formal-isa PKG=C` / `PKG=B` (CHIP_PKG: the package's threads,
ports and ~on entries; Bisa_step's port space is the package's ports, a
port op on another port is not encodable; T is one of the package's
threads). Every class PROVED (unbounded) and every cover REACHED (step
13), in all three packages:

| package | prove tasks | PROVED | longest | covers REACHED | longest |
|---|---|---|---|---|---|
| default (8 threads, 20 ports, 4 ~on) | 86 | 86 | 321 s (SUB_r) | 85 | 83 s |
| C (4 threads, 6 ports, 2 ~on) | 86 | 86 | 131 s (ADDC_r) | 85 | 63 s |
| B (6 threads, 6 ports, 2 ~on) | 86 | 86 | 254 s (ADD_r) | 85 | 57 s |

Round 5, r5-isa1 (Bisa 9: INC, POP nowait, the pair hints, SAR, TST,
ADDC / SUBC / CMPC, SEL, INS, CIN cnt and the pin-low sources removed;
their classes and covers deleted from barrel_isa.sby, OUTA's added, which
had been missing; dsl-v4 72030da + r5-isa1; local, one task at a time):
`make formal-isa PKG=R5`: 71 prove tasks (infra, ISSUE and 69 classes)
all PROVED (unbounded), the longest 178 s (XOR_r); 70 covers all REACHED
(step 13; c_ISSUE step 11), the longest 158 s; 11,617 s of task time.
verif/hw/isa_grid*.toml list the same classes, package R5 only.

AT was UNKNOWN before (induction fails at depth 6 and 10, basecase
clean). No invariant was missing: Bisa_step still had AT's pre-Bisa-5
guard (late iff d = T - w - 3 <= 0, so T - w = 4 exact), while bisa.ml
section 2 (Bisa 5) and the RTL make T - w = 4 (d = 1) late too. The
counterexample needs T set 4 cycles ahead of the AT's W, deeper than the
basecase's 6 steps from reset, so only induction saw it. Bisa_step now
reads the ISA text (late iff d <= 1); AT PROVED in 19-32 s.

### Bugs found

Old ones, re-checked on the rev-2 lowering:

1. send `field ~into` read-back (spi_ctrl): **fixed**, PROVED.
2. stream pairing of a one-word stream (spi_target, i2c Reading):
   **fixed** (Barrel_model.unpaired_channels), PROVED.
3. monitored OFF before the bits are read: **fixed** (drain_checked:
   an IN of the checked word before the OFF; compile/test checks it).
4. i2c register byte monitored, not arbitration: **fixed** in
   dsl/examples/i2c.ml.
5. PCFG field 7 (drain) undefined: **gone** (rev 2 drains by IN).

New:

A. **Compiler** (barrel_lower, a receive loop on a `keep rep` word):
   uart/receiver, uart_proxy/receiver, biss/encoder_master. The machine
   loops back (JMP 0) to the line setup (PCFG mode, a, b) while the
   frame's repeating RX word (OUT keep rep) is still current. PCFG waits
   for idle and a repeating word is never idle, so the thread blocks at
   the second character. TV: "the ISA blocks for ever: 0 PCFG p15,
   mode: ... a repeating word is current (no STOP before)". The e2e
   agrees: uart_duplex FAILs with a port 15 (ui0) overrun fault. Fix: a
   PABORT (STOP) before the loop's PCFGs, or the setup outside the loop.
B. **Compiler** (barrel_lower ~3940, the lost-arbitration handler "the
   frame again as a receive"), i2c_node: after a loss the port already
   goes on with the arbitration word as a repeating RX word (tport: kept,
   pending item dropped). The handler queues fresh RX items for the
   whole frame (OUT 7 keep rep, OUT 1 keep rep) behind it, so it reads
   7 + 7 + 1 slots where the frame has 8, and its IN of the R/W bit
   takes the second 7-bit word's result. TV: "line 55/55/56: 15 slots
   (ISA) vs 8 (IR)". This rests on tport section 3's rule as written;
   no e2e test loses arbitration. Fix: the handler should read the
   converted word's result and stop the repeat after the frame's
   remaining bits, not re-send the frame. Round 3 (r3-c) made the
   handler take the lost word with no new item, right for a loss in the
   first word only (TV: 27 slots vs 26, a loss in R/W). **Fixed** in
   round 4 (barrel_lower arb_split): a two-word region's words are both
   keep words, an IN takes the first's readback and re-arms the ~on to a
   second handler that reads from the second word on; PROVED.
E. **Compiler** (round 4; barrel_lower crc_feed under `chars`),
   modbus/master: every byte goes into the CRC twice (two identical
   `CRC r0, r1, 8 lsb, poly0` per byte: @55/56, 61/62, 72/73, 90/91,
   98/99, ...), and the result is BREV'd before it is sent. TV: "cut t0
   @0: values differ", request address 00, function F2 (host[315]#0/#1),
   8N2 (param#309 = 1): the DSL (and Modbus over serial line 6.2.2)
   sends CRC 0x3580 (80 35 on the wire); the ISA sends 0x2383 (83 23).
   Replaying the ops through Bisa_sem: one CRC op per byte gives 0x3580;
   two give 0xC1C4, BREV'd 0x2383. No e2e test covers modbus. Two
   faults: the BREV (the r4-usbfs fix 7b9ca6d removes it: with it TV
   still refutes, request 00 B5: the ISA sends CRC 0x03B7, two feeds,
   the DSL 0x07C0, one) and the double feed. Fix: feed each
   character's data once (the chars path and the field path both call
   crc_feed). **Fixed** (round 4 e2e timing: fed once per byte; BREV:
   7b9ca6d). TV then refuted `cut t0.loop16 @67` (r4-int): a TV bug, the
   char items are one OCaml value in both arms of `branch no_parity`
   (8N2, 8E1), so the certificate and TV gave both loops the first
   occurrence's index, and the 8N2 copy (@67) was paired with the 8E1
   IR loop. Now Barrel_cert numbers the j-th loop of a node by its j-th
   place in pre-order and TV finds an IR loop's place by its ancestors;
   with the host width assumption (Host channels, above) PROVED.
   (r4-tv2 fixed the same refutation by a frame tag on the loop
   lines; r4-tvfix keeps the pre-order places only, which also cover
   a node held twice in one frame.)
F. **Compiler, likely** (round 4), ethernet/eth_rx: the ~until stream
   (`stream rx_bytes ~until:carrier_lost`) is lowered 2 bytes a pass (`IN
   r3, p15, 16; PUSH2`; the WAIT on rxv / carrier_lost per 16 bits). The
   DSL tests ~until after every byte. For a frame of odd length the last
   byte's word never completes, carrier_lost fires, and the ISA delivers
   one byte fewer (and the FCS misses it). TV: "cut t0.loop4 @9: steps
   differ at step 2": the ISA pushes 2 bytes a pass, the IR 1. This is
   also a TV limit: a loop cut pairs one IR pass with one ISA pass. Not
   confirmed by e2e.
G. **Compiler** (the r4-usbfs class: an LSB-first CRC lowered with a
   BREV), ethernet/eth_tx: TV "cut t0.m0.s1 @28: values differ" (the
   FCS). With 7b9ca6d applied (barrel_lower: the reflected domain, no
   BREV) eth_tx is PROVED (13 cuts, 49 + 45 paths), so the refutation is
   that bug. **Fixed** (7b9ca6d, in r4-lowerfix / r4-int): PROVED.
H. **Compiler, likely** (r4-int; PROVED in the round-4 survey, so a
   later lowering change), mdio/mdio_controller: a read whose TA's
   second bit (`by_receiver [ expect gnd ~else_:[ fail No_response ];
   field value ]`) is read as 1: the IR fails there (48 slots), the
   ISA clocks the value's 16 bits first and fails after them (64). TV:
   "cut t0 @0: line 178/178/177: 64 slots (ISA) vs 48 (IR)". The e2e
   mdio test FAILs too (pin change #452, interval 4087 for 12), not
   traced to this yet. **Fixed** (r4-tvfix, see L).
I. **TV limit, likely** (r4-int; PROVED in the survey), sent: "cut
   t0.loop22 @56: ISA reaches 71, IR state t0.loop64": at a nibble's
   skip loop the ISA's choice of the next nibble reads a register
   (r0, fresh at the cut) that the lowering derived from num_nibbles
   before the loop; the IR's choice reads the param, so a pair with
   num_nibbles = 0 (excluded at the entry by Bad_config) is
   satisfiable. Needs a relation between a location and params at loop
   cuts (the loop-head Houdini relates loop comps only). TV_XFAIL; the
   e2e sent tests PASS.
C. **Compiler, timing** (a deviation TV assumes away): a stream without
   ~else_ lowered to OUTC waits for its host word where the DSL's rule
   says an underrun sends 0s; streams lowered to POP? send 0s. On a
   slow host an OUTC line stops for a word (the port flags under / late)
   instead of sending a 0 word.
D. **Race, assumption-dependent** (POP? of a word over 16 bits, i2s
   audio_tx): the word's entries are popped with two POP?s. The channel
   counts whole words (channel_props: a word is held once whole), so
   when the first POP? finds a word the second gets its rest. But when
   the first finds none (an underrun: 0s) and the host completes a word
   before the second, the second takes that word's first entry, and the
   stream is out of step by one entry from then on. TV assumes a POP?
   after a word's first answers as the first did. Fix: one test (CHK or
   the first POP?'s P) and a branch around the second POP.

RTL bugs found by layer 1 (all in the decoder, hw/src/bdecode.ml, fixed,
each with a regression in hw/test/test_bdecode.ml that fails on the old
decoder; no ISA or encoding change; barrel variant C: 230 839 -> 230 398
um2, longest path 7.08 -> 7.15 ns). Each is a word `Bisa.decode_a`
defines that bdecode read otherwise; the compiler does not emit them,
so no compiled image changes:

E. INC with aux bit 1 (nr, OUT / IN only): bdecode took the count from
   rs's register. Counterexample: 0x9ea5f077 (INC ch5, p9, 8 with aux
   0111).
F. IN with aux bit 0 (OUT's at; IN ignores it) and nr: the rs read was
   dropped from the RAW mask, so in variant C a late result (CRC, LD) of
   rs in X did not make D wait. Counterexample: CRC r2:r3 in X, `IN r1,
   p19, r2 msb` (0x84cfc727) in D.
G. CIN (IN on a pseudo-port) ran IN's alignment (msb, nr, n) on the
   entry's word; decode_a: r := the word as it is. Counterexample:
   0x86ebd9c4 (CIN r5, c2 cnt with aux msb, n 3).
H. INS, I form: the merge reads rd (rb_read = rd) but the RAW mask took
   rd only in the R form; a late CRC of r3 in X, `INS r3, r5, #0x5644`
   in D: INS merged into the old r3 (0xa74, spec 0x5477).
I. SEL, I form: sel_c was `~imm_bit & imm[0]`, so the I form always
   selected on Z; bisa.ml: aux = imm16 in both forms, aux bit 0 picks C
   (the I-form aux divergence r4-single fixed in decode_a, here on the
   RTL side). Counterexample: `SEL r0, r0, #0xb6c1` (0x4003b6c1).

Harness findings (not RTL): DRV aux 1:0 = 3 is undefined (Bisa_step.
encodable excludes it); an OUT that neither drives, keeps nor sends a
segment does not use its word (Bisa.effects); POP? on an empty channel
reads the data SRAM and drops the word (allowed: an extra read has no
effect).

### All boards (TV coverage survey)

Round-4 survey, r4-tv2 (`JS_TV_MAX_PATHS=2000`, TV_TIMEOUT 600 s, 8 at
a time on a 16-vCPU GCE c2d; 48 certificates, every board jsc
compiles). Before (r4-tv on dsl-v4, d0f9eb0): 30 PROVED,
4 REFUTED, 2 STUB, 10 timeouts, 2 without a verdict (killed: out of
memory). After: **31 PROVED, 7 REFUTED, 10 STUB, no timeout, every
instance a verdict** (the slowest, lin, 534 s). Every REFUTED is a
compiler bug (below: F, J, K, L, M, N, O; all TV_XFAIL); modbus/master
is PROVED (the 8N2 / 8E1 loop heads mapped by frame). A STUB names
what was not checked: a budget (`IR forks`, `ISA heap / paths /
steps`, `past the deadline`) or an unmodelled form. `make prove` runs
TV over all of them (verif/tvgate.sh; STUB is reported, not failing).

What r4-tv2 added to TV: the IR side bounded like the ISA side (a fork
budget `JS_TV_IR_MAX_FORKS`, a deadline `JS_TV_DEADLINE`, default 70 %
of the per-instance timeout, and a heap bound `JS_TV_MAX_HEAP_MB`,
default 80 % of RAM over the jobs; each ends a cut as a bounded STUB,
not a kill); IR loop cuts at Barrel_lower's bit-loop heads (cert
`bitrun`: Irsem runs a field's bits as a counted loop over the shifted
word, cut where the ISA's loop head is, so Houdini's loop relations
hold on both sides); branch-arm merging in Irsem (arms whose events
have one shape join as one state with muxed values); loop heads tagged
by frame (cert `loop t k a tested tag`, `c8N2` / `c8E1`, so modbus's two
character loops map to their own IR loops; r4-tvfix dropped the tag for
dsl-v4's pre-order places, 57eaaf9 / 3bf68bf, see bug E); the software hunt (cert
`shunt`) and DBNZ-chained long timers (ADDT; WAIT) summarised on the
ISA side; host FIFO entries masked to the channel's width; Smt's
extract memoised (hdlc's ISA hang was exponential re-extraction over a
DAG) and `x + x` folded.

| board | instance | before | after | time |
|---|---|---|---|---|
| biss | encoder_master | TIMEOUT 600.0s | REFUTED: bug J (receive `~bits` ignored) | 38.4s |
| can_fd | can_fd_node | TIMEOUT 600.0s | STUB (IR forks, ISA heap / paths at 434, 68) | 98.3s |
| cec | cec_device | TIMEOUT 600.0s | REFUTED: bug N (pulse readback compares the word) | 0.2s |
| dali | monitor | REFUTED 544.9s | REFUTED: bug K (stream ~count wraps / pushes past it) | 0.1s |
| dmx512 | transmitter | PROVED 0.0s | PROVED | 0.0s |
| dshot | esc_driver#1 | PROVED 0.1s | PROVED | 0.1s |
| dshot | esc_driver#2 | PROVED 0.1s | PROVED | 0.1s |
| dshot | esc_driver#3 | PROVED 0.1s | PROVED | 0.1s |
| dshot | esc_driver#4 | PROVED 0.1s | PROVED | 0.1s |
| dshot_bidir | esc_driver_bidir#1 | PROVED 5.3s | PROVED | 5.8s |
| dshot_bidir | esc_driver_bidir#2 | PROVED 5.4s | PROVED | 5.9s |
| dshot_bidir | esc_driver_bidir#3 | PROVED 5.3s | PROVED | 5.8s |
| dshot_bidir | esc_driver_bidir#4 | PROVED 5.3s | PROVED | 5.7s |
| ethernet | eth_rx | REFUTED 0.1s | REFUTED: bug F | 0.1s |
| ethernet | eth_tx | PROVED 0.1s | PROVED | 0.1s |
| hdlc | hdlc_receiver | TIMEOUT 600.0s | STUB (IR: stream ~count without ~until) | 136.0s |
| hdlc | hdlc_transmitter | TIMEOUT 601.8s | STUB (loop13: IR forks, ISA paths) | 33.6s |
| i2c_pair | i2c_node#1 | PROVED 0.9s | PROVED | 1.0s |
| i2c_pair | i2c_node#2 | PROVED 0.9s | PROVED | 1.0s |
| i2s_master | audio_clocks | PROVED 0.0s | PROVED | 0.0s |
| i2s_master | audio_rx | PROVED 0.0s | PROVED | 0.0s |
| i2s_master | audio_tx | PROVED 0.0s | PROVED | 0.0s |
| i2s_slave | audio_rx | PROVED 0.0s | PROVED | 0.0s |
| i2s_slave | audio_tx | PROVED 0.0s | PROVED | 0.0s |
| ir_nec | ir_rx | TIMEOUT 600.0s | STUB (a 20-bit wait ~elapsed; time is 16 bits) | 0.0s |
| ir_nec | ir_tx | TIMEOUT 600.2s | STUB (a CIN stamp re-read at 115) | 0.1s |
| jtag | jtag_host | PROVED 41.4s | PROVED | 29.3s |
| lin | lin_node | TIMEOUT 600.2s | STUB (a 19-bit wait ~elapsed) | 534.2s |
| mdio | mdio_controller | REFUTED 0.1s | REFUTED: L (data word queued before the TA test) | 0.1s |
| modbus | master | REFUTED 1.8s | PROVED | 0.2s |
| onewire | onewire_master | TIMEOUT 600.1s | STUB (obligations past the deadline) | 483.9s |
| probe_and_can | can_node | UNKNOWN 478.4s | REFUTED: bug O (ACK delimiter IN with no RX item) | 120.9s |
| probe_and_can | swd_host | PROVED 0.2s | PROVED | 0.2s |
| ps2 | keyboard_device | PROVED 0.1s | PROVED | 0.1s |
| qspi | flash_reader | PROVED 0.0s | PROVED | 0.0s |
| sd | sd_host | TIMEOUT 600.1s | REFUTED: bug M (PCFG on a repeating word) | 485.3s |
| sent | sent_transmitter | PROVED 0.2s | PROVED | 0.2s |
| spi_ctrl | spi_controller | PROVED 0.0s | PROVED | 0.0s |
| spi_pair | spi_target#1 | STUB 0.2s | STUB (IR fuel) | 0.6s |
| spi_pair | spi_target#2 | STUB 0.2s | STUB (IR fuel) | 0.6s |
| uart | receiver | PROVED 0.0s | PROVED | 0.0s |
| uart | transmitter | PROVED 0.0s | PROVED | 0.0s |
| uart_proxy | glitcher | PROVED 0.0s | PROVED | 0.0s |
| uart_proxy | receiver | PROVED 0.0s | PROVED | 0.0s |
| usb_ls | usb_device | UNKNOWN 185.4s | STUB (ISA heap; IR forks) | 235.6s |
| wiegand | wiegand_reader | PROVED 0.2s | PROVED | 0.2s |
| ws2812 | strip#1 | PROVED 0.1s | PROVED | 0.1s |
| ws2812 | strip#2 | PROVED 0.1s | PROVED | 0.1s |

New compiler bugs (counterexamples from TV):

K. dali/monitor, `stream ~until ~count:size` (2-bit count): the ISA
   pushes every byte and counts in 16 bits (4 bytes give size 0); the
   DSL saturates the count at 3 and reads, without pushing, the rest.
   TV: "cut t0.loop3 @12: steps differ ... ISA push, IR none", inputs
   L1.rem = 11 (the count full). **Fixed** (r4-tvfix, barrel_lower
   stream: a count var under 16 bits saturates at its top, BEQI on it
   before the INC / PUSH, the words past it read by a plain IN; such a
   stream is not paired): TV PROVED (4 cuts, 8+8 paths). Tests:
   compile/test (the guard), dsl/interp/test dali_long (4-byte frame:
   3 bytes, size 3). Open: dali_long FAILs in the e2e before the count
   matters, a port overrun at the first data bits (cycle 126003): the
   monitor's software 1-bit hunt (`~hunt:vdd`) leaves its repeating
   1-bit RX word current and the stream's 8-bit item is queued behind it
   (the class of r4-fuzzfix's D2, whose fix covers a single 1-bit read,
   not a hunt loop; the dali monitor had no e2e before: the board's
   controller does not compile). biss's e2e overrun (docs/flow.md) may
   be the same.
J. biss/encoder_master, `field position ~bits:position_bits` on a
   receive: barrel_lower's Field receive ignores the run-time `bits`
   and clocks the full width (34 slots). TV: "cut t0 @0: line -/442/441:
   34 slots (ISA) vs 0 (IR)", param#444 (position_bits) = 0, rx#0 = 1,
   rx#1 = 0; for any bits < 32 the ISA reads nE / nW / CRC as position.
   **Fixed** before r4-tvfix, by 1e3d81e (r4-skip's run-time width field
   receive, rt_field_rx; in dsl-v4 via r4-int-lang, not in r4-tv2's
   base): read_ssi and the BiSS frame now read position_bits bits by a
   counted bit loop. e2e ssi (position_bits 13) PASS. TV on the merged
   tree: MEMORY (killed at 528 s on c2d-standard-16, and locally), no
   verdict; out of TV_XFAIL (a refutation now is a new finding).
L. (= H) mdio/mdio_controller, a read: the data word (`OUT p0, r0, 16 keep`
   at 18) is queued before the TA bit is tested (CMP at 19, BNZ to
   PABORT; FAIL). On a failed TA (rx#15 = 1, no PHY) the port clocks
   MDC past where the DSL fails (TV counts the 16: 32 slots vs 16; the
   hardware's PABORT cuts it short). param#182 (no_preamble) = 1.
   Owner decision: read-ahead as timing, or fail before the word.
   **Fixed** (r4-tvfix) as read-ahead: without the hoist mdio has no
   slot count at all (image "slots > 8"), so the word stays queued
   ahead, and the ~else_ block waits for it to become current (`WAIT
   txr`) before its PABORT. That also fixes the wire: the PABORT at the
   TA's result cut the TA bit's MDC high to 8-9 cycles of 12 (the e2e
   mdio FAIL at #225, cycle 3084: now passes it; the next divergence,
   #322, is the bench PHY answering the open-loop interpreter's poll
   during the RTL's absent-PHY read, "open-loop ref differs"). TV
   models the abort (TV assumptions, the word queued ahead): PROVED.
   e2e regression `mdio_absent` (strict, 2 cycles: FAILs without the
   WAIT, interval 9 for 12).
M. sd/sd_host: "cut t0.m0.s1 @236: the ISA blocks for ever: 457 PCFG
   p0, x127, r0: ... a repeating word is current": the CMD port's
   repeating RX word (261 `OUT p0, r5, 1 keep rep`) is not stopped
   before the DAT busy check's PCFG, which waits for idle (bug A's
   class). **Fixed** (r4-tvfix, barrel_lower wait_send_end: stop_rx on
   the send's port before its wait for idle; one PABORT, in init's R1b
   busy; no other board's code changes). TV then: STUB, no refutation (bounded paths past the
   deadline, and `WAIT 88, 32`, T or rxv p0, unsupported), off
   TV_XFAIL.
N. cec/cec_device (barrel_lower soft_pulses_tx, the monitored /
   arbitration readback): `RDP tr, p; CMP tr, src; BNZ fail` compares
   the pin with src, the word after its SHR (the bits left and the
   end marker), not the bit sent (C). So every monitored pulse bit
   but the last fails. TV: "cut t0.m0.s1 @321: steps differ at step 5
   (ISA 7 steps, IR 17)": initiator 0xF (v380.7 = 1111...), the ISA
   FAILs (565 PABORT; FAIL) after the first bit, the DSL sends all 4.
   Fix: compare with the bit (SETC before the SHR's carry is lost).
   **Fixed** (r4-tvfix): each symbol's readback compares with its own
   bit (`CMP tr, #0` / `#1`, the peephole's BNEI); test_barrel "cec:
   the pulse readbacks compare with the bit sent". TV still refutes
   cec, now on N2.
N2. **Compiler, open** (r4-tvfix), cec/cec_device: an arbitration on a
   pulse line is lowered as a monitored check: a 1 sent and a 0 read
   runs Fail 0, where the DSL makes it a loss (won := 0, the rest of
   the frame a receive; proto.mli). TV: "cut t0.m0.s1 @288: steps
   differ at step 5", v380.7 = 0x8000 (initiator bit 1), smp@4 = 0: the
   ISA stops after the bit, the IR goes on. A 0 sent and a 1 read in
   the region also runs Fail 0, not the enclosing monitored's else_.
   Needs a lost handler for software pulse lines (the frame from the
   lost bit on through soft_pulses_rx, the field's bits sent so far
   kept). TV_XFAIL.
O. probe_and_can/can_node, a received frame's ACK: 187/190 `OUT p15,
   r0, 1 tx msb` (the ACK, no keep) then 191 `IN r0, p15, 1 msb` (the
   ACK delimiter) with no RX item queued: "cut t0.m0.s3 @71: the ISA
   blocks for ever: 191 IN ... no result will come (no keep word
   queued)" on every frame that reaches the ACK.
   **Fixed** (r4-tvfix): a receive's by_receiver bits are TX items,
   which end the repeating RX item, so the read after them queues its
   own (`OUT p15, r0, 1 keep rep` before the delimiter's IN; can_fd's
   ACK delimiter after `by_receiver [ field ack_tail ]` the same);
   test_barrel "no IN right after a TX item". TV (r4-tvfix, local, 600 s,
   deadline 420): STUB, no refutation (the paths it reached PROVED,
   20820 + 6, 268 s; IR forks and ISA heap bound at t0.m0.s2/s3); out
   of TV_XFAIL.
P. **Open** (r4-tvfix, on dsl-v4 4f56c9f), sd/sd_host: "cut t0 @0:
   steps differ at step 2 ... IR: hold; hold; hunt 79/79/78" at CMD8's
   response (`receive sd_cmd ~hunt:gnd ~within:n_cr ~else_:[hcs :=
   gnd] r7`): the ISA reads the start bit as one slot (`OUT p0, 1 keep
   rep; OUT p0, 6 keep rep; IN r1, p0, 1; BNEI r1, #0, FAIL`, port mode
   0, no hs), the IR hunts for it within N_CR. The same with
   JS_BARREL_RX1_SINGLE=0 (not D2) and without the r4-tvfix fixes; the
   5462b7e image's hunt code is the same, so its TV likely bounded this
   path out. Not traced: a compiler bug (a ~within hunt on our clock
   lowered as one bit) or a TV model gap. sd is > 8 slots on 4f56c9f
   (does not fit). TV_XFAIL again.

r4-tvfix all boards (GCE c2d-standard-16, TV_TIMEOUT 600, 48 instances;
r4-tv2's own run: 31 PROVED, 7 REFUTED, 10 STUB):

| step | PROVED | REFUTED (XFAIL) | REFUTED new | STUB | TIMEOUT / MEMORY |
|---|---|---|---|---|---|
| merge r4-tv2 into dsl-v4 5462b7e | 30 | 5 (eth_rx, dali, mdio, sd, cec) | 1 (sent, TV limit I) | 9 | 1 (can_node) / 2 (biss, hdlc_receiver) |
| + J-O fixes, dsl-v4 4f56c9f, level-first TV rule | 32 | 3 (eth_rx, sent, cec N2) | 1 (sd, P) | 12 | 0 / 0 |

Per board, merge -> final: dali, mdio PROVED (K, L); can_node TIMEOUT
-> STUB (O); biss MEMORY -> STUB (J was fixed by 1e3d81e; on r4-tv2's
biss image this TV still refutes J); hdlc_receiver MEMORY -> STUB; sd
XFAIL (M) -> REFUTED (P); cec XFAIL on N, then on 4f56c9f at t0.m0.s0
@4 (D8's level-first read, a TV rule now), now on N2. The sent
refutation is the lowering's (this TV proves r4-tv2's sent image). On
c2d-standard-8 (8 jobs) biss and hdlc_receiver are still killed
(MEMORY: the heap bound is checked too late).

Gaps (TV claims nothing there): an ISA path with no IR partner is not
reported; a software hunt is summarised from its shape (acc init 0
could match early); hunts with ~within or NRZI are not summarised; time
is 16 bits (a wider wait ~elapsed is STUB: ir_rx, lin); IR `stream
~count` without `~until` is STUB (hdlc_receiver).

What turned the stubs and timeouts into proofs: pulse lines and OUT seg
(dshot, dshot_bidir, ws2812), NRZI fixed in Irsem (dshot_bidir), loop
cuts with the ISA stopping at loop heads (qspi, sent, jtag, dmx512),
lanes ports' raw IN (qspi), the tx pin level fixpoint (jtag), wait
~elapsed (wiegand), the CRC state's reflected relation at loop heads
(eth_tx with 7b9ca6d). The round-4 r4-tv timeouts went into the IR side
(Irsem's exploration, which the path bound did not limit): r4-tv2's
bounds and cuts above.

Mutants (`tv -mutants`, the new features): qspi 33 / 36, sent 127 /
146, wiegand 43 / 54 refuted; dshot#1 timed out at 900 s with the
survivors listed so far, dshot_bidir and ws2812 timed out. The survivors
are equivalent or outside TV's claim: `MOV rX, rX` (the mutator's
no-op), PCFG timing constants (LDI / CMP / SEL / SHR / SUB of a
half-period: timing is the barrel checker's), the register of a
released OUT with no tx (`last`, its value unused), the width of a raw
IN on a lanes port (raw is q whatever n), `SHR r0, r0, #1 -> #0` (the
bit loop never ends: STUB, not refuted). Open: wiegand `CMP r0, #0 ->
#1; BNZ -> BZ` at 3-4 and 14-15 survive, not looked at.


Round-3 re-survey (tv-fix, `JS_TV_MAX_PATHS=2000 verif/tvall.sh CERTS 60
6`, 48 certificates): 16 PROVED, 3 REFUTED (i2c_node#1/#2 bug B,
jtag_host bounded), 23 STUB, 6 timeouts. Against TV before the fix on
the same certificates (12 / 10 / 20 / 6): the pins' rest at DONE / FAIL
turns spi_ctrl/spi_controller and uart_proxy/glitcher PROVED and
modbus/master, onewire/onewire_master, qspi/flash_reader from REFUTED to
STUB; the armed receive turns uart/receiver and uart_proxy/receiver
PROVED; none got worse. The table below is the older run's.

`verif/tvall.sh CERTS [TIMEOUT] [JOBS]` runs TV on every certificate jsc
writes (`jsc -target barrel-a -cert CERTS`, no board names: all). Per
instance, the result is one of:

- PROVED;
- REFUTED, with the first counterexample;
- STUB: some paths use what TV does not model yet, so those paths are
  unchecked (the report lists which);
- timeout.

Survey of this run: `JS_TV_MAX_PATHS=2000 verif/tvall.sh _build/certs
300 6` (6 at a time on 8 cores, so the times are loaded ones). 45
instances: 12 PROVED, 5 REFUTED (all compiler bugs A and B), 23 STUB, 5
timeouts. Four instances jsc does not compile, so they have no
certificate: dali/controller, dmx512/receiver, ir_nec/ir_tx,
lin/lin_node (held condition entries chained more than 4 deep).
"bounded paths": some ISA paths were cut by the path bound (loops over a
run-time count), so those are unchecked as well.

| board | instance | result | time |
|---|---|---|---|
| biss | encoder_master | REFUTED: bug A (PCFG on a repeating word: the thread blocks); bounded paths | 11.4 s |
| can_fd | can_fd_node | timeout (300 s; path explosion) | >300 s |
| cec | cec_device | STUB: pulses lines, wait ~elapsed, ISA OUT seg; bounded paths | 6.6 s |
| dali | monitor | STUB: stream with ~until / ~count / ~into, ISA WAIT on a port rxv (source 47); bounded paths | 3.4 s |
| dmx512 | transmitter | STUB: stream ~words run-time; bounded paths | 135.7 s |
| dshot | esc_driver#1 | STUB: pulses lines, ISA OUT seg | 0.7 s |
| dshot | esc_driver#2 | STUB: pulses lines, ISA OUT seg | 0.5 s |
| dshot | esc_driver#3 | STUB: pulses lines, ISA OUT seg | 0.4 s |
| dshot | esc_driver#4 | STUB: pulses lines, ISA OUT seg | 0.6 s |
| dshot_bidir | esc_driver_bidir#1 | STUB: pulses lines, ISA OUT seg | 0.6 s |
| dshot_bidir | esc_driver_bidir#2 | STUB: pulses lines, ISA OUT seg | 0.4 s |
| dshot_bidir | esc_driver_bidir#3 | STUB: pulses lines, ISA OUT seg | 0.5 s |
| dshot_bidir | esc_driver_bidir#4 | STUB: pulses lines, ISA OUT seg | 0.6 s |
| ethernet | eth_rx | STUB: stream with ~until / ~count / ~into, ISA WAIT on a port rxv (source 47) | 0.4 s |
| ethernet | eth_tx | STUB: stream ~words run-time; bounded paths | 170.2 s |
| hdlc | hdlc_receiver | STUB: stream with ~until / ~count / ~into; bounded paths | 6.5 s |
| hdlc | hdlc_transmitter | timeout (300 s; path explosion) | >300 s |
| i2c_pair | i2c_node#1 | REFUTED: bug B (lost-arbitration handler reads 15 slots, the frame has 8) | 0.8 s |
| i2c_pair | i2c_node#2 | REFUTED: bug B (lost-arbitration handler reads 15 slots, the frame has 8) | 0.6 s |
| i2s_master | audio_clocks | PROVED | 0.6 s |
| i2s_master | audio_rx | PROVED | 0.4 s |
| i2s_master | audio_tx | PROVED | 0.6 s |
| i2s_slave | audio_rx | PROVED | 0.4 s |
| i2s_slave | audio_tx | PROVED | 0.7 s |
| ir_nec | ir_rx | STUB: wait ~elapsed | 0.4 s |
| jtag | jtag_host | STUB: field ~bits run-time, skip of a run-time count, ISA a run-time bit count; bounded paths | 104.6 s |
| mdio | mdio_controller | PROVED | 1.1 s |
| modbus | master | STUB: stream ~words run-time; bounded paths | 35.0 s |
| onewire | onewire_master | STUB: pulses lines, ISA OUT seg | 0.5 s |
| probe_and_can | can_node | timeout (300 s; path explosion) | >300 s |
| probe_and_can | swd_host | PROVED | 0.6 s |
| ps2 | keyboard_device | PROVED | 0.5 s |
| qspi | flash_reader | STUB: skip of a run-time count; bounded paths | 26.7 s |
| sd | sd_host | timeout (300 s; path explosion) | >300 s |
| sent | sent_transmitter | STUB: skip of a run-time count; bounded paths | 1.1 s |
| spi_pair | spi_target#1 | PROVED | 0.4 s |
| spi_pair | spi_target#2 | PROVED | 0.2 s |
| uart | receiver | REFUTED: bug A (PCFG on a repeating word: the thread blocks) | 0.4 s |
| uart | transmitter | PROVED | 0.3 s |
| uart_proxy | glitcher | PROVED | 0.3 s |
| uart_proxy | receiver | REFUTED: bug A (PCFG on a repeating word: the thread blocks) | 0.4 s |
| usb_ls | usb_device | timeout (300 s; path explosion) | >300 s |
| wiegand | wiegand_reader | STUB: wait ~elapsed | 0.4 s |
| ws2812 | strip#1 | STUB: pulses lines, ISA OUT seg | 0.4 s |
| ws2812 | strip#2 | STUB: pulses lines, ISA OUT seg | 0.3 s |


## Known TV incompleteness (false alarms; a refutation is not always a bug)

History: TV was removed at W10c (cc's own limits: docs/studies/certify.md).

Fixed in this round: relational invariants (var = param / var = var, the
IR-side Houdini above: i2s_master/audio_clocks PROVED), wide words
popped in pieces (one step, i2s audio_tx PROVED), lines sharing a port
(ps2 PROVED), WAIT / EVT sources named by condition.

Left:

- **Path explosion** (partly fixed: loop-head cuts and merging, above).
  A loop over a run-time count (a stream of
  `~words:n`, a CRC'd byte loop, a stuffed frame) forks per iteration on
  both sides; TV unrolls it until the path bound (`JS_TV_MAX_PATHS`,
  default 20000; the survey uses 2000) and the paths past it are
  reported as bounded. No refutation comes from this, only coverage
  lost. Fix: summarise such loops (a loop invariant at the loop head:
  the certificate could name loop heads as cuts, with the IR's loop
  node as their partner).
- **Timing-shaped differences** are not compared: when a released slot
  falls on a split line, when a held time ends, a cond entry's
  threshold. The barrel checker owns them.

## Stubs: what is not modelled yet

The TV and IR entries are the old chain's (removed at W10c).

- Modelled in round 4 (above): pulse lines and OUT seg, `wait
  ~elapsed`, streams with ~until / ~count, run-time field widths, skips
  and word counts, OUT / IN of a run-time count, STX (constant index),
  WAIT on a port's rxv source.
- IR: streams with ~into.
- ISA: STX with a run-time index, PSTAT's timing bits (fixed at the
  contract's values).
- A mutant that never terminates (ws2812 `SHR r0, r0, #1 -> #0`: the bit
  loop never ends) is STUB (bounded paths), not refuted: TV checks
  paths that reach a cut; it is not a termination proof.
- A path that uses any of these reports STUB with the list. The rest of
  the instance is still checked.
- TV ~on cuts: TV cuts at handler addresses, but on the IR side ~on
  firing is not explored (`oracle.cuts = false`). An ~on taken at an
  arbitrary point is checked by the spec layer only.
- Layer 1 (barrel_isa_props.ml): the host protocol for start / stop,
  encodable words (`Bisa_step.encodable`), bchan's t_ok answers a request,
  and ~on fire promptness is not checked (soundness only). The other
  chip blocks (tports, bchan, cond, sched) are free inputs there; their
  own formal/*.sby and the chip miter (verif/e2e_hw) cover them.
- CAN: frame monitors check named frames against every single-bit
  error (the bound column), not all frames: symbolic stuffing forks per
  bit. A summary of a stuffed region (its run state as a loop
  invariant) would lift this.

## How to add a protocol monitor

1. Write the program and its registry line (dsl/README.md).
2. Add a subject to `Core_frames.subjects` (`Core_frames.subject`: name,
   the process, the transaction, the bound in words, fuel, after how
   many host words a path ends, its lines and channels; optionally cuts,
   stop blocks, `restrict` / `pop_restrict` (a run-time count's bound),
   `zip`, `start`, `states`, `slots`), and the monitor to
   `Core_frames.monitors`. A bus protocol run concretely (CAN):
   `Core_frames.Wire`.
3. Write the monitor in frames.ml from the standard, not from the
   program: a function `path -> (claim name, 1-bit term) list` over
   Frame_tok's tokens (verif/spec/frame_tok.ml). Put assumptions about
   physics in `~assume`.
4. Make one deliberate error in the monitor under `Frames.mutant`, so the
   teeth check has something to refute.
5. Run it: `core_frames_main.exe NAME`; `-dump NAME` prints every path's
   tokens.
6. Layer 2 needs no per-protocol work: the registry line enrols the
   program in `make certify`.

## Running

```
make certify                    # layer 2: cc on corec's certificates; CERTIFY_BOARDS=..., CERTIFY_TIMEOUT=s
make prove                      # layer 3 (spec_main: core frames, lines); JS_SMT=z3|bitwuzla|cvc5|yices|boolector
make formal-isa                 # layer 1: ISA_TASKS=ADD_r ..., ISA_JOBS=2; or verif/hw/isa_grid.toml on GCE (burst sweep)
make formal-chip                # composition: chip miters (verif/e2e_hw/README.md)
make eqy                        # gates vs RTL (verif/eqy/README.md)
cc CCERT ...                    # layer 2 on certificates (corec -cert DIR)
spec [lines] [core]             # layer 3 (verif/spec/spec_main.ml)
core_frames [-dump NAME] [NAME ...]   # 3a (verif/spec/core_frames_main.ml)
JS_LINES=uart,spi spec lines    # a subset of the line lemmas
```

Solvers: z3 is the default. bitwuzla, cvc5, yices-smt2 and boolector
also work through the same incremental pipe (verif/lib/smt.ml), from
~/.local/opt/oss-cad-suite/bin.

## Line lemmas (this run)

`spec lines` (verif/spec/lines.ml, Line_uart), from `make prove`. Each
lemma is at the cycle level against an adversarial waveform; "teeth"
rows check a bound just past the claimed limit fails. The whole layer
takes about 21 minutes, almost all of it uart/g4 and g6 (the pad
filters); `JS_LINES=uart/rx,uart/tx` runs a subset.

| lemma | result | claim | time |
|---|---|---|---|
| uart/rx | PROVED | every char's sampled bits = sent; stop read < next fall | 1.5 s |
| uart/rxbmc | PROVED | sampled start/data/parity/stop = sent bits | 9.3 s |
| uart/rx64 | PROVED | every char's sampled bits = sent; stop read < next fall | 1.3 s |
| uart/rxlim | PROVED | tolerance at +/-2.8% (the limit) | 12.0 s |
| uart/rxlim | PROVED | teeth: fails at +/-2.9% (2 chars misread) | 3.7 s |
| uart/rxlim64 | PROVED | tolerance at +/-4.1% (the limit) | 14.5 s |
| uart/rxlim64 | PROVED | teeth: fails at +/-4.2% (2 chars misread) | 9.4 s |
| uart/tx | PROVED | 16550-style receiver decodes exactly our bits | 0.2 s |
| uart/txbmc | PROVED | 16550-style receiver decodes exactly our bits | 13.0 s |
| uart/tx64 | PROVED | 16550-style receiver decodes exactly our bits | 0.2 s |
| uart/txlim | PROVED | 16550-style rx, tolerance at +/-2.9% (the limit) | 1.7 s |
| uart/txlim | PROVED | teeth: fails at +/-3% (rx in stop at next start) | 0.2 s |
| uart/cyc | PROVED | per-cycle and positional samplers agree | 6.4 s |
| uart/g1 | PROVED | finding: 1-cycle glitch in a char flips a read bit | 0.2 s |
| uart/g2 | PROVED | finding: 1-cycle glitch in idle = false start | 0.1 s |
| uart/g3 | PROVED | no filter: glitches off every place rx looks | 4.4 s |
| uart/g4 | PROVED | maj3 pad filter, 1-cyc glitches anywhere: tol at +/-1.7% (the limit) | 422.5 s |
| uart/g4 | PROVED | teeth: fails at +/-1.8% | 5.6 s |
| uart/g5 | PROVED | teeth: maj3 filter, a 2-cycle glitch breaks rx | 1.0 s |
| uart/g6 | PROVED | maj5 pad filter, glitches<=2 anywhere: tol at +/-0.5% (the limit) | 780.6 s |
| uart/g6 | PROVED | teeth: fails at +/-0.6% | 10.7 s |

