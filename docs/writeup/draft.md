# js-asic: a programmable protocol engine with checked pin deadlines

**Superseded in part (2026-12-29, c12e72e):** the abstract and sections
1-6 by overview.md, section 6 by verification-chain.md, section 11 by
limitations.md. Sections 7-10 and the appendix are still this draft's,
and stale where they cite the study machine, variants A/B or 0/29 e2e.

First draft, written at commit 6882734 (branch dsl-v4). The notation:
- **[TBD: source]**: a number that will change, and where its final value
  will come from.
- **[DEP: ...]**: a section or sentence that depends on unfinished work.
- **proven**: a formal proof (SBY, k-induction or bounded) passes.
  **tested**: tests or a differential check pass. **planned**: not built.

Every claim is listed in claims.md with its evidence.

---

## Abstract

js-asic is a Tiny Tapeout entry (IHP 130 nm CMOS5L, 8x4 tiles, a
1.21 mm² core, 60 MHz) that emulates wire protocols in software. A barrel
engine runs 8 hardware threads through one 4-stage pipeline. A static
8-entry slot table gives each thread a fixed share, so one thread's timing
never depends on another's. One timed port per pin does the work that no
instruction stream could do in time: shifting, exact edges, Manchester,
readback and arbitration, resync. Protocols are written in an OCaml-
embedded DSL. Its checker derives every pin deadline from the line
description, with no annotations, and computes the fewest slots each
process needs and whether a board fits the chip. The compiler emits a
program image that is loaded over SPI.

Today [TBD: _build/rev/summary.md] 28 boards (49 process instances, 35
distinct programs) build, check and compile. In the compiler's machine
model, [TBD: e2e] every instance fits the 1024-word program SRAM, and
46 of 49 reach their top speed within 8 slots. None runs on the RTL chip
yet (0/29 end-to-end, [TBD: make rev e2e]). Of 16 protocols written later
from their standards alone (held-out set 2), 12 reach their standard speed
in the checker. [TBD: held-out set 3, run on the RTL]. Cells and both SRAMs
take 59.5% of the core before layout, and the longest path is 6.6 ns
against 16.7 ns [TBD: post-PnR].

---

## 1. The problem

The chip must speak protocols nobody listed in advance. These range from
a 1.2 kbit/s DALI bus to 10BASE-T Manchester at 3 cycles a half-bit and
QSPI at 1-2 cycles a bit. It has 1.2 mm² of 130 nm silicon, a 60 MHz clock
from the host RP2350, and 20 free pins once the host SPI takes four.

Two obvious designs fail:
- **A CPU that bit-bangs.** At 60 MHz, a read-test-drive loop through the
  2-flop synchronisers and the output register takes at least about
  2k + 7 cycles a bit (tport.ml §1). That is too slow below about 23 cycles
  a bit at one instruction per 8 cycles. Its timing also depends on the
  code path, so no tool can promise a deadline.
- **One fixed controller per protocol.** It cannot handle a protocol that
  was not planned. Our first architecture, a set of microcoded protocol
  engines, could not even fit two engines on the die (§3.7).

## 2. Design goals and rules

| goal | what it means here |
|---|---|
| G1 flexibility | A new protocol is a program in the DSL, loaded over SPI. Nothing protocol-specific is frozen in silicon. |
| G2 exact timing | Pin changes land on stated cycles. The build rejects a program that cannot meet its line's deadlines, and says by how much. |
| G3 composition | Several protocols run at once. Each is checked alone; static slots and per-pin ports mean no interference analysis. |
| G4 verifiability | One small spec per layer (DSL semantics, IR, ISA, port contract), each layer checked against the one below. |

Three rules shaped every decision:
1. **Only what an instruction cannot react to in time goes into hardware.**
   Everything else is software, using more slots if needed (tport.ml §1
   gives the reason for each port feature).
2. **The frozen layers stay small.** The ISA and the port freeze at tape-out.
   The language, compiler and checker can change afterwards, because
   programs load over SPI.
3. **General mechanisms, never per-protocol blocks.** Each gap found by a
   held-out protocol is closed by a mechanism that serves a class of
   protocols (§8, minimal-changes.md §6).

## 3. Architecture

### 3.1 Overview

```
            host (RP2350) ── SPI: ui5-7, uo7 ──┐
                                               ▼
   ┌───────────── bchip (TT top) ───────────────────────────────────────┐
   │ host SPI target ── reg bus ─┬─ program SRAM 1P 1024x32 (140k µm²)   │
   │                             ├─ data SRAM 2P 1024x16 (155k µm²)      │
   │                             │    port A: threads  port B: host,     │
   │                             │    8 FIFO channels (rings), pages     │
   │                             └─ slot table, thread control           │
   │                                                                     │
   │  barrel: F │ D │ X │ W   8 threads, latch RF 8x16 per thread,       │
   │          ▲           │   ALU, CRC (X/W split), waits, ~on vectors   │
   │   events │           ▼ port ops (W stage)                           │
   │  20 timed ports (tport), one per pin:                               │
   │    uio0 lead (4 lanes) · uio1-7 · uo0-6 · ui0-4                     │
   │  pad synchronisers (2 flops each) · 4 chip-wide nets                │
   └─────────────────────────────────────────────────────────────────────┘
```

Figure 1 (to draw, figures.md F1). Source: hw/src/bchip.ml, docs/barrel-rtl.md.

### 3.2 The barrel engine

8 threads share one 4-stage pipeline: F (slot → thread, event and timer
checks, fetch), D (decode, register read), X (ALU, CRC steps 1-4, branch,
port/channel/memory request), W (CRC steps 5-8, write back, the port
command lands). Per thread: PC and LR (12 bits), flags, a timer compare T
(16 bits against a 16-bit time base), 8 registers of 16 bits (pairs for
CRC-32 and 32-bit times), a data page, and up to 4 `~on` vectors. The
register file and contexts are latch arrays, which saved about a sixth of
the area against flops in the earlier engine [TBD: barrel latch vs flop
A/B].

A blocked instruction (WAIT, IN with no data, OUT with no room, POP on an
empty channel) keeps its slot and re-checks at each of its issues. Freeing
slots dynamically, as XMOS does, would make one thread's rate depend on the
others, and the checker could not be exact.

### 3.3 Slot table and issue rule

The host stages an 8-entry table (cycle mod 8 → thread) and commits it.
The table applies whole at the next slot-0 cycle (proven: barrel.sby). A
thread with k slots, evenly spaced, gets an issue chance every 8/k cycles.

```
 table:  [T0 T1 T2 T3 T0 T4 T5 T6]     T0 has 2 slots (every 4 cycles), T1-T6 one each

 cycle    0   1   2   3   4   5   6   7   8   9
 F       T0  T1  T2  T3  T0  T4  T5  T6  T0  T1
 D           T0  T1  T2  T3  T0  T4  T5  T6  T0
 X               T0  T1  T2  T3  T0  T4  T5  T6
 W                   T0  T1  T2  T3  T0  T4  T5
```

Figure 2 (figures.md F2). Under rule A, T0's op issued at cycle 0 has left
W by cycle 4, so the op issued at 4 needs neither a hazard check nor
forwarding.

The issue rule is a generator parameter, and the RTL, the compiler and
the checker all take it from one shared definition (dsl/src/barrel_model.ml):

| sep(j, i): cycles from older op j's issue to op i's | A | B | C |
|---|---:|---:|---:|
| any (the interlock) | 4 | – | – |
| independent | – | 1 | 1 |
| i reads a word j writes | – | 3 | 1 |
| … and j is LD/LDX/POP/CRC | – | 3 | 2 |
| j is a control op or an `~on` entry | – | 3 | 3 |
| j a port/channel op, i a port user | – | 2 | 2 |

- A is a 4-cycle interlock (PTARM/XMOS style): at most one op per 4 cycles
  per thread.
- B is a scoreboard.
- C is B plus forwarding (FlexPRET's rules).

No branch prediction is used, so timing never depends on the direction a
branch takes. Area and paths are in §9. The choice of variant for tape-out
is open [TBD: owner decision after e2e; council-1 split].

### 3.4 Timed ports

There is one port per pin (hw/src/tport.ml; its spec is the file's top
comment, interface version 1). A port is a 16-bit shift register with one
item buffered ahead, plus a 12-bit timer with two phases (a: change to read,
b: read to next change). It also has the modes only hardware can do in time:
- clock edges from a synchronised net (clocked_by);
- Manchester TX/RX;
- open drain;
- readback compare and bitwise arbitration;
- resync (CAN SJW, hard sync);
- start on edge with re-arm (UART at 16 cycles a bit);
- edge timestamps;
- 4 lanes on one leader pin (QSPI).

The barrel talks to it in W with four commands: ITEM, CFG, STOP and CLR.

```
 thread writes item i (cycle w)      item i+1 must be accepted by c-2
        │                                    │
 pin ───┼──┬─[ bit0 ][ bit1 ] ... [ bitn-1 ]─┼─┬─[ item i+1 ...
        w  w+2: E_change (first level on the pin from w+3)
                                             c: item i's next E_change
```

Figure 3 (figures.md F3). The contract (tport.ml §3), which a thread must
keep and the checker must enforce:
- **Start:** an item written to an idle port in cycle w changes the pin at
  w+2.
- **Successor due:** the next item must be accepted by c−2.
- **Results:** a result must be taken before the next deposit.
- **A late thread never corrupts bits.** It sets a sticky flag (under or
  over), and the pin goes to its idle level.

`@T` turns a port write into a delay segment, so the next item's first
level is on the pin at exactly T. The instruction stream is coarse and the
pin is exact, as in N2HET's HR delays and XMOS's `@t`.

The pin classes follow TT's pins:

| ports | pins | class |
|---|---|---|
| 0 | uio0 | lead: everything + 4 lanes |
| 1-7 | uio1-7 | everything but lanes |
| 8-14 | uo0-6 | no od, no stamp; reads back its own output |
| 15-19 | ui0-4 | input only |

A port costs 8.2-9.7k µm² (§9).

### 3.5 Condition unit [DEP: planned; not in the RTL]

The DSL promises watched conditions: edges and levels of up to 4 inputs,
combined, optionally "held for t" (`stable`). Examples are I2C START/STOP,
CAN bus idle, the eth10 carrier and collision, and USB SE0. The RTL today
has only "the port's pin is low" as a pin event source (bdecode.ml). All
three council reviewers found this independently (council-1.md). The fix
the owner approved is a chip-wide condition unit. Each entry has selectable
inputs (synchronised pins, edges, other entries, chip-wide soft flags), a
LUT, an optional held-for counter and filter, and a sticky fired bit with a
stamp. It feeds the threads' event sources and the port nets. [TBD: design,
area, proof; council-1 estimates 15-25k µm²]

The other approved pre-freeze fixes are these [DEP: planned]:
- one ISA, so that compiler, checker and RTL decoder share bisa.ml;
- timing guards: an @T range/idle check in W, and a sticky `late` flag;
- a per-port prescaler for lines slower than 4096 cycles a phase;
- unassigned opcodes that FAIL instead of acting as NOPs.

### 3.6 Memory and host

| memory | macro | µm² | use |
|---|---|---|---|
| program | RM_IHPSG13_1P_1024x32 | 140k | 1024 instructions, shared by all threads; instances of one process share code |
| data | RM_IHPSG13_2P_1024x16 | 155k | port A: thread LD/ST/PUSH/POP; port B: the host. Pages, FIFO rings, a 1514-byte frame |

The 8 FIFO channels are rings in the data SRAM with hardware pointers
(bchan.ml; pointer properties proven, bchan.sby). The host protocol and
image format (bhost.ml, version 1) work in three steps:
1. load the program, data, rings, CRC table, pages and nets;
2. start each thread;
3. commit the slot table, so every thread begins in the same cycle.

After that, the host reads and writes params, results and FIFO windows
through the data SRAM. Whole transactions run on chip.

### 3.7 Design history

The first architecture was a set of microcoded protocol engines (a
sequencer, bit unit, CRC unit, ISA rev 3). It was built and verified: k-
induction proofs of the core and bit unit, and a co-simulation of 69 board
tests against the interpreter (commit bab64b6). But it was about 2.3x too
big. One std engine with its channels was about 97% of the die at 75%
density, and its first PnR missed timing by about 3.5x (59 ns against
16.7 ns) and failed detailed routing. The barrel replaces about 357k µm²
per extra process with about 39k per extra thread (barrel-study.md §5).
The DSL, IR, interpreter and board tests carried over unchanged. Only the
cost model and the back end changed. [Figure: area per process, old
against new; figures.md F9]

## 4. The DSL

A protocol is an OCaml file (dsl/src/proto.mli, v16). Everything with a
name is a top-level declaration:
- `let%pin`, `let%param`, `let%result`, `let%var`;
- the host FIFOs `let%from_host` and `let%to_host`;
- `let%transaction` (a list of steps the host starts);
- `let%process` (one thread);
- `let%program` (placement on the chip's pins).

Steps:
- `send` and `receive` of frames on a line;
- `hold` and `wait` (with `~timeout`, `~else_`);
- assignment, `branch`, `machine` / `goto` (the only loop), `fail`.

A line has a timing:
- `period` with a read point and resync;
- `clocked` (our clock) or `clocked_by` (theirs);
- `pulses` (symbols of segments).

A line also has a coding (NRZ, NRZI, Manchester), a drive (push-pull or
open-drain) and regions inside frames (`stuffed`, `crc`, `monitored`,
`arbitration`, `chars`, `by_receiver`, `hunt`, `stream`).

[Worked example to add: spi_target or uart, source → summary → slots and
words → image; TBD: pick the shortest file, dsl/examples/uart.ml]

Expressions are Hardcaml's combinational operators over the IR, so a
Hardcaml user reads them as usual. Mistakes the types cannot catch raise at
declaration time, i.e. at `dune build`. Examples are a param in a received
frame, a width mismatch, or a deadline the line cannot meet. dsl/neg/neg.ml
lists the rejected cases with their messages.

The control constructs are not new. `wait ~timeout ~else_`, `~on` machines
and `~within` are Esterel's `await`/`abort` with a time unit, and
`clocked_by` is a Lustre-style clock. What is specific is that the timing is
at cycle level and tied to a line's physical semantics (§5.2).

## 5. Compiler and checker

### 5.1 Compiler (compile/barrel_*.ml)

The IR is lowered to ISA A (hw/src/bisa.ml):
- frames become port items of up to 16 bits;
- timed steps become @T timers and waits;
- transactions become channel handshakes;
- machines become ON/OFF.

Then three passes run:
- a machine-level clean-up: value numbering, dead-op removal, store
  elision;
- an outliner for tails and CALL subroutines, which keeps timed code in
  place so timing traces stay upper bounds;
- a register-promotion search.

Two transforms address decisions that come within a bit:
- **The receive split.** spi_target decides on the command's first bit,
  then reads the rest. This took it from >8 slots to 1 at 6 MHz.
- **The early clock.** On our clock, the next released bit goes out before
  the test (SWD ACK).

Effect: the 35 distinct programs went from 11,114 to 8,380 words (−25%).
The largest, lin_node, is 1012 words [TBD: after the retarget to tport].

### 5.2 The checker: deadlines from the line semantics

The barrel target (`Proto.target`) runs the checker at build time
(dsl/src/barrel_model.ml). For each transfer at the line's top speed it
derives the deadlines from the line's timing and the port contract. Nothing
is annotated by hand:
- a send's word at bit `pos` is due at `start + pos·P`, accepted 2 cycles
  ahead, one item ahead;
- a receive's word must be read before the next deposit;
- a branch on bits just read must issue its next item in the room left. If
  no slot count can do that, the error is the separate "decision too fast",
  naming the slots it would need or the speed that fits;
- on a line we clock, a late item pauses the clock (a reported slowdown);
  on their clock it is an error.

Each op is costed at the issue rule's worst separation. Per process, the
checker finds the fewest slots at which every check passes. Per chip, it
checks Σ slots ≤ 8, threads ≤ 8, ports ≤ 20 [TBD: the checker still says
24], program words ≤ 1024, and the per-thread watch, flag and `~on` limits.

This is what XMOS's XTA does with hand-placed endpoints and `set required`
constraints. Here the constraints come from the protocol description, and
the tool also allocates the slots.

### 5.3 The one-sided bound (xcheck)

xcheck requires the checker's estimate to be at least the compiler's real
count for all 49 instances: slots per transfer and per instance, words,
ports, watches, flags, `~on` entries, and the same transfers and receive
splits. It passes for A, B and C (commit 7644d2b: 0 bounds broken). So the
checker never accepts what the compiled code would miss, as far as the
compiler's own timing model goes.

### 5.4 What is proven and what is checked

| statement | status |
|---|---|
| The port meets its contract (exact event times, no lost or duplicated bits, flags, pins) | proven at d=4, w=3, lanes off, sim storage (tport.sby). The shipped d=16, w=12, lanes and latch storage are not proven [TBD] |
| The checker's deadlines imply no port flag at run time | **not proven.** It is a cost model, bounded against the compiler (tested), which models a port with 32-bit FIFOs and hunt that differs from tport |
| The compiler's code meets the deadlines | checked by the compiler's own trace model (barrel_time.ml), not by running the code on the RTL [TBD: e2e] |
| Known soundness holes | runs between timed steps (minimal-changes §1); receive-then-work loops (heldout-2 gap 11); @T range, T aliasing, phases over 4095 cycles, uneven slots and W replay are not modelled (council-1 H3-H7) |

The write-up must not say "proven deadlines". The accurate wording is:
"deadlines derived from the protocol and checked at build time, with the
checker bounded against the compiler on every instance".

### 5.5 ISA A or B

B packs two ops in a 64-bit word. It needs 24% fewer words but 1.49x the
bits. It lowers the slot count in only 3 of 49 instances, and on the same
SRAM bits A fits more combos (barrel-isa-ab.md). It would also need a
second ALU and a 4-read, 2-write register file. We chose A: more slots are
cheaper than wider words.

## 6. Verification

Each layer has one spec, and each layer is checked against the one below
it. Figure 4 (figures.md F4) shows the chain with each link coloured by
status.

```mermaid
flowchart TB
  STD[protocol standard] -->|board tests by hand, partners; round trips| DSL[DSL program]
  DSL -->|build-time checker: deadlines, slots, fit| CHK{{checker}}
  DSL -->|reference interpreter, cycle-exact| INT[interpreter trace]
  DSL -->|compiler| ISA[ISA A program]
  CHK -.->|xcheck: checker >= compiler, 49 instances| ISA
  ISA -->|differential: lowered vs optimised code on an ISA interpreter| ISA
  ISA -.->|translation validation per program: planned| ISA
  ISA -->|e2e: image over SPI on the RTL chip vs interpreter trace| RTL[RTL bchip]
  RTL -.->|per-instruction RTL vs ISA, riscv-formal style: planned| ISA
  RTL -->|block proofs: tport, scheduler, channels, host SPI, pin share| RTL
  RTL -.->|gate-level sim, eqy: planned| GATES[gates / GDS]
  INT -.->|spec monitors + adversarial line model: planned| MON[monitors]
  RTL -.->|sigrok decoders, cocotb bus models: planned| ORA[independent oracles]
```

### 6.1 Reference interpreter and board tests (tested)

dsl/interp is a cycle-accurate IR simulator. It uses the checker's costs
and models pins, FIFOs, the host and VCD. Each board test runs against a
partner model, with cycles worked out by hand and checks taken from the
standard. At commit 9e1096f this was 28 boards and 559 checks [TBD: current
count]. There are loopback tests for UART, SPI, I2C, CAN (with
arbitration) and 1-Wire. Writing these tests found protocol bugs: the
Modbus start bits, the DShot bidir first bit, PS/2's ACK wait and LIN slot
timing (commit b85556d).

### 6.2 Block proofs (proven)

There are 11 SBY proofs (`make formal`) [TBD: list for the barrel top only;
some cover the old engine]:

| proof | what | depth/method |
|---|---|---|
| tport | the port against a reference model: event times, bits, flags, pins | k-induction, d=4 w=3 |
| barrel | scheduler: A has no two ops of a thread in flight; B/C stage registers carry exactly what was issued; C's forwarding mux against a word-level model; atomic table | prove, depth 20 |
| bchan | FIFO ring pointers | prove |
| host_spi, pin_share, fifo, crc | the host target, pin combination, FIFOs, CRC | k-induction |
| core, bit_unit, channel, channel_wide | the earlier engine | k-induction |

### 6.3 Per-instruction RTL vs ISA [DEP: planned]

The plan follows riscv-formal: a retirement trace per thread, and per-
instruction checks against an ISA step function generated from bisa.ml.
The scheduler's isolation proof lets each thread be checked alone with the
others unconstrained. This needs the one-ISA retarget first (§3.5).

### 6.4 The compiler (tested; validation planned)

barrel_check.ml runs the lowered code and the final code (after the
optimiser and outliner) on an ISA A interpreter, from every entry, with 24
seeded input streams. It compares the logs of port, channel, timer and
memory effects. This passes on all 49 instances. This is differential
testing, not validation. The planned step is certificate translation
validation, as in Necula and Rideau-Leroy [DEP]. At each block boundary,
the compiler emits the var → register/page map and the port-event trace,
and a small validator checks each block.

### 6.5 End-to-end on the RTL [DEP: ISA A decoder in the RTL]

`make rev` puts every board through the checker, compiler, image builder,
RTL e2e, formal and synthesis. In e2e, the compiled image is loaded into
the Cyclesim chip over its SPI pins. The board test runs with the
interpreter as the reference world, and the pin and host traces are
compared with stated tolerances (trace.ml). A revision can be cut only when
every board passes every step. Today: 0/29, because the RTL decoder still
decodes the study encoding, not ISA A. The load and host path passes its
own probe [TBD: e2e pass count].

### 6.6 Spec monitors under an adversarial line model [DEP: planned]

The plan is small synchronous monitors over the pin trace, one source used
in simulation and in SBY (after Copilot). The fault model comes from the
timed-automata literature:
- clock drift as rate bounds [1−ε, 1+ε];
- glitches shorter than a bound;
- bit-level collision (Bengtsson et al.; Gerke et al. on FlexRay).

There will also be round-trip properties (decode ∘ encode = id) on the
paired boards, and a jitter mode in the interpreter that draws each run's
length from the checker's interval.

### 6.7 Gates vs RTL [DEP: PnR]

Gate-level simulation of the e2e set on the post-PnR netlist (TT's
gate-level test), and eqy between the generated Verilog and the synthesised
netlist. [TBD]

### 6.8 Independent oracles [DEP: planned]

sigrok's decoders (UART → Modbus, CAN, USB, I2C, SPI, ...) are independent
implementations. Running them on the e2e VCDs checks our interpreter as
well as our chip. cocotb with cocotbext bus models drives the generated
Verilog (test/ today covers only the placeholder top).

### 6.9 Bugs found, by layer [TBD: complete from git log]

| layer | found by | examples |
|---|---|---|
| protocol programs | interpreter board tests | Modbus start bits, DShot bidir, PS/2 ACK, LIN slots |
| compiler | co-simulation, ISA differential | CRC register pairs, jtag scan period after a branch (ba64c59) |
| interpreter | co-simulation, held-out | REST first line, resync grid, NRZI; a released pulse read as low (heldout-2) |
| hardware/ISA spec | council review | no condition unit; @T range; T aliasing; slow lines over the 12-bit timer (council-1) |

## 7. Protocols shown and top speeds [DEP: e2e]

The speeds below are from the checker and compiler models, not from the RTL
[TBD: replace with e2e-verified speeds]. "Asked" is the program's top speed.
Columns:
- "checker A": the speed the checker accepts under rule A (pauses: our
  clock slows);
- "compiler A": slots and words.

| protocol | asked | checker A | compiler A slots | words |
|---|---|---|---|---|
| UART tx/rx | 3.75 Mbaud | 3.75 | 1 / 1 | 13 / 25 |
| SPI target | 6 Mbit/s | 6 | 1 | 26 |
| I2C node | 400 kbit/s | 0.4 | 1 | 262 |
| SWD host | 4 MHz | 0.61 (pauses) | 4 | 111 |
| CAN node | 500 kbit/s | fails: decision (A) | 3 | 893 |
| CAN FD (file rate) | 125 kbit/s | 0.125; words fail | 1 | 901 |
| 10BASE-T tx/rx | 10 Mbit/s | 10 | 1 / 1 | 132 / 33 |
| BiSS | 5 MHz | 1.25 (pauses) | 1 | 260 |
| JTAG | 7.5 MHz | 1.15 (pauses) | 1 | 248 |
| QSPI (4 lanes) | 7.5 MHz | 1.88 (pauses) | 1 | 59 |
| SD (cmd/dat) | 3.75 MHz | 1.22 (pauses); words fail | 1 | 792 |
| MDIO | 2.5 MHz | 1.05 (pauses) | 8 | 84 |
| HDLC tx/rx | 2 Mbit/s | 2 | 2 / 1 | 88 / 78 |
| I2S (master, slave) | 3 MHz SCK | 3 | 1 each | 45-69 |
| USB low speed | 1.5 Mbit/s | 1.5; words fail | 2 | 873 |
| DMX512 | 250 kbit/s | 0.25 | 1 / 1 | 32 / 71 |
| Modbus RTU | 300 kbit/s | 0.3 | 1 | 274 |
| LIN | 24 kbit/s | words fail | 1 | 1012 |
| 1-Wire (overdrive) | ~118 kbit/s | yes | 1 | 563 |
| WS2812 | 800 kbit/s | 0.8 | 1 | 45 |
| DShot (+bidir) | 600 kbit/s | 0.6 | 1 | 41 / 121 |
| SENT | 333 kbit/s tick | yes | 1 | 198 |
| IR NEC tx/rx | 38 kHz-class | yes | 1 / 1 | 142 / 140 |
| PS/2 device | 12.5 kHz | yes | 1 | 91 |
| DALI | 1.2 kbit/s | yes | 1 | 134 / 11 |
| CEC | ~417 bit/s | yes | 1 | 451 |
| Wiegand | – | yes | 1 | 94 |

Notes for the final version:
- Both models disagree with the RTL in known ways:
  - the compiler assumes the study port (32-bit FIFOs, hunt, clock blocks);
  - the checker overcounts words by 2-3x;
  - DALI, CEC and IR exceed the 12-bit port timer, and nothing models
    this yet.
- Combos: at 1024 words, 7 of the 13 study combos fit (barrel-isa-ab §4)
  [TBD: on the real machine].
- The SPI target needs its command decision within 2 cycles. Real devices
  avoid this with a dummy byte; we use the receive split instead.

[Figure 5: protocol vs speed reached/asked on a log axis, figures.md F5]

## 8. Held-out protocols

### 8.1 Method

The design is only flexible if protocols written after it work. So we keep
sets of protocols out of the design work:
1. **Sealed.** A set is chosen and written by a separate agent job, in its
   own worktree, against a fixed commit. The design work does not see the
   sources [TBD: write the sealing procedure down and record set hashes].
2. **Written from the standard alone.** Each protocol is written in the DSL
   from its published standard, with a bench on the interpreter against a
   partner model. The author changes no language, compiler or hardware
   file.
3. **Gaps classified by layer.** Each shortfall is recorded with the layer
   that would have to change (language, checker, compiler, ISA, port,
   chip) and the smallest fix.
4. **Fixed only by general mechanisms.** A gap is closed by a mechanism
   that serves a class of protocols, never by a protocol-specific block
   (minimal-changes.md: M1-M10). The mechanisms were then reviewed by three
   reviewers with opposed stances (council-1.md).
5. **Reported as found.** Results are published with workarounds, failures
   and unsound passes, at the commit they ran against.

### 8.2 Set 1 (13 protocols)

The set was S/PDIF, MIL-STD-1553, SpaceWire, joybus, PS/2 host, UPDI,
ARINC 429, DCC, FlexRay, I3C, SMBus, S.BUS and QSPI DTR. Its gaps, ranked,
led to M1-M10:
- M1: anchored timing windows;
- M2: line alphabets: cell codings, raw cells, symbol sets, framing;
- M3: routines with `JAL`/`JR`;
- M4: CRC accumulators;
- M5: both-edge timing;
- M6: shared vars;
- M7: input conditioning;
- M8: open drain per item;
- M9: a fractional timer;
- M10: semantics fixes.

QSPI DTR and SpaceWire at full speed, and the I3C 3-cycle readback, are
out of reach by design. [TBD: per-protocol result table for set 1; the
sources and results are not in the repo]

### 8.3 Set 2 (16 protocols, at 167d9e8)

| result | count | protocols |
|---|---:|---|
| standard speed (4 as written, 8 with a workaround) | 12 | Commodore IEC, HD44780, Microwire (by pausing SK), PROFIBUS DP, KNX TP1, SDI-12, IO-Link COM3 (+0.16% rate error), RC-5 (checker only; RX cannot run on the real port), DHT22, MDB, PT2262/EV1527, cJTAG (with clock pauses) |
| short of standard | 4 | USB FS (12.5%), quadrature (43-88%), RFFE (58%), stereo PDM (cannot be built; mono −2.3%) |
| passed the checker but wrong | 2 | quadrature, PDM mono (gap 11: receive-then-work loops are not modelled) |

[TBD: heldout-2.md gives 4 as written and 8 with workarounds, but its
table marks only IEC, HD44780 and Microwire "yes". Settle the split
against results_*.md before publishing.] All 16 were expressible, and
every interpreter bench passed. The benches use engine step costs, so they
confirm the protocol logic but not barrel timing.
No gap was in the ISA. At most 5 were in the port hardware: the 12-bit
timer, fractional rates, a per-bit output enable, USB FS NRZI/stuffing and
quadrature counting. The rest were in the language, checker or compiler,
which can change after tape-out. Figure 6 (figures.md F6).

### 8.4 Set 3 [DEP: planned, after freeze]

Written against the frozen ISA and port and run e2e on the RTL. This is
the result that best answers "can it do protocols nobody planned for"
[TBD].

## 9. Area, timing, layout

Pre-layout (yosys with the abc area script, CMOS5L typ, OpenSTA, ideal
clocks, no wires; hw/barrel_area.sh):

| block | µm² | longest path |
|---|---:|---|
| scheduler | 8,854 | 1.67 ns |
| channels (bchan) | 47,528 | 4.78 ns |
| one tport (ui / uo / uio / lead) | 8,213 / 8,696 / 9,041 / 9,736 | 2.8-4.4 ns |
| barrel (latch RF, contexts) | 208,465 | 6.71 ns |
| bchip cells, 20 ports, rule A | 425,481 | 6.61 ns |
| + macros (295k) | 59.5% of 1.208 mm² | |

| issue rule | bchip cells µm² | % of core with macros | longest path |
|---|---:|---:|---|
| A | 425,481 | 59.5 | 6.61 ns |
| B | 426,364 | 59.6 | 8.13 ns |
| C | 429,801 | 59.9 | 8.45 ns |

The budget is about 65% of the core at density 0.75. The headroom of about
65k µm² is what the condition unit and the other pre-freeze fixes have to
fit in. The floorplan check with the real ports, and pdngen with the
macro PDN, run clean. [TBD: LibreLane PnR, post-route timing at typ and
slow corners, routing overflow, precheck, GDS render; DEP: make pnr]

The earlier engine's first PnR showed post-route paths at 1.5-3x pre-
route. So the 6.6 ns figure is a pre-layout figure, not a promise
[TBD: post-route].

## 10. Related work and what is ours

Nothing below is presented as new:
- the barrel (CDC 6600 PPUs, Ubicom IP3K, XMOS, Padauk FPPA, PTARM);
- the static slot table (FlexPRET's 8-entry slots CSR; Ubicom's HRT table);
- the interlock without forwarding (PTARM, XMOS);
- timed, buffered ports with `@t`, timestamps and events (XMOS);
- a port per pin with line modes (Propeller 2 smart pins, FlexIO, PRU,
  Ubicom serdes);
- CRC instructions (XMOS, Ubicom);
- an embedded protocol DSL with build-time checks (Ivory/Tower, Copilot);
- timed reactive constructs (Esterel/Lustre);
- protocol-to-hardware synthesis (Clairvoyant / Protocol Compiler);
- static timing with deadlines (XTA, PRET, Lingua Franca on FlexPRET);
- translation validation (Pnueli 1998, Necula 2000);
- RTL-vs-ISA checking (riscv-formal);
- layered proof chains (the CLI stack, Verisoft, CakeML/Silver);
- encoder/decoder inverses (Narcissus, EverParse).

Closest systems:

| system | like us | unlike us |
|---|---|---|
| XMOS xCORE | threads, ports, @t, events | dynamic issue rate; less line work in the port; XTA needs hand-placed endpoints |
| RP2040/2350 PIO | tiny ISA plus smart shifter | relies on a CPU for byte logic; 32 words; hand-timed |
| Propeller 2 | a smart pin per pin, USB in the pin | independent cores, no static timing check |
| TI PRU | single-cycle, deterministic | one thread; timing by counting |
| FlexPRET | almost our scheduler | I/O is bit-banged with c×p jitter; our pins land at exactly T |
| Ubicom IP3K | HRT slot table, soft peripherals | no protocol-level checker |
| NXP FlexIO | shifter + timer + pin | fixed function blocks, no thread |

What we believe is ours, worded modestly ("we know of no ..."):
1. Pin deadlines derived from the protocol description itself, with no
   annotations. The same tool computes the slots per process and the chip
   fit.
2. "Decision too fast" as a named diagnosis, giving the slots or speed that
   would fit.
3. Generic readback-compare and bitwise arbitration as a mode of a
   programmable port, shared by CAN, I2C multi-master and 1-Wire search
   [TBD: re-check this against PIO, FlexIO, P2 and XMOS before claiming].
4. One description → a cycle-exact program, a resource fit and multi-
   protocol composition with no interference proof.
5. [DEP: verification chain] The whole chain on one taped-out programmable
   protocol engine, per program: RTL refines ISA, per-program validation
   including timing, and independent monitors under a cited fault model.
   Claim this only for the links that exist at submission.

## 11. Limitations

- **Out of reach by design:**
  - USB full speed (soft NRZI and stuffing; 12.5% of standard);
  - QSPI DTR and SpaceWire at full speed;
  - an I3C target at full SDR;
  - MII/RMII;
  - an SPI target above about 15 MHz.
- **Unmodelled hardware limits** until the guards land:
  - @T range and port-idle;
  - T aliasing beyond 2^15 cycles;
  - phases over 4095 cycles (DALI, CEC, IR);
  - uneven slot spacing;
  - W replay.
- **Checker soundness holes:** timing that depends on run lengths
  (M1); receive-then-work loops.
- **Machine mismatch:** the compiler and checker target bisa's study port
  until the retarget. Every word and slot figure above is for that machine
  [TBD].
- **Proof coverage:** tport is proven at reduced parameters; there is no
  RTL-vs-ISA proof yet; the old-engine proofs do not cover the barrel.
- **Host stalls** on the data SRAM are bounded by the 2P macro, but this
  is not proven.

## 12. How it was built

- Hardcaml is the source of truth. `src/*.v` is generated and committed,
  and `make check` fails if it differs.
- One command, `make rev`, runs every board down to a synthesised chip and
  writes a one-page summary with a cut/no-cut verdict (docs/flow.md).
- The versioned interfaces are the IR, ISA, port, image + host protocol and
  trace. Each is owned by one file with a version number.
- The tools are OCaml 5.3, Hardcaml v0.17, OSS CAD Suite (yosys,
  SymbiYosys, bitwuzla), OpenSTA, LibreLane 3.1 and cocotb.
- AI use: design studies, reviews, RTL, compiler and tests were produced
  with AI coding agents under the owner's direction. Held-out sets and
  council reviews were run as separate agent jobs [TBD: owner to write the
  statement the rules require; what was human-decided vs agent-produced].

---

## Appendix D: reproducing the numbers

| number | command |
|---|---|
| per-board check, words, slots, e2e, area, verdict | `make rev` → `_build/rev/summary.md` |
| A/B/C slot table | `BARREL_VARIANT=A xcheck -table`, `jsc -target barrel-a` |
| words by construct | `jsc -target barrel-a -where` |
| block areas and paths | `hw/barrel_area.sh` |
| proofs | `make formal` |
