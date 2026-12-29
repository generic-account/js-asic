# Gates vs RTL: equivalence (verif/eqy)

`make eqy` checks that the gate netlist is logically the same as the RTL,
for each barrel-chip block and for the whole chip top. Both sides are built
from the same source (issue rule C, the only one).

- **Gold:** the Hardcaml Verilog. For blocks this is `hw/bin/barrel_blocks.exe`,
  silicon build. For the top it is `gen.exe --top barrel`, as `make gen-barrel`
  writes it.
- **Gate:** a netlist on IHP CMOS5L cells. `synth.sh` makes it the LibreLane
  way. Or pass `NETLIST=runs/<run>/final/nl/*.nl.v` (or `final/pnl/*.pnl.v`)
  to check a real LibreLane netlist against the top. `prep_netlist.py` strips
  power pins and physical-only cells (fill, decap, antenna, tap). The
  netlist's logic is left alone.

```
make eqy                                  # blocks + top + pad sync + FSM check
make eqy MUTANT=1                         # + the one-gate mutant (must be caught)
make eqy NETLIST=runs/X/final/pnl/tt_um_generic_account_js_asic.pnl.v
make eqy EQY_BLOCKS=none                  # top only
make eqy PKG=C NETLIST=<the PKG=C GDS run's final/pnl/*.pnl.v>  # a package's chip (CHIP_PKG)
verif/eqy/run.sh RTL.v TOP NETLIST|- OUT  # one design
```

Results go to `_eqy/results.txt`, one `RESULT` line per check. The details
for each design are in `_eqy/<design>/`: `corr.txt`, `eqy.log`, `result.txt`.

## How it works (run.sh)

1. **Netlist** (`synth.sh`). This is LibreLane 3.1's `Yosys.Synthesis` step
   (`scripts/pyosys/synthesize.py`), written out as one Yosys script with the
   settings from `src/config_barrel.json` and the PDK:
   - flatten, then `fsm`, `booth`, `alumacc`, `arith_tree`, `share`, `memory`
   - the PDK tristate map and latch map
   - `dfflibmap` with `synth_exclude_cmos5l.cells` as dont_use
   - ABC with the script LibreLane writes for `SYNTH_STRATEGY "AREA 0"`
     (`area0.abc`) and `-constr` (driving cell buf_4, 6 fF load)
   - `setundef -zero`, `hilomap`, `splitnets`, `insbuf`

   The SRAM macros are their `src/*.bb.v` blackboxes. The cells the RTL
   instantiates are liberty blackboxes, as in LibreLane.
2. **Both sides flat; every flop bit becomes a `CUTFF` cut cell.**
   - Gold is the RTL taken through synthesis' front end, up to and including
     `fsm`, so its FSM registers are one-hot like the gates'. The step that
     re-encodes the FSMs is checked separately, in step 6.
   - On the gate side every standard cell is modelled by its liberty
     `function` (Yosys `read_liberty`), flops included.
3. **Register correspondence** (`corr.py`).
   - Gate flops are paired with gold flops by name first: synthesis keeps the
     RTL register names.
   - The rest are paired by random simulation of the cut designs. This
     covers flops whose stored value is inverted (reset-to-1 bits), flops
     that synthesis merged, flops that are constant at their reset value
     (removed by synthesis), and one-hot FSM bits that feed back on
     themselves.
   - A pairing found by simulation is retracted if a later round contradicts
     it.
   - These pairings are only hints. Each paired register's D, clock and reset
     are proof obligations.
   - Refinement (`run.sh`): if a counterexample refutes a merged, constant or
     duplicate register's obligation (`ffm_*`, `ffc_*`, `ffd_*`), that hint
     was wrong (simulation never enabled the register, say). It goes to
     `retract.txt`, and the correspondence and the proof are redone, up to
     `EQY_REFINE` (3) rounds. Retracting only removes an assumption.
4. **Cut designs.** Every state element becomes ports: Q as an input, and
   D/C/R as outputs. This covers flops, latch cells, SRAM macros and the
   blackboxed ports of `bchip_noports`. Gold and gate use the same port names.
   This is the standard register-correspondence induction: if the reset
   values match and every output and next state matches, the two designs
   are equivalent from reset.
   **FSM states.** The cut leaves each one-hot FSM's state bits free, so
   the proof also sees codes no state reaches (two bits set; none set
   where yosys kept a bit per state). Synthesis may decode those codes
   differently from gold (it did, on the package C / B LibreLane
   netlists: 3 / 1 signature mismatches, 2 / 2 partitions not equivalent,
   every counterexample an illegal code of `_7052` / `_7049`). So
   `corr.py` strengthens the induction: for each FSM gold re-encoded
   one-hot (`gold.fsm`), every use of its Q bits, on both sides, reads
   them sanitised (the bits if they are a legal code, else the reset
   code), and an extra output `fsm_inv_<k>` must be 1: gold's D bits of
   the FSM are a legal code (the gate side is constant 1). The reset code
   is legal (checked). Legal: exactly one bit, or at most one when yosys
   dropped a state's bit (states = bits + 1). The FSM invariant is then
   inductive and proven, and on states that satisfy it the sanitised
   designs are the designs. `corr.txt` lists each FSM. A signature
   mismatch is only reported now (it is a pairing hint contradicted on
   such a code); unmatched flops still fail the run.
5. **eqy.** Ports are matched by name. `groups.py` deals the outputs into
   partitions of about 400 output bits each. Each partition is
   combinational, so `sat` at depth 1 is a complete proof. The result counts
   proven partitions and *obligations*. An obligation is one output bit of
   the cut design: a chip output, or a flop's D/C/R, or a latch's
   D/GATE/RESET_B, or a macro pin. A run is EQUIVALENT only if every flop is
   accounted for (none left unmatched, no signature mismatch) and every
   partition is proven.
6. **FSM re-encoding** (`fsmcheck.sh`, top only; informational: it does not
   change `make eqy`'s exit status). This compares the RTL with the RTL after
   `fsm` (which is exactly gold). It is a sequential check:
   - a miter of the two, with latches and macros cut to shared ports;
   - `clk2fflogic`, so gated clocks and async resets are logic;
   - every flop starts at 0 (`setundef -init`; without it `write_aiger` gives
     each side its own free initial values);
   - ABC `dprove`, with an `FSM_TIMEOUT` limit.

   Starting at 0, the reset synchroniser holds the internal reset, so the
   check runs from the chip's reset state. A built-in mutant (the reset value
   of one re-encoded state register flipped) must come out NOT EQUIVALENT.
7. **Pad synchronisers** (`sync.py`). On both sides, every bit of `ui_in`,
   `uio_in` and `rst_n` must reach the logic only through a flop:
   - buffers and inverters are allowed on the way, and nothing else;
   - each stage-1 flop's Q may feed only stage-2 flop D pins;
   - both stages are clocked from `clk`, not from a gated clock;
   - `rst_n` may reach only flops' async reset pins.

   This is what makes a glitch on a pad harmless at the logic level: no pad
   reaches more than one flop combinationally. The gold and gate tables
   (stage counts and polarity for each pad bit) must agree.
8. **Teeth** (`mutant.sh`, `MUTANT=1`). This retypes the middle `and2_1` of the
   netlist to `or2_1`. It runs on `tport_ui` by default, or on the chip with
   `MUTANT_DESIGN=top`. The check must then fail with a counterexample.
   `cex.py TRACE.vcd` lists the outputs that differ in a failing partition.
   `pnr_standin.py` makes a netlist with CTS-style buffer trees, resizing,
   fill/decap/antenna cells and power pins. It is a stand-in for testing the
   `NETLIST=` path until a real LibreLane netlist exists.

## What is black-boxed, and how latches are handled

- **Latches** (`sg13cmos5l_dlhrq_1` register file, contexts, port and cond
  config; `dllrq_1` clock-gate latches). The RTL instantiates these by name,
  so both sides have the same instances. They are blackboxes on both sides,
  cut at their pins and matched by instance name. Their D, GATE and RESET_B
  pins are proven equal, and their Q pins are shared free inputs. So the
  wiring of every latch, including the gated clock on its GATE, is proven.
  The latch's own behaviour is not modelled: it is the same cell on both
  sides. The `and2_1` clock gates in gold are mapped to their function
  (`rtlcells_map.v`). In the gates they are ordinary cells.
- **SRAM macros** (`prog_sram`, `data_sram`). These are blackboxes. Every
  input pin is proven, and the outputs are shared inputs.
- **Cell semantics.** These are the liberty `function`s, the same model
  synthesis maps against. The PDK's Verilog models (UDPs) are not read.

## Out of scope (not logic equivalence)

- **Timing.** Setup and hold, clock skew, the glitch-freedom of gated clocks
  and latch enables, the pulse width a pad passes: these are covered by STA
  (OpenROAD in LibreLane, all corners). A glitch or a late pad edge is a
  timing event. Logic equivalence says nothing about it beyond the
  synchroniser structure checked in step 7.
- **Metastability (MTBF)**, which depends on the flop's τ and the pad toggle
  rate.
- **SRAM macro behaviour** (a blackbox) and **latch transparency** (the same
  cell on both sides).
- **Initial values of flops without a reset.** These are assumed equal on
  both sides. Gold registers that were merged or constant are justified from
  reset (or, for ones without a reset, after the first clock).
- **The flow after synthesis** (CTS buffers, resizing, hold buffers) is in
  scope only when `NETLIST=` points at a post-PnR netlist.

## Results

Run 2026-12-29: variant C, base 13bd8af, synth.sh netlists, local
machine shared with about 8 agents (load 15 to 65), so the times are wall
clock under that load. Netlist numbers for the top: 33 981 cells, 557 769 µm²
of standard cells (macros not included), 3 652 flops, 3 858 dlhrq and 472
dllrq latches.

| design | result | partitions proven | obligations (output bits) | flops gold/gate (by name + sim; merged, const) | latches cut | FSMs | time |
|---|---|---|---|---|---|---|---|
| sched | equivalent | 2/2 | 453 | 112/112 (112+0) | 0 | 0 | 46 s |
| bchan | equivalent | 3/3 | 1 126 | 360/360 (360+0) | 0 | 0 | 745 s |
| tport_ui | equivalent | 2/2 | 495 | 97/93 (92+1; 4 const) | 60 | 1 | 52 s |
| tport_uo | equivalent | 2/2 | 485 | 84/84 (83+1) | 67 | 1 | 43 s |
| tport_uio | equivalent | 2/2 | 716 | 105/105 (103+2) | 123 | 1 | 64 s |
| tport_lead | equivalent | 2/2 | 728 | 108/108 (106+2) | 124 | 1 | 71 s |
| barrel (incl. cond) | equivalent | 25/25 | 9 913 | 985/946 (941+5; 39 merged) | (in netlist) | 8 | 949 s + synth |
| bchip_noports | equivalent | 39/39 | 15 247 | 1 797/1 757 (1 753+4; 39 merged, 1 const) | 2 576 | 8 | 6 077 s |
| **chip top** (tt_um_generic_account_js_asic) | **equivalent** | **62/62** | **24 454** | 3 712/3 652 (3 628+24; 39 merged, 21 const) | 4 330 | 28 | 12 241 s (synth 866, corr 1 098, eqy 10 277) |
| pad synchronisers (top, gold and gate) | OK | | 17 async input bits (ui_in, uio_in, rst_n) | | | | seconds |
| PnR stand-in (tport_ui, CTS buffers, resizing, fill/decap/antenna, power pins) | equivalent | 2/2 | 495 | | | | 8 s |
| mutant (tport_ui, `and2_1` `_1369_` -> `or2_1`) | caught | 1 partition not equivalent (`ff_14.D`) | | | | | 10 s |
| FSM re-encoding (top, RTL vs RTL+fsm, sequential) | equivalent, but teeth not shown (see open issues) | | 28 FSMs | | | | 1 374 s |

Every partition of every design was proven, with no unmatched or
mismatching flops. Coverage is 100 % of the obligations. Black-boxed on both
sides: the latch cells (cut at their pins, matched by instance name) and the
two SRAM macros (cut at their pins). In `bchip_noports` the four port
modules are blackboxed too. Nothing is left unmatched.

### The real LibreLane netlists (packages C and B)

Run 2026-12-29 (r4-hwproof, dsl-v4 f894300; GCE c2d-standard-16, `JOBS=16`):
`make eqy PKG=<p> NETLIST=<n>` against the netlists of the GDS runs dvC and
dvB-d48 (docs/studies/pnr/gds.md). Those runs did not keep their netlists, so
they were rebuilt (burst/gds/task.sh now keeps `final/nl` and `final/pnl`):
same staged design (the RTL of dsl-v4 @1b5f0b7, which is byte-identical to
`gen.exe --top barrel` at f894300 for C and B: the RTL changes since are
formal hooks that are unset in every build), same config; the rebuilt GDS
equal dvC's and dvB-d48's record for record (only the BGNLIB / BGNSTR dates
differ), so these netlists are the GDS's.

| package | netlist | result | partitions | obligations | flops gold/gate (name + sim; merged, const) | FSMs strengthened | refinement | time |
|---|---|---|---|---|---|---|---|---|
| C | final/pnl (post-PnR: CTS, resizer, hold buffers; 58 429 fill/decap/antenna cells and 54 522 power pins stripped) | **equivalent** | **31/31** | 12 337 | 2 259/2 216 (2 203+13; 40 merged, 3 const) | 13 of 14 | 1 round, 2 hints retracted | 291 s |
| C | final/nl (synthesis) | **equivalent** | 31/31 | 12 337 | as pnl | 13 of 14 | 1 round, 2 | 293 s |
| B | final/pnl | **equivalent** | **35/35** | 13 813 | 2 311/2 268 (2 255+13; 40 merged, 3 const) | 13 of 14 | 1 round, 2 | 298 s |
| B | final/nl | **equivalent** | 35/35 | 13 813 | as pnl | 13 of 14 | 1 round, 2 | 289 s |

Teeth on the real netlist: `mutant.sh` on C's pnl (`and2_1` `_45196_` ->
`or2_1`, local run) is caught: besides the two known hint failures
(`ffm_0.D`, `ffd_0.D`, which refinement retracts), partitions fail on
`uo_out` and flop D pins (`ff_828.D`, `ff_830.D`, `ff_1828.D`); a
retraction never removes those. Pad synchronisers: OK on all four (17
async input bits). FSM re-encoding
check: EQUIVALENT (14 FSMs), its mutant UNDECIDED (as before, no teeth).

Before the two fixes above, the same netlists gave 29/31 (C) and 33/35 (B):
(1) the FSM codes no state reaches (3 / 1 signature mismatches; every
counterexample had two bits of `_7052` set, or none of `_7049`; a SAT check
of those outputs with the one-hot assumption proved them), and (2) one
wrong simulation hint per package: gold `_3011[0]` (a 16-bit register
whose enable random simulation never set) merged into `_18410` (its
one-cycle delayed copy), and the gate's `_3011[0]` flop (named `_18182[0]`
there, so not paired by name) taken as a duplicate of `_18410`'s; their
D obligations failed (`ffm_0.D`, `ffd_0.D`) and refinement retracted both.
`_2740` (4 states on 2 bits) is the FSM left without the invariant; nothing
needed it.

Not rerun with these corr.py changes: the default package's blocks and top
(13bd8af results above; tport_ui rechecked: equivalent 2/2, 496
obligations with its FSM invariant, mutant caught). On GCE the default
top's `synth.sh` step stopped without a log (not investigated; the
default package does not route).

Open issues:
- **FSM check teeth.** The built-in FSM mutant (the reset state of one
  re-encoded FSM made all-zero) also came out EQUIVALENT. Either that FSM is
  unobservable, or the zero-init model is too weak. Until a mutant is caught,
  treat the FSM step as trusted (the same Yosys pass synthesis runs).
- **The chip check is slow** (about 3.4 h under load). It spends its time in
  eqy's sat partitions; `JOBS` and `EQY_GROUP_BITS` tune it.
