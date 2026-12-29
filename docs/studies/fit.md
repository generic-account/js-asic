# Fit: every e2e test on package C (r4-fit)

The owner's goal is that every e2e test passes on the chip: package C (4
threads, 6 ports, 7 or 8 slot entries) with all the Tier 1 and Tier 2
tokens (freeze.md). This study takes every test that is not a PASS at C,
names its **first cause**, and gives the cheapest route to a PASS. It
also gives the clock each board needs if the chip closes timing at 44 or
40 MHz instead of 60 (GDS B: Fmax 60 / 44.4 / 60).

Categories:
- **(a)** compiler bug.
- **(b)** capacity: slots, words, data, cond counters, threads/ports, lanes.
  "Throughput" means the work between two transfers fits no slot count
  (the image gap "late between transfers at any slot count").
- **(c)** harness/bench.
- **(d)** DSL-vs-RTL semantics at the edges.

## Runs (make rev STEPS="image e2e", GCE c2d-standard-8)

| run | tree | CHIP_PKG | pass | fail | skip | crash |
|---|---|---|---|---|---|---|
| default (given) | dsl-v4 f894300 | default | 97 | 61 | 21 | 0 |
| C0 | dsl-v4 f894300 | C | 80 | 60 | 33 | 5 |
| C1 | C0 + e2e image-gap print + checker refusal as SKIP (this branch) | C | 80 | 60 | 38 | 0 |
| T1 | origin/r4-tier1 98401bc + the same harness patch | C | 68 | 65 | 26 | 0 |

T1 has the Tier 1 hw tokens yield, cascade, hsnap and netf, on an older
dsl-v4 base (c12e72e). Its fuzz_* and tt_spi tests do not exist there,
and it has the older compiler (i2s_master needs 10 slot entries there
and 4 here). Tier 2 (cursor, bytes, thresh) was checked with jsc only, on
origin/r4-tier2-chan 7780822. The full Tier 1 + 2 merge is r4-intC's job.
That merge had not landed when this was written, so the plan rebases on
it. F2 (line coding, freeze.md Tier 1) is not in any token branch yet
(it is on r4-usbfs). Where its effect is quoted, the figure comes from
freeze.md, not from a run.

C0 vs default: 21 tests change. Seventeen become SKIP or CRASH because
1P keeps one slot entry empty (biss, biss_race, ssi, can x4, dshot_bidir
x4, stuffing srx x2, flag_fuzz_hold, flag_fuzz_clocked_hold,
fuzz_nrzi_grid) or because the test asks for more than 4 threads or 6
ports (flag_holds, flag_self_arm). Eight go PASS -> FAIL: dshot,
flag_anchor, flag_drive_release, flag_rest_after_send (threads get <= 4
slots of 7, not 8), spi_pair, oc_answer, long_stable and table_nrzi. On
T1 (yield gives 8 entries back), dshot and the three flag_ tests pass
again, so their cause was the reserved entry. spi_pair, oc_answer,
long_stable and table_nrzi still fail on T1, so these four are C-specific
and not caused by the slot entries (see the table).

## 1. The table (C, first cause)

"→ Tier" means the token fixes the first cause (measured on T1, or with
jsc on r4-tier2-chan). What comes next is listed after "then".

| test(s) | C0/C1 | first cause | cat | cheapest route |
|---|---|---|---|---|
| biss, biss_race, ssi | SKIP: slot entries 8 > 7 | 1P reserved entry | b | → yield. Then (T1) biss: ui0 overrun, biss_race 292 late, ssi overrun (PASS at default): encoder_master's receive at 8 slots on the 1P yield chip. Fix in the compiler: re-arm the receive earlier. F8 (port 1 result register) is the hardware route |
| can, can_arbitration (4) | SKIP: 8 > 7 | 1P reserved entry | b | → yield. Then FAIL as on default: can_node is late between transfers at any slot count (8 slots, software stuffing). F2 (stuff on port 1) frees 1-3 slots (freeze.md). The compiler alternative is the stuffing-CRC fusion |
| can_fd, can_fd_arbitration (3) | FAIL: first SOF 1536 late; ui0 overrun | throughput (can_fd_node at 1 slot, late between transfers) | b | Compiler: the gap is the arbitration/setup run before SOF (1536 cycles = 3 bits at 125k). Hoist the frame build before the bus-idle wait. F2 helps the stuffing |
| dshot | FAIL (PASS default) | 7 entries: 4 x 1 slot (4 x 4 wanted, then spares) | b | → yield (PASS on T1) |
| dshot_bidir (4) | SKIP: 8 > 7 | 1P reserved entry | b | → yield. Then (T1) the reply receive keeps running after the reply (uio1 #99, one extra change). Compiler: stop the resync receive at the frame end (see fuzz.md D-list) |
| flag_fuzz_hold, flag_fuzz_clocked_hold, fuzz_nrzi_grid | CRASH -> SKIP: "threads need 8 slots; the table has 7" | 1P reserved entry | b | → yield |
| flag_anchor, flag_drive_release, flag_rest_after_send | FAIL (PASS default) | 7 entries: fewer spares | b | → yield (PASS on T1) |
| flag_holds | CRASH -> SKIP: 7 threads, 7 ports | test asks 7 threads | b | **Redefine honestly to the chip**: holds_chain with 4 holders (4 threads, 4 ports). The test is about held-entry chaining, not thread count. Say so in t_lower.ml; do not shrink it silently |
| flag_self_arm | CRASH -> SKIP: 4 x 2 slots + 8 pins > 6 ports | test asks 8 ports | b | **Redefine honestly**: 3 target readers (6 pins), or 2 readers with a shared clock. State the C limit in the test |
| stuffing srx (2) | SKIP: 8 > 7 (C0); T1: "internal: port 15 pinned to another configuration" | 1P entry, then a compiler internal error on T1 | b, then a | → yield, then fix the pinned-port conflict (barrel_lower's pin_more / pinned setup for a stuffed receive on a mux package). It may already be fixed on dsl-v4: retest on r4-intC |
| dali, dali_collision | SKIP: stable 30M cycles not compiled | long stable (cond counters) | b | → cascade (T1: compiles). Then: cond entries 12 > 8, counter/net entries 10 > 4. **Compiler**: the controller's stables and timeouts are sequential (bus_settled, stop_condition, the 2.4 / 10 / 100 ms timeouts). Only bus_down (the ~on, a cascade pair) and frame_gap (the receive's ~on, shared with the monitor) are watched at once, which makes 4 counter entries. Lower the sequential ones on the thread timer (ADDT / WAIT T + a pin read) or reuse one entry in turn |
| dmx512 | SKIP: stable 60M not compiled | long stable | b | → cascade + bytes (T1: counters 7 > 4, data 1089 > 1024; tier2: data 289). Then the same compiler route as dali: the 1 s timeout ~on (a cascade pair) and break_seen stay in hardware; the 88 us / 7.95 us / 1204 us waits go to software |
| ethernet, ethernet_collision (4) | SKIP: data 1586 > 1024 | rings | b | → bytes (data 829). ethernet_collision also → cursor (F6). Then eth_tx's run budget needs >= 54 MHz at 1 slot (section 2) |
| hdlc | SKIP: data 1104, entries 12 > 7 | rings + throughput (tx 8, rx 4 slots) | b | → bytes (data 584). The entries need F2 (stuff on port 1: tx and rx at 1-2 slots, freeze.md). No compiler route found: soft stuffing is 7.6 ops a bit at P = 30 |
| i2s_master | FAIL: uio1 changes at -92 (before ready) | a pin change before cycle 0 (the pre-run's clock) | c/d | Harness: the comparator counts an RTL change before its ready cycle at cycle 0 only for the first change. audio_clocks' pre-run drives the clock. Compiler: the pre-run must not start a clock line (stop at its first timed item). Also late between transfers (2 slots) |
| i2s_slave | FAIL: uo0 interval 51 vs 40 +- 2 | throughput (audio_tx at 1 slot, late between transfers) | b | Compiler: queue the next word's OUT before the frame-sync wait (receive-ahead, as r4-tier2-ahead does for usb_fs) |
| i2c (2), i2c_register_arbitration (3), arb_rw | FAIL: intervals | throughput (i2c_node at 1 slot) + open-drain clock stretching | b/d | i2c_b, i2c_t: the ACK from a stretching target (F11 cohold, 1.64k, not in the tiers). i2c_a, arb_rw: late between transfers at any count. Compiler: fewer ops between bytes (the ACK branch). The (d) part: on our open-drain clock a late step stretches the clock, which the DSL allows (see "pauses" below) |
| i2c_pair | FAIL: first change 1150 late | one pin, two threads' ports | b | F26 (wired-AND, ~1.5k) or **redefine**: two pins tied on the board (freeze.md's workaround), stated in the test |
| jtag, jtag_stuck | FAIL: TCK interval 66 vs 19 +- 2 | our clock: late between transfers -> the clock pauses | d | **Semantics**: proto.mli says "a line this side clocks pauses instead". The interpreter never pauses, and the comparator checks clock intervals to +-2. Harness: a pause-tolerant comparison on clocks we drive (below). The compiler route is fewer ops between the TMS walk and the shift |
| qspi, qspi_errors | FAIL: SCK interval 20 vs 4 +- 2 | our clock pauses (late between transfers) | d | Same as jtag. qspi also shows a later-start latency |
| mdio | FAIL: MDC interval 2650 vs 12 | our clock pauses (4 slots, late between transfers) + open-loop host start | d/c | Pause-tolerant comparison. 2650 cycles is the host's next command (open-loop peer, docs/flow.md §4), so the bench is (c) |
| ps2, ps2_bad_parity | FAIL: uio1 880 early | our clock: co data changes at the clock edge, not t_hold after | d | F11 (co t_hold) or the compiler's segment-clock workaround (freeze.md F11) |
| spi_mode1 m1t (2) | FAIL: no more changes / interval 50 vs 20 | their clock (mode 1) target: the reply word queued late | b | Compiler: queue the MISO word before the first SCK edge (receive-split). m1c passes at C (FAIL at default) |
| spi_pair | FAIL (PASS default): T1 also FAIL | two targets on one MISO: the release after a target's word is late with <= 4 slots | b | Retest on r4-intC (8 entries). If it still fails: release on the CS rise in hardware (od) rather than by an op |
| oc_answer | FAIL (PASS default; T1 FAIL): interval 28 vs 20 +- 5 | an answer on our clock, 8 late at C | b | Compiler (steps between transfers). Which op is late is not traced yet |
| od_fall odf_tx (3) | FAIL: interval 23 vs 20 +- 2 | the reference times the end release from the clock read high (+3) | d | F11 or align the interpreter's open-drain release with the 3-cycle pin time (proto.mli "pin time"). Owner decision: which side is the spec |
| flag_stable_start | FAIL: 6 late (strict 4) | a held condition's start: the first-start CLR | a/d | Compiler: the ready copy's CLR of a held entry (r4-size). Strict test, 6 vs 4 |
| long_stable | FAIL (PASS default; T1 FAIL): 14-19k late at 2M (0.7-0.9 %) | C has 0 cond stamps and 2 filters: the long stable runs as a chain whose re-arm drifts | a | Compiler: barrel_lower soft_stable / held chain on a no-stamp package. The interpreter is exact, so this is a lowering error |
| table_nrzi | FAIL (PASS default): falls at 101, not 201 | **compiler bug**: without the line-code table (C ports have none), the software pulse path picks the symbol from the raw bit and drops the NRZI prefix-XOR (image: SHR / BNC on raw r0, no XOR chain) | a | Fix the non-table Send on a Pulses line with coding Nrzi: code the bit first (as the table path's r4-lowerfix rev-lower 5) |
| until_odd | FAIL: the 5th byte of an odd ~until stream is never pushed | **compiler bug**: pair packing of an ~until stream loses the odd tail | a | Flush the half pair at the stream's end. `bytes` may hide it (one byte per POP), but the bug stands for packed FIFOs |
| frame_buffer fb_tx | FAIL: interval 20 vs 4 +- 2 | a cut stream's words not given back | b | → cursor (F6, Tier 2) |
| frame_buffer fb_rx | FAIL: wrong byte (78 vs f1) | fb_receiver needs > 8 slots (T1 SKIP); at C it runs late and reads wrong | b | F8 (port 1 result register) or compiler receive-split; refuse rather than run wrong (the image runs because alone_a fits) |
| timers | FAIL: e1 78 vs 90 | ~elapsed needs a stamp, and C has 0 | b/d | F13 (2 stamps, 2.1k) or the compiler refuses an exact ~elapsed it cannot give. Today it gives an approximate value silently, which is the wrong answer |
| copies, uart_proxy | FAIL: uo0 never driven | no copy path | b | F15 (1 entry, 3.0k) or a software copy thread (WAIT edge, DRV: a 4th thread; the latency at 1 slot is ~12-20 cycles vs the comparator's bit/8 = 2-4 at the tests' rates, so it would fail; it needs >= 4 slots) |
| usb_ls | SKIP: program 1167 > 1024 (and copies) | words | b | r4-fuzz3-usb b18001d: 972 words (a shared partial-flush subroutine). Then (T1) the first change 305 late, and the copy path for the D- copy. F2 takes it to 1 slot (freeze.md) |
| lanes l_tx, l_rx | SKIP: lanes not on the lane group | the test places 2 lanes on uo1/uo2 and ui1/ui2 | b | **Redefine honestly**: place the lanes on uio 0/1 (the chip's lane group). The DSL's lanes allow any pins; the chip does not. Add the rule to proto.mli's lanes doc and to the checker |
| lin (2) | SKIP: ~on 3 > 2, counters 7 > 4, 1215 words | all three | b | The worst. Words: shared subroutines (dup8 163 words) + memop #9 (84) gives ~1000, at the edge. ~on: F20 (4.6k on C), or a compiler merge of two ~on watches into one entry (both machine-level). Counters: the same sequential-timeout lowering as dali. Probably the last to fit |
| probe_and_can (2) | SKIP: 1031 words, entries 12 > 7 | words + slots (swd 4 + can 8) | b | Words: shared subroutines (dup8 110 words) brings it under 1024. Entries: CAN's 8 slots need F2. Even with 8 entries 4 + 8 > 8, so without F2 it cannot fit |
| sd, sd_errors (4) | SKIP: sd_host slots > 8 | our clock: late at 8 slots (RX item 3 late) | b/d | The DSL lets our clock pause. The image builder refuses (slots_a = alone_a = None) where the checker says "runs, below top speed". Route: accept our-clock lateness as a pause (alone_a = 8), together with the pause-tolerant comparison |
| cec (2) | FAIL: released at 989481 (interval 10) | cec_device late between transfers (1 slot) | b | Compiler: the bit's ops between the low pulse and the release. Not traced further |
| ir_nec, ir_nec_bad_inverse | FAIL: cut at 400k | cycle cap | c | long_tests 7.3M (20-30 min each, flow.md) or a shorter test frame. The pass at 7.3M is from flow.md, not rerun |
| modbus, modbus_errors (11), modbus_start_bits (2) | FAIL: cut at 400k | cycle cap + master late between transfers | c | long_tests (modbus's 121k-cycle start, t3.5 gaps). With the cap raised the pins match (flow.md §4). Re-measure |
| onewire_match, onewire_pullup, onewire_search | FAIL | onewire_master late between transfers (1 slot): read slots 3600 vs 360 | b | Compiler (the bit loop's ops between slots). onewire_search is also cut at 400k (c) |

### The pause question (d), decided by the owner

The DSL (proto.mli, Targets) says a line we clock "pauses instead"
when the engine is late. The image report says the same: "our clock:
runs, below top speed". The reference interpreter has no issue latency,
so it never pauses. The comparator (dsl/src/trace.ml `compare_pin`)
checks every interval to max 2 (bit/8). So on our-clock lines the e2e
is stricter than the language. This covers jtag x2, qspi x2, mdio, sd
x4 (refused at build), biss/ssi, i2s_master's clocks and i2c's
controller: 12 or more cases.

The honest comparison for a clock we drive is the peer's view: the
data pins' levels at each sample edge, in order, plus intervals that may
only stretch (dg >= dw - edge), never shrink. The closed-loop bench
peers already react to the RTL's edges, and the host results check
function. Proposal: a `paused` verdict (`PASS (paused, max stretch N)`)
for our-clock pins only. Data pins are compared at the clock's sample
edges, not by absolute interval. This is a harness change to the pass
criterion, so it is **not made without the owner's OK**.

**Status (2026-12-29): open.** The owner first chose an opt-in per-line
attribute (`~stretch ~max:M`, defined in the DSL and interpreter first),
then paused it to avoid language bloat; r4-dslcore decides how
stretching is expressed. The prototype is parked on origin/r4-fit-stretch
(not for merge): `Timing.clocked ~stretch:m` (each phase nominal..m; the
interpreter runs nominal), the checker/compiler `pause_ok`, a comparator
interval bound. With `~stretch:(us 100)` jtag, qspi and mdio fit at 1
slot and sd at 4 (C and default); without it all four are "slots > 8
(our clock)". None of the specs (1149.1 TCK, SPI NOR SCK, 802.3 cl.22
MDC, SD CLK) sets a maximum phase, so the bound is the board's.

## 2. Clock per board (if the chip closes at 44 or 40 MHz)

DSL times are 60 MHz cycles (`ns` rounds up at 60, proto.ml:146). There
is no clock knob. The figures assume the compiler re-quantizes every
time to f (`cycles = ceil(t * f)`) and the host recomputes its cycle
parameters (baud_divisor etc.). Run budget: f_min = 60 x need / avail
from the compiler's per-instance estimate, at the slots the image gives
(estimates). Their-clock lines: the 3-cycle pin turnaround against the
peer's phase. Need at the image's k slots: ops = (need - 4) / issue(k_table), need_k = ops x issue(k) + 4, issue = 8, 4, 2, 1 at 1, 2, 4, 8 slots.

| board | fastest line (test) | cyc/bit @60 | f_min | 44 | 40 | binding constraint |
|---|---|---|---|---|---|---|
| spi_pair | their clock 6 MHz declared; tests 5 / 3.75 MHz | 10 | **54** | NO | NO | `3 + t_hold < P/2 - 1`: P is 8 at 44, 7 at 40 (a build error) |
| uart | div 16 = 3.75 Mbaud (uart_after_framing) | 16 | **60** | NO | NO | 16-cycle bit floor; 3.75 M is the floor at 60 |
| uart_proxy | div 20 = 3 Mbaud | 20 | **48** | NO | NO | 16-cycle floor; +-2 % UART |
| ethernet | 10BASE-T | 6 (3 a half bit) | **53.75** at 1 slot (27.5 at 2) | NO (4.4 cycles a bit) | marginal | Manchester needs whole cycles a half bit (20 / 40 / 60 only); a 1-cycle decision margin at 40 |
| usb_ls | 1.5 Mb/s NRZI, no ~resync | 40 | **>= 42** | NO | NO | 24 ops a bit at 8 slots; ceil gives -2.2 % at 40 (> +-1.5 %) |
| dshot | DShot600 | 100 | 38.6 at 1 slot | yes | marginal | 2 slots an ESC gives 19 |
| probe_and_can | CAN 500k | 120 | ~5 (est.) | yes | yes | CAN slack after the sample point is tight (unverified) |
| ws2812 | 800 kHz | 75 | 25.7 | yes | yes | |
| hdlc | their clock 1.5 MHz | 40 | 29.3 | yes | yes | |
| i2s_slave / i2s_master | 1.5 MHz bit clock | 40 | 21.75 | yes | yes | fs 43-45 kHz max at 40-44 |
| dshot_bidir | + 750k reply | 80 | 19.4 | yes | yes | |
| i2c_pair | 400 kHz | 150 | ~18 | yes | yes | |
| sd, qspi, jtag, mdio, biss | our clock | 8-24 | none (runs slower) | yes | yes | |
| can_fd, cec, dali, dmx512, ir_nec, lin, modbus, onewire, ps2, sent, wiegand | <= 1 Mb/s | >= 180 | < 8 | yes | yes | |

Five boards cannot run at 44 or 40 MHz as tested: spi_pair, uart,
uart_proxy, ethernet (44 is impossible, 40 is marginal) and usb_ls.
Fixes:
- **uart, uart_proxy, spi_pair:** keep the tests' cycles a bit and state
  the rate honestly at the new clock (uart div 16 = 2.75 Mbaud at 44).
  spi_pair's declared 6 MHz maximum becomes f/10.
- **ethernet:** needs 40 or 60 MHz, plus a second slot for eth_tx at 40.
- **usb_ls:** needs ~resync, nearest-cycle rounding and fewer ops a bit.

At any new clock:
- Cycle literals must become times: cec.ml:49 `144_000`, dali.ml:43
  `tenths * 6000` (DALI's priority windows go 1.36-1.5x off), dmx512.ml
  5520 / 720.
- The tests' stimuli are written in 60 MHz cycles.
- dali's and dmx512's long stables exceed 4095 x 256 sooner (~105 ms at
  40 MHz without cascade).

## 3. Hardware options (proposed, not built)

The C margin after Tier 1 + 2 is about 12.6k um2 to 350k (freeze.md
budget). Measured on the images (jsc -emit, T1 tree, tools/fit/opstat.exe
on each .img):

**#9 memory-operand ALU** (`op rd, [page+imm]`, `op [page+imm], ra`;
prior-art.md §0). The count is pairs of an LD followed by an ALU op
reading its rd, plus an ALU op followed by an ST of its rd.

| board | words | LD folds | ST folds | saved | after |
|---|---|---|---|---|---|
| lin | 1255 | 61 | 23 | 84 | 1171 (still > 1024) |
| probe_and_can | 1114 | 51 | 25 | 76 | 1038 (still > 1024) |
| can_fd | 1024 | 54 | 30 | 84 | 940 |
| cec | 606 | 38 | 32 | 70 | 536 |
| onewire | 729 | 37 | 21 | 58 | 671 |
| sd | 1005 | 27 | 13 | 40 | 965 |
| usb_ls (972 with r4-fuzz3-usb) | 700 in image | 9 | 17 | 26 | |
| others | | | | < 30 each | |

Slots: one op fewer on a spill path, so 1 to 4 cycles at 1 slot where
the spill sits between transfers (CAN, LIN). It does not fix any
"late between transfers" listed above alone. Area (est.): an SRAM read in
D plus a W-stage write mux and a port-A conflict rule, ~2-4k um2. Risk:
a pipeline change, with formal-isa to redo. Verdict: it fits no board on
its own. Do the compiler's shared subroutines and cross-item register
allocation first (barrel-isa-ab §6, free).

**#1 zero-overhead LOOP** (per-thread start / end / count). The images
have few backward branches (biss 2, sd 8, probe_and_can 14, lin 4,
usb_ls 18), because the bit loops are unrolled. LOOP's value is that it
lets the compiler roll them back at no cost per pass. The upper bound
is the duplicated-run coverage (exact 8-word runs that repeat):

| board | dup8 words | dup16 |
|---|---|---|
| biss | 183 | 155 |
| lin | 163 | 17 |
| probe_and_can | 110 | 37 |
| usb_ls | 93 | 38 |
| sd | 70 | 0 |
| can_fd | 66 | 42 |

Area (est.): ~40 latch bits a thread plus a 10-bit PC compare, 4 threads,
~5-6k um2. That is half the C margin. For code size, the same
duplicated runs can become shared subroutines (CALL / RET, already in
the ISA, as r4-fuzz3-usb did for usb_ls: 1167 -> 972). That costs 2
ops a call and nothing in area. For time, DBNZ already exists. Verdict:
**do not build**. The compiler gets most of it for free.

**Other hardware the table points at** (freeze.md areas):
- **F2**, line coding on port 1 (2.12k): can x4, hdlc, usb_ls,
  probe_and_can. Already Tier 1. It is the only route for hdlc and
  probe_and_can.
- **F11**, co t_hold + stretching (1.64k): ps2 x2, od_fall x3,
  i2c_b / i2c_t.
- **F15**, copy path (3.0k): copies, uart_proxy, usb_ls's copy.
- **F13**, 2 stamps (2.1k): timers.
- **F8**, port 1 result register (1.52k, Tier 2 "F8 + F9"): fb_rx, biss.
- **F20**, ~on 3 (4.6k on C): lin. Last.

Within the 12.6k margin, F11 + F15 + F13 together are 6.7k (sketches,
+-30%).

## 4. Ranked plan

Compiler and harness first (Phase 2, this branch; coordinated with
r4-fuzz3 and r4-certify):

1. **Harness** (done here): print each image's gaps in the e2e log; a
   checker capacity refusal is a SKIP with its reason, not a CRASH (5
   tests).
2. **Compiler bugs (a):**
   - table_nrzi: NRZI on the non-table pulse path.
   - until_odd: the odd tail of a packed ~until stream.
   - long_stable: drift on a no-stamp package.
   - stuffing srx's "port pinned to another configuration" (after
     yield).
   - flag_stable_start's first-start CLR.
3. **Honest test redefinitions (b)**, each stated in the test:
   - flag_holds: 4 holders.
   - flag_self_arm: 3 readers.
   - lanes: on uio 0/1.
   - i2c_pair: two tied pins.
   Plus a lanes rule in proto.mli and the checker.
4. **Harness caps (c):** modbus x3 and ir_nec x2 long_tests (GCE time:
   ~30 min a test, so run them in a separate long job, not the gate).
5. **Compiler capacity (b):**
   - shared subroutines for repeated runs: probe_and_can under 1024,
     lin toward it.
   - sequential stables and timeouts on the thread timer: dali,
     dmx512, lin's counters.
   - refuse an exact ~elapsed without a stamp (timers): that is a SKIP
     with a reason instead of a wrong value, until F13.
   - fb_rx: refuse rather than run wrong.
6. **Compiler throughput (b, "late between transfers"):** the largest
   group (i2c x6, i2s x2, can_fd x3, cec x2, onewire x3, spi_mode1 m1t,
   oc_answer, modbus). It needs per-board tracing. Item by item, after
   r4-intC (8 entries and F2 change the slot counts).
7. **Owner decisions:**
   - the pause-tolerant comparison on clocks we drive: jtag, qspi,
     mdio, sd, biss/ssi, i2s_master.
   - which side is right on od_fall's release (d).
   - F11 / F15 / F13 within the C margin.
   - the clock: at 44 MHz five boards change their rates or fail.

## 5. Phase 2 (r4-fit, on dsl-v4 d640727)

Gate (GCE c2d-standard-8, burst 1c07fb7c): build, @compile/test,
@xcheck, @dsl/runtest, hand all rc 0; make rev e2e default **98 PASS**
(base 97), package C **86 PASS** (C1 80); no PASS->FAIL. New at C:
table_nrzi, long_stable, modbus, flag_holds x2, flag_self_arm; modbus
also at default.

Landed (origin/r4-fit):
- **table_nrzi (a, fixed):** an Nrzi send on a `pulses` line without the
  line-code table (C's ports) codes the bits in line order before the
  pulse writer's subroutine (barrel_lower `pulses_transfer` /
  `put_word`, only for a pulse writer, Ev_drv: a soft bit writer codes
  in its own bit). PASS at C (was falling at 101, not 201).
- **flag_holds, flag_self_arm (honest redefinitions):** the copies are
  min(threads, ports / pins each) (`on_chip` in t_lower.ml, said in the
  log): 4 of 7 and 3 of 4 on C, all on the default chip. PASS on both.
- **modbus, modbus_start_bits:** long_tests caps (1.0M, 1.2M; modbus is
  done at 976651). modbus_errors (11 runs) and ir_nec stay at 400k (cost).
- **long_stable (a):** package C has no cond stamps (Pkg cond_stamps 0:
  CIN reads 0), and the compiler did not know it: `soft_stable`'s anchor
  was 0 mod 2^16 (14-19k late). Now `Proto.Barrel.stamps`; without
  stamps the anchor is TIME as the thread takes H's rise (CIN blocks for
  it) or P's next pulse (a fired one cleared first). A wait that starts
  with H already high takes E from H's counter (a lower bound: up to 255
  cycles late). No other compiler use of a stamp exists (ports' stamp
  mode is the port's).
- **heldout-4 K1:** `Declare.process` no longer raises the barrel
  problems at the module's init; they are the program's (`chip_problems`
  has them per instance), so one refused process no longer hides the
  other boards of its module. dsl/neg's process cases check them through
  `Barrel.needs` as `program` does.
- **heldout-4 C2:** the checker takes the compiled slot count alone when
  a backend is linked (it took max with the estimate: refused at 2 what
  compiles at 4). Over 8 on the estimate, the compiled count where it
  fits, dropping the estimate's transfer timing problems (the compiled
  analysis checks the same transfers). jsc and the image builder already
  took the compiled count; the image's "fits" with a gap ("late between
  transfers ... runs with s") is the alone_a count, reported as a gap.

Studied, not fixed:
- **until_odd (hardware):** after a 16-bit port hunt the hunt item's
  own word is the first 16 data bits (tport: the hunt compares the last
  n bits, n the item's width), and the port drops a partial word at
  STOP. An 8-bit read is refused ("a read narrower than the hunt's
  word"). Routes: a partial-word read at STOP (port), or hunt a 8-bit
  tail of the pattern (not the same language).
- **flag_stable_start (a):** 11 late at both packages: `hold 10` after a
  drive takes its ADDT one op after the DRV and its WAIT, PUSH and the
  rest's DRV after T (each an op at 1 slot). Fix: anchor the hold at the
  DRV (ADDT before it with the DRV's cost) and the rest before the PUSH.
  Left for the lowering owner (r4-lowerfix's open defect).
- **heldout-4 H1 (anchors 16 bits):** a hold-then-anchor chain (SETT a +
  r0, then ADDT chunks from T) is exact only when the run since the mark
  is under 2^15 at the step: TIME, T and the anchor word are 16 bits, so
  a + t is known mod 2^16. CPPM, SIRC, BACnet and X10 mark an anchor and
  then run longer than 2^15 before the step. So the compiler alone can
  extend only the bounded case (the checker's lx bound already has the
  run since the anchor); the general fix is a wider TIME / T / anchor
  (hardware), or the mark counting wraps in software (a thread that waits
  cannot). Proposed, not built.
- **heldout-4 K2:** the checker's words over the SRAM already take the
  compiled count (r4-h3fix); the estimate shown is 2-2.6x. Harmless for
  fit; the report could show the compiled count.
- **stuffing srx "port pinned" / tier items:** need r4-intC (yield,
  cascade, bytes, cursor); not reproducible on dsl-v4.

F11 / F15 / F13 (approved hardware, another agent builds) unblock: F11
ps2, ps2_bad_parity, od_fall odf_tx x3, i2c_b / i2c_t (i2c,
i2c_register_arbitration); F15 copies, uart_proxy, usb_ls's copy; F13
timers.

## 6. State at hand-off (2026-12-29; the owner's rearchitecture follows)

Package C, gate burst 1c07fb7c (86 PASS). Every non-PASS, by first cause.
Throughput and capacity work on today's compiler stops here, because the
rearchitecture (a DSL core and a line-coder bank on all ports) redoes it.

- **Pause-tolerant comparison (owner approved, with a per-line maximum
  stretch; the architect defines the field):** jtag, jtag_stuck, qspi,
  qspi_errors, mdio, sd, sd_errors (x3), biss, biss_race, ssi,
  i2s_master, and i2c's controller side (i2c i2c_a,
  i2c_register_arbitration i2c_a). The prototype on origin/r4-fit-stretch
  shows jtag, qspi, mdio and sd fitting with a bound of 100 us.
- **Approved hardware F11 / F15 / F13:**
  - F11: ps2, ps2_bad_parity, od_fall (x3), i2c i2c_b, i2c_register_arbitration i2c_b / i2c_t.
  - F15: copies, uart_proxy, usb_ls (its copy).
  - F13: timers.
- **Tier tokens (r4-intC), slot entries 8 > 7 or more:** biss, biss_race,
  ssi, can x2, can_arbitration, dshot, dshot_bidir, stuffing srx,
  flag_anchor, flag_drive_release, flag_rest_after_send (yield passes
  these three), hdlc, ethernet x2 (bytes), frame_buffer (cursor), dali x2,
  dmx512 (cascade + bytes).
- **Capacity (redone by the rearchitecture):** lin, probe_and_can, usb_ls
  (words), sd (slots), and the "late between transfers" group: can_fd x2,
  cec, i2c, i2s_slave, onewire x3, spi_mode1, oc_answer, arb_rw.
- **Compiler bugs, open:**
  - flag_stable_start: a hold after a drive (section 5).
  - spi_pair: overrun, C only.
  - modbus_start_bits: cut at 1.2M cycles, and the reply never comes. A real failure, not a cap.
  - The checker's slot refusals at 7 entries: flag_fuzz_hold, flag_fuzz_clocked_hold, fuzz_nrzi_grid (8 slots on a table of 7).
- **Hardware:**
  - until_odd: a partial-word read.
  - lanes: a 2-lane group, or redefine the test on the 4-lane group.
  - heldout-4 H1: wider anchors.
- **Long-test cost:** ir_nec x2 and modbus_errors (11 runs) stay at 400k.
  Run them in a separate long job.

To resume: branch r4-fit (origin). The gate is `.gate.sh`, which is not
committed; its steps are in section 5. Compare runs with burst
1c07fb7c. Tests from the bench's harness: tools/rev/e2e.sh.
