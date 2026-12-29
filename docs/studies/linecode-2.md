# Shared line coders (study, r4-coder2, 2026-12-29)

Question (owner, 2026-12-30): put several coded protocols on one chip, on
any port, at the same time. Share hardware as the barrel does (one shared
engine, per-thread state). If one design can replace all the old line
hardware, retire it: Manchester mode, the pulse path, inversion, F2's
stuff / nrzi / pair, the old code table, and their special cases in the
software, compiler and DSL. 10BASE-T (3-cycle half bits at 60 MHz, resync
on every mid-bit edge) must work on the new design.

Base: `origin/r4-linecode` (e3e81bb: [linecode.md](linecode.md), its
reference `coder.ml` and the one-port `coder.v`), merged with
`origin/dsl-v4` (f89b719). Package C: 6 ports. Before this study C had
12.6k µm² of routing margin, and the coder replaces about 2.3k of old
features. This is a study: the RTL is scratch, in
`linecode-src/`. No design file changes.

## 0. Answer

**One bank of code rows shared by the chip, and a small stepper on every
port** (design S below). The shared part is the bank, not the engine.

- **The bank** holds R = 8 rows of 13 bits: linecode's table rows plus an
  end flag. It holds every code in the image. The image builder packs the
  codes into it; a code whose rows begin another code's shares them. It is
  loaded with the image and stays constant while the image runs.
- **Each port** has:
  - its coder state: s (3 bits) and pl (1 bit);
  - its config: base, din, dout, inv, and the carrier with its net;
  - one 8:1 row mux, and the step function of linecode section 1.
- A port's **base** is where its code starts. A transmitter and a receiver
  of the same code can use different bases, so a receive-only hunt is just
  extra rows. The 10BASE-T receiver has 4 hunt rows in front of
  Manchester's 3; the 10BASE-T transmitter starts at base 0 of the same
  rows.
- **What this gives:**
  - any code, on every port, at once (6 coded lines on C), on any pin
    through the pin mux;
  - no rate limit: each port steps in the cycle of its own event, so
    there is no schedule;
  - one step function: linecode's `tx_cell` / `rx_cell`, unchanged.
- **Measured on the prototype** (`shared.v`, hw/barrel_area.sh method),
  6 ports, R = 8:
  - **16.0k µm², 2.27 ns block path**, with every case in section 5
    passing (all 6 ports running at once);
  - the bank is 3.26k, each port 2.13k (the row mux 0.80k, the stepper
    0.54k, its config 0.34k, its state 0.2k);
  - the per-port tables of linecode come to 33.6k for the same 6 ports.
- **The barrel idea does not pay here.** Timesharing one coder engine
  across the ports (designs R and E, section 2) costs more than S: 20.2k
  to 22.0k at R = 8. A coder step is smaller than the per-port state
  needed to hand it to a shared engine: a row register, or the next cell,
  with its pending flags. Ethernet's 3-cycle cells force one engine for
  every 2 ports, so most of the engines come back. Sharing pays for
  storage (6 tables become one bank: −17.5k), not for the step.
- **10BASE-T works with one change to the port's resync rule**: an edge in
  the read's own cycle must re-time that read too (section 6). This was
  simulated on the real tport (Cyclesim). The port reads 3-cycle cells
  with rsy on both edges; the coder's eth_rx hunts the SFD and decodes.
  - At ±0.01 % skew and up to ±3 % skew there are 0 payload bit errors in
    every case, including 1500-byte frames and 0-40 lost preamble cells.
    With ±0.5 cycles of edge jitter there are also 0 errors.
  - Both this and the old manch mode fail at ±0.75 cycles (12.5 ns). That
    is the 60 MHz clock's limit, not the coder's.
  - Without the rule change it fails: 4 bit errors in a 1500-byte frame at
    +0.01 %, and 15 to 473 errors at +0.1 % to +3 %.
  - TX: each cell lasts exactly 3 cycles, and the pin decodes to the
    frame.
- **Budget.** On C, 6 coded ports add about +14.6k net. That is 16.0k,
  plus an estimated 0.9k to integrate with the word logic, minus the 2.3k
  of old features. This is about 2k over the 12.6k margin. So the number
  of coded ports is a package parameter:
  - **4 coded ports: +10.4k net** (2.2k margin left; 4 coded lines at once
    on any pins);
  - 5 ports: +12.5k (fits only just);
  - 6 ports: needs the routed run, or the lean row format (section 7:
    −1.0k to −3.0k).
- **Retire** (section 9):
  - manch on every port;
  - F2's stuff, nrzi (rel and inv) and pair;
  - the old code table (`Tport.Code`, x2..x5);
  - the DSL's `coding` type, `Coding.*`, `~inverted` and `stuffed`, which
    all become one `Coder.t`;
  - the compiler's Manchester, NRZI, stuffing and cell-coding lowerings;
  - the ghost's per-feature cases.
- **Keep:** hs (USB's SYNC hunt, HDLC's flag hunt), lend, es, rsy, ck,
  co, od, mon / arb, stamp and lanes. These are framing and timing, not
  coding.

## 1. The candidates

Every design runs the same step: linecode's section 1, written once as
`cstep` in `shared.v` and as `tx_cell` / `rx_cell` in `coder.ml`. They
differ only in where the row comes from and who evaluates the step.

| | design | storage | per port | shared logic |
|---|---|---|---|---|
| P | linecode: a table per port | 6 x 96-bit table + 16-bit config | its table, mux, stepper | none |
| **S** | **(a) a shared bank, a stepper a port** | **1 bank (R rows)** | **s, pl, config, R:1 row mux, stepper** | **none** |
| R | (a) with a barrel fetch: a row register per port, D fetch datapaths refilling it (port p every N/D cycles) | 1 bank | row register (13 flops), next address, stepper | D x (port mux + R:1 row mux) |
| E | (b) one coder engine per N/D ports (barrel style): it steps the port in its slot; the port keeps only its state and the cell the engine left it | 1 bank | s, pl, the next cell (8), RX pending / result (5) | D x (port mux + row mux + stepper) |
| C | (c) coding by the threads: the port shifts raw cells, software expands / decodes with LDX tables | data SRAM tables | none (rel / inv bits) | the barrel's slots |
| D | (d) prior art | see section 4 | | |

## 2. Area and path, measured

Prototype `linecode-src/shared.v` through `sharea.sh`, the
hw/barrel_area.sh method:
- yosys + abc area script, CMOS5L typ;
- OpenSTA, no wires, longest path to a register;
- latches with a clock gate per register (tport's config scheme);
- asynchronous reset, as tport has.

N is the number of ports, R the bank's rows, D the engines or fetch
datapaths. µm² is the whole block (bank included).

| design | N | R | D | µm² | latches | flops | path ns | 6 ports at 3-cycle cells |
|---|---|---|---|---|---|---|---|---|
| P (linecode coder.v x N) | 1 | 8 own | - | 5,634 | 118 | 5 | 2.05 | - |
| P | 6 | 8 own | - | 33,563 | 708 | 30 | 2.31 | yes |
| **S** | **6** | **8** | - | **16,036** | 178 | 24 | **2.27** | **yes (no schedule)** |
| S | 6 | 12 | - | 25,243 | 264 | 30 | 2.23 | yes |
| S | 6 | 16 | - | 30,701 | 328 | 30 | 2.18 | yes |
| R | 6 | 8 | 3 | 21,975 | 178 | 109 | 2.92 | yes (a fetch every 2 cycles) |
| R | 6 | 16 | 3 | 33,100 | 328 | 127 | 2.97 | yes |
| E | 6 | 8 | 3 | 20,216 | 178 | 106 | 5.46 | yes (a slot every 2 cycles) |
| E | 6 | 16 | 3 | 30,572 | 328 | 118 | 5.92 | yes |
| E | 6 | 8 | 2 | 18,704 | 178 | 106 | 4.65 | no: a slot every 3 cycles misses reads 2 apart |
| E | 6 | 16 | 2 | 27,983 | 328 | 118 | 4.82 | no |
| E | 6 | 16 | 1 | 24,359 | 328 | 118 | 4.55 | no: cells ≥ 6 cycles |
| S | 1 / 2 / 4 / 5 | 8 | - | 5,378 / 7,569 / 11,722 / 13,812 | | | ≤ 2.18 | |

S's parts, synthesised alone:

| part | µm² |
|---|---|
| bank, R = 8 x 13 bits | 3,257 (112 latches with the gates) |
| bank, R = 16 x 15 bits | 7,365 |
| row mux 8:1 x 13 bits (per port) | 798 |
| row mux 16:1 x 15 bits (per port) | 2,013 |
| stepper `cstep` (per port) | 539 |
| port config, 11 latches and a gate (per port) | 343 (283 without carrier) |

**Why the barrel-style designs lose.**
- **The step is small.** The stepper is 0.54k and the row mux 0.80k.
- **The hand-off costs as much.** To move the step into a shared engine,
  each port needs registers it did not need before:
  - R: a 13-bit row register plus a valid bit and the next address, about
    18 flops (0.9k);
  - E: the next TX cell, the RX pending cell and the result, about 17
    flops.
  - That is as large as the mux and stepper they replace.
- **The rate requirement brings the engines back.**
  - A port reads at least a + 1 cycles apart. Ethernet needs a = 1, so its
    reads can be 2 apart after a resync. A transmitter's change can also
    come 1 cycle after its read (rsy in the change phase).
  - So every port needs service within 2 cycles of each step. That is
    G = 2, and D = N / 2 = 3 engines for 6 ports.
  - The brief's worst case, 6 ports with one lookup per 3-cycle cell, is
    2 lookups a cycle on average, but 3 for deadlines. E with D = 2
    (G = 3) needs a per-port cell FIFO and a later RX result; its TX would
    need its successor 1 cycle earlier. Both change the port contract.
  - D = 1 serves cells of 6 or more cycles only, so it cannot run
    Ethernet.
- **The barrel is the opposite case.** A thread's state is its PC and its
  flags, while the shared datapath (ALU, register file ports, decode) is
  far bigger. Here the shared datapath is no bigger than a port's state.
- **S's cost grows with R in every port.** A bigger bank (R = 16) makes S
  30.7k, and then E with D = 1 (24.4k) would win, but it cannot run
  Ethernet. R = 8 is the size at which S wins and everything in section 5
  fits.

**Path.** S's block path is 2.27 ns: the row mux, the stepper, and then
the state flop. In tport it sits between the head bit and the level flop
(TX), and between the read and the shift (RX), as linecode's coder does.
The uio port's path today is 5.49 ns, so with S it is about 7.8 ns. The
60 MHz cycle is 16.7 ns.

## 3. The recommended design (S)

**Bank** (chip-wide; host map `0x3300 + r`, written with the image as the
pin mux is, before any thread runs; constant afterwards):
- row r = {end, e1, e0}, with e = {n (3 bits), t, z, y}: 13 bits;
- end: a frame with no bits left stops before this row's cell (linecode's
  `ends`, now one flag per row);
- R = 8: a generator parameter (package C: 8).

**Port config** (x15; or bits 4..14 of x1, which are free today):

| bits | field |
|---|---|
| 0 | on |
| 1 | din |
| 2 | dout |
| 3 | inv |
| 4 | car |
| 6:5 | car's net |
| 10:8 | base |

The aux mode bits of linecode are gone: aux is always z ^ (dout & pl) ^
inv.
- A code without its own aux has z = ~y in every entry. The compiler's
  `to_hw` does this.
- Then the aux is the pin's complement (USB's D-, 10BASE-T's TD-), and the
  sender's constant rows are the reader's.
- A raw cell's aux is the complement of its level.

**State:** s (3 flops) and pl (1 flop).
- fresh (an item from idle, after a segment or after a raw word):
  s := base, pl := the line's level;
- each E_read: s := e_x.n, pl := the cell's level.

**The step** is linecode section 1, unchanged (`cstep`):
- TX: x = kt ? y0 : d ^ (din & pl), where kt = (y0 == y1) & (z0 == z1).
  - level = e_x.y ^ (dout & pl) ^ inv;
  - take = e_x.t;
  - need = ~kt;
  - stop = need | end.
- RX: c' = c ^ inv ^ (dout & pl). x = kr ? c' : (y1 == c'), where
  kr = y0 == y1.
  - emit = e_x.t;
  - bit = x ^ (din & pl);
  - mis = kr & (c' ≠ y0).

inv acts before od's level-to-enable map: pin_o = lvl & ~od. So PECI's
wired-OR as `Od` + `Coder.inverted` works; dsl-core.md L6 asked about
this.

**Hunts as rows.** `Coder.hunt ~pattern c` prepends nothing: it appends
the KMP automaton of a cell pattern after c's rows.
- These are RX data rows that take nothing. The match goes to c's start.
- The receiver's base is the hunt's first row. The sender's base is c's,
  and the rows are the same.
- 10BASE-T: the preamble's cells are (0110)*. In any phase, the first 0101
  is the SFD's closing 11. So the hunt is 4 rows, and Ethernet takes 7
  rows in all.
- Long or noisy patterns stay on hs: USB's SYNC (9 rows with the stuffing)
  and HDLC's flag (15).

**The rest is linecode's section 2, as is:**
- raw words (OUT aux 3 → f[12]);
- the word end: a word owns its constant cells up to the next data cell,
  or up to an end row after its last bit;
- the timing bounds from `cells_per_bit`;
- lend's "violation" end source;
- mon / arb: the readback goes on as a receive in the same state;
- the cond nets for the carrier, rnet and two-pin receives;
- not with lanes or stamp.

## 4. The other candidates

**C: coding by the threads.** The port already shifts raw cells (an NRZ
word is a word of cells) and resyncs. Software would expand bits to cells
and decode them with LDX tables. Slot costs at C's 8 slots a thread:

| line | software per word | cycles | slots |
|---|---|---|---|
| 10BASE-T TX | a 16-entry nibble → 8-cell table, 2 LDX + SHL / OR + OUT, about 5 ops a byte | 48 a byte | 1 (plus CRC and framing: 2) |
| 10BASE-T RX | 16 cells → 8 bits: 2 LDX on a 256-entry table (a quarter of the 1024-word data SRAM) + OR, plus the violation check, about 6 ops | 48 | 2 |
| USB FS (P = 5) destuff | data-dependent bit removal, about 3 ops a bit | 80 for 16 cells | about 5 |
| CAN, HDLC, USB LS | software stuffing today | | 1-3, 2, 2 |

C needs no area. But USB FS's stuffing does not fit in software, so F2
(or a coder) stays for it. Every coded line then costs slots, and 4
threads are shared by everything. Rejected: it cannot retire F2.

**D: prior art** ([prior-art.md](prior-art.md)).
- **RP2040 PIO.** Four state machines share one 32-instruction memory.
  Each has its own PC and reads the shared memory through its own port
  every cycle. That is S, with instructions in place of rows. PIO shows
  that this sharing scales: the store is shared and the per-unit read is
  cheap.
- **NXP FlexIO.** Shifters and timers, no tables. It does Manchester
  through timer tricks and has no stuffing. That is our port without the
  coder.
- **P2 smart pins.** About 30 fixed modes on each of 64 pins: the
  special-case approach this study retires.
- **XMOS.** SERDES ports and clock blocks, with coding in software
  threads: C. Their Ethernet and USB go through PHYs.
- **Ubicom IP2022 SerDes.** Two SERDES units with hardware Manchester,
  NRZI and stuffing modes, which software assigns to pins. That is a pool
  of special-case coders.
  - The general form is K steppers attachable to any port. Here it costs a
    crossbar: each coder needs a 6:1 select of about 6 inputs (0.6k), and
    each port a K:1 select of 7 outputs.
  - For K = 4 that is about 14.9k against S's 11.7k for 4 ports. The pin
    mux already gives "any pin". Rejected.

None of these generalises better than S. PIO is S's own pattern.

## 5. Codings covered, and lines at once

The 25 codes of linecode section 3 run unchanged. coder.v still matches
the reference on all of them, and `check` (W1-W3) passes. The set-4 needs:

| need | how | checked |
|---|---|---|
| carrier (SIRC, NEC, X10) | the port's car gate | in the prototype (CAR), as linecode |
| Manchester violations (DP AUX sync, 1553) | TX: raw cells; RX: Manchester's constant-row violation (mis), lend's violation end | linecode's tests |
| resync (10BASE-T, BMC / LTC drift, USB PD) | rsy (both edges), with the rule change of section 6 | the 10BASE-T sweep (section 6) |
| variable-rate pulses (PECI) | the cell timer's a / b from registers (dsl-core's `Rate {a; b}` registers); the 5-row PECI table | rt |
| APM (AS-i) | `apm`: 4 rows on a pin pair. A rise of the Manchester wave pulses +, a fall pulses −, so the signs alternate. RX: a cond-unit SR of the two comparator pins, read by a Manchester port (rnet) | against an independent encoder (ref_apm) |
| inversion (IrDA, S.BUS2, KNX) | the port's inv bit | rt |
| hunt in the decoder (10BASE-T SFD) | `Coder.hunt`: 4 rows | 200 frames, 0-40 cells lost |

**Lines at once.** `tb_shared.v` runs sb_top with 6 ports, each on its
own code and base, all at once.
- Each port's events come at its own random gaps, back to back (an event
  every cycle) included. RX cells are flipped at random.
- The outputs are checked against coder.ml on every event (`check.sh`).
- All pass, 0 errors.
- Three injected mutants (the TX constant-row rule, the next state, the
  read rule) give 257, 748 and 292 errors.

| bank (rows used / R) | the 6 ports |
|---|---|
| eth (8 / 8) | 10BASE-T TX @0, 10BASE-T RX (hunt) @3, Manchester RX @0, NRZ TX @7, Manchester II (inv) TX @0, inverted NRZ RX @7 |
| usb (8 / 8) | USB TX @0, USB RX after SYNC @1, NRZ TX, USB RX @0, NRZ RX, USB TX @1 |
| can (8 / 8) | CAN TX, CAN RX x 2, BMC TX x 2, BMC RX |
| pulses (7 / 8) | WS2812 TX / RX x 3, NEC TX / RX x 3 |
| pairs (7 / 8) | ARINC 429 TX x 2, SpaceWire TX x 2, NRZI TX / RX |
| ami (7 / 8) | AMI TX x 2, ARINC TX x 2, NRZI TX / RX |
| asi (8 / 8) | AS-i APM TX x 2, Manchester TX / RX, NRZ TX / RX |
| mix16 (16 / 16, the R = 16 build) | USB TX and RX, CAN TX and RX, 10BASE-T TX, Manchester RX |

**Capacity.** The limit is R rows for all of an image's codes. Some
examples at R = 8:
- 10BASE-T TX + RX + NRZ;
- USB + NRZ;
- CAN + BMC;
- APM + Manchester + NRZ.

Combinations past 8 rows are refused by the image builder, with the lines
named. Examples: USB + CAN = 13, or 10BASE-T + CAN = 13. Such a
combination could share a code across ports with a time-shared program,
which is not the case here. These need R = 16, or two images.

## 6. 10BASE-T: timing and simulation

**Cycle-level argument (S).**
- The stepper is combinational in its port's event cycle.
  - TX: at E_change (cycle c) the level comes from the row of s and the
    head bit. It goes to the pin flop and is on the pad at c + 1, as an
    NRZ bit's would be.
  - RX: at E_read (cycle r) the cell c = pin_s(r) = pad(r − 2) is decided
    in that cycle, and its bit shifts in at r, as an NRZ read's does.
  - There is no queue and no latency change. The only rate limit is the
    port's own.
- 10BASE-T at 60 MHz: a half bit is 50 ns = 3 cycles, so one cell is
  a = 1, b = 2.
  - The sender changes at E_change and is exact.
  - The receiver uses rsy on both edges. Each edge re-times the cell, and
    the read samples the pad 1 to 2 cycles after the true edge, which is
    the middle of the 3-cycle cell.
  - Mid-bit edges come every 6 cycles at most. Between edges the timer
    runs one cell (3 cycles), and the drift over 6 cycles is 6ε (6e-4
    cycles at 0.01 %).
- **The resync rule needs one change.** Today an edge in the read's own
  cycle (p_rd and tick) does not re-time the read. The read happens, and
  the grid stays one cycle ahead of the edge.
  - With a = 1, the next free-running read then samples exactly at the
    following cell boundary. If the other side is slower (ε > 0), that
    sample is still in the old cell.
  - The fix, in tport.ml's event logic:
    - `erd` loses `p_rd & tick & rs_ok`;
    - `load_a` gains `p_rd & rs_ok` (whatever the tick).
    - So the read is a cycles after the latest edge of its read phase,
      always, and the old exception goes.
  - This is a Tport version bump (rsy semantics), with the ghost's rsy
    case and the proofs to redo.
  - CAN at 60 cycles a bit is affected only when an edge falls exactly on
    the sample cycle. The read then moves a cycles later, which is the
    same full re-time an edge one cycle earlier gets today.
  - hw/test (`dune build @hw/test/runtest`, test_tport included) passes
    with the change and no expectation changes: no existing test puts an
    edge in a read's own cycle. The rsy proof is not yet redone.

**Simulation** (`linecode-src/eth.sh`, `eth_tport.ml`):
- the real tport (hw/src/tport.ml, Cyclesim, `Tport.default`): the stock
  port and the patched copy `tport_rsy` (the two-line change above);
- RX: the other side sends Manchester (802.3) cells of 3(1 + ε) cycles,
  from a random fractional phase.
  - Each edge gets uniform jitter of ±J cycles.
  - The first 0-40 preamble cells are lost; there is a TP_IDL-like high
    tail.
  - The port reads raw 16-cell words with rsy (rise and fall), a = 1,
    b = 2.
  - The cells read go through `Coder.decode eth_rx`. These are the cells
    the port's coder would step on at the same E_reads: the coder does not
    change the timer.
  - Errors are counted as payload bit errors.
- The old manch mode on the same waves (a = 4, the compiler's 3p/4) is
  shown for comparison.
- TX: the coder's cells, 16 to a word, a = 1, b = 2.

| skew ε | jitter J (cycles) | frames | stock port + coder | **rsy rule + coder** | manch mode |
|---|---|---|---|---|---|
| 0 | 0 | 20 | 0 | **0** | 0 |
| +0.01 % | 0 | 20 | 0 | **0** | 0 |
| −0.01 % | 0 | 20 | 0 | **0** | 0 |
| ±0.1 % | 0 | 10 + 10 | 15 / 0 | **0 / 0** | 0 / 0 |
| ±1 % | 0 | 10 + 10 | 83 / 0 | **0 / 0** | 0 / 0 |
| ±3 % | 0 | 10 + 10 | 473 / 0 | **0 / 0** | 0 / 0 |
| +0.01 % | 0.25 | 10 | 0 | **0** | 0 |
| ±0.01 % | 0.5 (8.3 ns) | 10 + 10 | 0 / 0 | **0 / 0** | 0 / 0 |
| ±0.01 % | 0.75 (12.5 ns) | 10 + 10 | 1842 / 1180 | 2075 / 1315 | 1050 / 1398 |
| +0.01 % | 1.0 | 10 | 2315 | 2403 | 2447 |
| ±0.01 %, a 1500-byte frame | 0 | 1 + 1 | **4** / 0 | **0 / 0** | |

TX, as the coder sends it: 1152 cells (72 bytes), each exactly 3 cycles
(0 cycles off the grid), and the pin decodes to the frame.

So the coder with the resync rule matches the manch mode on every case
here. It tolerates ±3 % skew and ±8.3 ns of jitter. Both fail at
±12.5 ns. 802.3 asks ±13.5 ns, which a 3-cycle cell at 60 MHz cannot give
either way. verification-oracles.md measured ±10 ns for the RTL manch
mode with its own jitter model. The table was run with `Random.init 11`.

## 7. Budget and options (package C)

Today C's coding features are 2,281 µm² (linecode 4.2):
- uio: stuff, nrzi, pair and manch, 1,558;
- lead: manch, 143;
- uo: manch, 145 each (x4).

S's integration with the word logic is estimated at about +0.15k a port
(counting takes, need / stop into the word end). It replaces stuff's own
gating, and is ±20 % as in linecode 4.3.

| option | adds | removes | net | margin left (of 12.6k) | coded lines at once |
|---|---|---|---|---|---|
| S, 6 ports, full rows | 16.0 + 0.9 | 2.3 | **+14.6k** | −2.0k: needs the routed run | 6 |
| S, 6 ports, no carrier (car via a second port's co and the cond unit) | 15.0 + 0.9 | 2.3 | +13.6k | −1.0k | 6 |
| S, 6 ports, lean rows (no z, no end, no carrier) | 13.0 + 0.9 | 2.3 | +11.6k | +1.0k | 6, but no pin pairs (ARINC, SpaceWire, AMI, APM) |
| **S, 4 ports (lead, uio, 2 uo), full** | **11.7 + 0.6** | **2.3** | **+10.0k** | **+2.6k** | **4, on any pins (pin mux)** |
| S, 5 ports, full | 13.8 + 0.75 | 2.3 | +12.3k | +0.3k | 5 |
| linecode P1 (one coder port) | 5.6 + 0.3 | 2.3 | +3.6k | +9.0k | 1 |

Cheaper row formats:
- no end flag: −0.8k on 6 ports. The compiler then appends raw tails
  (NEC's stop burst, Miller's end).
- per-row carrier bits with one chip-wide carrier net: −0.4k.
- the config in x1's free bits: −0.36k.

## 8. The spec, the ghost and the proof: one semantics

- **One step function**, written once as a functor over `Hardcaml.Comb.S`
  (the `Ir_eval` pattern, certify.md section 3(4)): `Coder.step`, which is
  `cstep`. The port uses it over Signal, the interpreter over Bits, and
  the validator over Smt_comb.
- **The bank is configuration.** In each port's proof the bank's 104 bits
  are free inputs, held constant (they are written only at load). So one
  k-induction per port class covers every code and every packing.
  - A port's property is linecode section 5's: pin, aux, take or emit,
    bit, mis and the next state equal the ghost's at each event.
  - Sharing adds no proof obligation. Nothing in S is scheduled, so there
    is no slot or latency invariant. Designs R and E would add both:
    "the row or cell is there by the next event", and the RX latency in
    the ghost.
- **What the ghost loses:**
  - manch's TX and RX;
  - the code table (registers, phases, decode);
  - F2's stuffing (run, pend, trl, the stuff error), nrzi (rel, inv) and
    pair. That is about 127 lines on r4-tier2-ahead's tport_props.
- **What it gains:** one coder state (s, pl) per port, one call of the step
  per event, the bank as inputs, and the word end rule (need / stop), which
  replaces the stuffing special cases.
- **What stays per feature** (not coding): lend, keep, ahead, hs, rsy
  (with its new rule), es, ck, co, mon / arb.
- **The validator** (certify.md) gains `bank <rows>` and `coder p <x15>` in
  the certificate. It checks them against the image's `Coder.pack`, a
  pure function, and checks `Coder.check` (W1-W3) for each code from its
  base.

## 9. The DSL: one coder concept (with dsl-core.md)

dsl-core.md (origin/r4-dslcore) already makes the coder a port's
configuration record. Its `code` field is "the linecode `Coder.t`". This
study fixes what that value is, and how an image's lines share the
hardware:
- `code : Coder.t` stays the one concept. The library builds it:
  - the line codes: `nrz`, `nrzi`, `manchester`, `manchester_ii`,
    `biphase_mark` / `_space`, `diff_manchester`, `miller`;
  - `stuffed` (usb, hdlc, can);
  - `pulses` (ws2812, dshot, nec, sirc, dcc, joybus, peci, knx);
  - the pin pairs: `arinc`, `spacewire`, `ami`, `apm`;
  - `inverted`, and `hunt ~pattern`.
- `stuff` leaves the record, as dsl-core already plans.
- `hunt` stays one concept. The compiler places it:
  - as table rows when the pattern's automaton fits the bank's spare rows
    (10BASE-T: 4);
  - otherwise on hs (USB SYNC, HDLC flags);
  - or it refuses, with the line named.
- `until` gains `Violation`. `Word` gains `raw`, as dsl-core lists.
- **The image builder** packs the image's codes into the bank
  (`Coder.pack ~rows`: largest first; a code whose rows begin a placed
  code's shares them, as a hunt's do). It gives each line's port its base.
  It refuses with the lines named and the rows needed, for example "the
  codes need 13 rows, the bank has 8: usb on uio 2, can on uo 1".
- **What the DSL loses:**
  - `coding = Nrz | Nrzi | Manchester | Cells`;
  - the `Coding` module (`cells`, `biphase_mark`);
  - `line ~coding` and `~inverted`;
  - the `stuffed` item;
  - Manchester's own reader rule (an edge, then 3/4 bit), which becomes
    the table reader with rsy;
  - `Timing.pulses` for alphabets on a cell grid, which become
    `Coder.pulses`.
  - What stays in the library is `Timing.pulses` for tolerance-matched
    alphabets (1-Wire, HDQ, PT2262), on segments and stamps.
- **What it keeps:** `cells` (raw words), `coded ~else_` (violations) and
  `chars`.

## 10. Retirement list

**Hardware** (tport.ml, bchip.ml, pkg.ml), with a Tport version bump:

| retired | where | replaced by |
|---|---|---|
| mode bit 3 manch: TX (~bit then bit) and RX (edge plus blanking), `mrx` / `mid` paths, the "at most one of manch, ck, stamp, co" rule's manch part | tport section 1, 3, events | the Manchester rows + rsy |
| the line-code table: x2..x5, features code / code_rx, 3-phase timing (esub, sp, k3), state cst, `Tport.Code` (147 lines), section 7 | tport | the bank |
| F2's stuff (x6: run, prv, pend, trl, stuff error), x9 rel / inv / pair, pkg tokens `+stuff +nrzi +pair`, `-code` | r4-tier2-ahead tport, pkg.ml | the bank (stuffing rows), dout, inv, z |
| x6 / x7 "A/B features not built" text for stuff | tport section 8 | (gone) |
| added | | bank (host map 0x3300 + r, 8 x 13 latches), per-port x15 (or x1 bits) coder config, `cstep` per port, OUT aux 3 raw → f[12], lend esel "violation", the rsy rule (section 6) |

**Ghost and proofs:** tport_props' manch, code-table and F2 cases go. The
coder property per class (`tport_coder.sby`) replaces F2's
`tport_line.sby`. The rsy property is updated for the new rule.

**Compiler and interpreter** (mentions in dsl-v4 today):
- barrel_lower.ml:
  - Manchester 13 (`Pm.manch`, the manchester_gap read point);
  - Nrzi 50;
  - software stuffing 46 (dsl-core: about 340 lines);
  - `~inverted` 17;
  - pulses 49, in part: the cell-grid alphabets move to `Coder.pulses`;
- barrel_model.ml: Nrzi 16, stuff 23, inverted 13, pulses 51, Manchester
  6 (one coder step instead);
- proto.ml / ir.ml: `coding`, `Coding.cells`, the stuffed item. These
  become the coder;
- barrel_image.ml: the Manchester class checks (3), replaced by `pack` and
  the bank refusal.

**DSL** (proto.mli):
- the `coding` type, `module Coding`, `?coding`, `?inverted`, `stuffed`;
- their doc text (lines 290-520);
- `?coder:Coder.t` replaces them.

**Docs:**
- tport.ml sections 1, 7 and 8 (Manchester, code table, stuff);
- barrel-rtl.md's coding parts;
- flow.md's version table: Tport +1;
- linecode.md section 4.3 (placement), which this study supersedes.

**Kept:** hs, lend, es, rsy (new rule), ck, co, od, mon / arb, stamp,
lanes, rnet, tick.

## 11. Risks and owner decisions

**Risks:**
1. **Area.** Six coded ports are about 2k over the margin. The ±20 %
   integration estimate is on top of that. Decide the port count after
   drop 2's routed run, or take 4 now.
2. **The rsy rule** changes a proven port semantic. CAN, USB PD and DALI
   receive paths go through rsy and need their e2e rerun.
3. **Bank capacity.** At R = 8, USB + CAN (13 rows) cannot share an
   image. R = 12 costs +9.2k on 6 ports.
4. **Schedule.** This is linecode's estimate plus the bank and the packing:
   - RTL: 1.5 agent-days;
   - ghost and proofs: 1.5;
   - compiler (`pack`, the bank image, raw words, the lowerings): 3;
   - e2e on usb_fs, can, eth10, dali.

**Owner decisions:**
- (a) the number of coded ports: 4 now (+10.0k), or 6 if the routed run
  allows (+14.6k);
- (b) the full row format (z, end, carrier), or a leaner one (−1.0k to
  −3.0k; pin pairs are lost without z);
- (c) the rsy rule change (needed for 10BASE-T on the coder), or keep
  manch on one port for 10BASE-T only (+0.14k) and leave rsy as it is;
- (d) R = 8, or a bigger bank for USB + CAN images.

## 12. The prototype (`linecode-src/`)

- `coder.ml`: the reference (linecode's), now with:
  - a per-code `base` and `rx_only`;
  - `hunt ~pattern` (KMP rows);
  - `to_hw` (aux as z);
  - `pack ~rows` (the image's codes in one bank, shared prefixes);
  - `eth_tx` / `eth_rx` and `apm` (with `ref_apm`);
  - the shared-bank tests: the 10BASE-T hunt over 200 frames, each packed
    code against itself alone, W1-W3 from each base;
  - the scenarios' vectors (`shared_*.svec`).
  - `ocaml coder.ml [dir]` runs it as a script; it can also be linked as a
    module (eth_tport).
- `shared.v`:
  - `cstep` (the one step);
  - `bank`, `rowmux`, `ccfg`;
  - the four designs: `sb_top` (S), `rr_top` (R), `ce_top` (E), `pp_top`
    (P, six coder.v's).
- `tb_shared.v`: sb_top, 6 ports at once, against the vectors.
- `check.sh`: the model, coder.v (tb.v) and sb_top on every scenario
  (R = 8 and 16). All 0 errors.
- `sharea.sh`: the section 2 table (`sharea.sh "sb_top N=6 R=8" ...`),
  through hw/barrel_area.sh.
- `eth.sh` + `eth_tport.ml`: section 6's sweep. It builds in a scratch
  dune directory inside the repo, removed afterwards. It runs the stock
  tport, then the copy with the rsy rule (a sed of two lines). It takes
  about 1 minute.
