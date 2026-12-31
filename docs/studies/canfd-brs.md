# CAN FD bit rate switch (BRS) and transmitter delay compensation (TDC)

A study for the owner (W7f item 5). Decided: A (b + d), built in r5 W3d
as tport 7's features alt and shadow (hw/src/port_spec.ml, the one
definition; docs/flow.md's table: R5 355.6k µm², +10.6k with C1's ifol
+0.1k). The `TPORT_VARIANT` variants are gone from hw/src/tport.ml:
the study's sources (canfd-brs-src) and section 4 run only at faa9e2d.
The boards: dsl/core/boards/can_fd.ml ~brs (500k / 2M) and ~tdc (4M,
the shadow words on can_rx's port); benches t_fanout_bus.ml can_fd_brs,
can_fd_tdc and their error cases.

## 1. The problem

ISO 11898-1:2015, CAN FD:
- **BRS.** In a frame with BRS = 1, the bit rate switches from the
  nominal rate to the data rate at BRS's sample point, so the rest of
  BRS is already at the data rate. It switches back at the CRC
  delimiter's sample point. The bit grid continues through both
  switches: there is no idle and no resync.
- **TDC.** At data rates where the transceiver's loop delay (TX to bus
  to RX, about 100-250 ns) is a large part of a bit, a transmitter checks
  its own bits at a secondary sample point (SSP). The SSP is the bit's
  start plus the measured delay plus an offset, and it may land after
  the next bit has started.

The core today (core.ml): a port's timing changes only by `Config`.
Config blocks until the port is idle, and the next item starts its grid
from the line's idle level. A readback (`check = Mon / Arb`) compares at
the bit's own read, `a` cycles after its change. So
dsl/core/boards/can_fd.ml runs the whole frame at one rate (BRS is sent
as given, at the nominal rate), and TDC has no form.

The rates at 60 MHz: nominal 500k is 120 cycles a bit. Data rates of
1, 2, 4 and 5 Mbit/s are 60, 30, 15 and 12 cycles. 8 Mbit/s is 7.5
cycles, which a whole-cycle timer cannot do. The loop delay is 6-15
cycles, plus 2 cycles of the chip's synchroniser and 1 of the pad. So the
plain readback (sample at `a` > delay) works up to about 2 Mbit/s with
real transceivers. TDC is needed only from about 4 Mbit/s.

## 2. Candidates

Area: hw/pkg_area.sh R5 (hw/barrel_area.sh's method: yosys and abc, IHP
CMOS5L typ, OpenSTA without wires), run locally one at a time (the GCE env has no PDK), the
four netlists built from the same tree. Each variant adds its logic to
all 6 ports, because R5's port classes all have the timer and mon.
These are single runs: the R5 synthesis varies by about ±1-2k from
run to run (abc), and the path by about ±0.4 ns (the shadow variant
reads 9.29 ns at -0.6k, which is noise, not its logic). b's longest path
(9.37 vs 8.84 ns) is within that noise band's top. Its alt mux sits in
front of the timer load, so a routed run should check it against
PNR1's slow corner (Fmax 40 MHz at R5).

| variant | what the port gets | core change | fields | Δ µm² (6 ports) | path ns |
|---|---|---|---|---|---|
| base (R5, off) | | | | 349.3k (0) | 8.84 |
| a. retime (Config of a / b while busy) | nothing (the RTL already loads `a` at a change and `b` at a read from the config registers; it is the barrel's PCFG that waits for idle) | Config of a Rate's a / b on a busy port takes effect at the next phase load; the switch lands where the thread's write lands | 0 (one rule) | ~0 (a non-blocking PCFG decode) | |
| b. second rate pair, item select (`rate`) | x10 a2, x11 b2 (12 bits each), a select bit per item (stored with it, current at its take), muxes into the timer's loads | `Rate {a; b; alt : (expr * expr) option}`, Word `alt : bool` | 2 | 357.4k (**+8.1k**, +1.35k a port; 174 latches, 7 flops) | 9.37 |
| c. TDC delay line (`tdc`) | x12 delay (4 bits), a 16-cycle history of the mon strobe and the driven level; with a delay set, a driven non-arb bit is compared with the read that many cycles later | coder `tdc : int` (cycles; or a measured register) | 1 | 362.1k (**+12.8k**, +2.1k a port; 180 flops) | 9.26 |
| d. shadow word (`shadow`) | an RX word with mon (`drive = false, check = Mon`, today a combination with no meaning) is sent by the coder (the expected cells and stuff bits) without driving, and each read is compared with the sent level (mis) | none: a meaning for an existing combination | 0 | 348.8k (**-0.6k**: within synthesis noise, ~0) | 9.29 |

### a. Retime: Config without waiting (rejected)
- The hardware already has this. tport loads `cnt` from the a / b
  registers at each phase (`load_a` at a change, `load_b` at a read).
  A CFG write to them while busy changes the next phase.
- The cost is in the semantics. The switch has to land in the BRS bit's
  `[change, read)` window: 90 cycles at 500k, and 30 for the switch
  back at a 2M data rate's CRC delimiter. Where the switch lands then
  depends on the thread's latency (its slots, the code between). No
  event marks BRS's change: `Taken` comes at the last read of the word
  before. So the core would need a new obligation, "this Config lands
  inside the window", which the schedule check must prove from
  thread-side times. At 5M (12-cycle bits, a 9-cycle window) no slot
  count meets it.
- It is the minimal hardware but not a sound core rule. Not recommended.

### b. A second rate pair, selected per item (recommended for BRS)
- **Rule** (Port_spec): each item carries a select (0: a, b; 1: a2, b2).
  An item's bits are timed by its pair. The phase from the last read of
  the item before it to its first change (that item's `b`) is already
  the new item's pair. The switch is therefore at the sample point of
  the last bit of the item before, which is exactly BRS's rule:
  - the word that ends with BRS is nominal, the next (ESI, DLC, ...) is
    fast;
  - the word that ends with the CRC delimiter is fast, the next (ACK) is
    nominal.
- **Resync** (rsy) re-times with the current item's `a`, so the data
  phase resyncs at the data rate.
- **Port_spec**: two 12-bit config registers and one item bit. The timer
  loads `mux k_alt a2 a` at a change, and `mux (take ? b_alt : k_alt) b2 b`
  at a read. `Times` gains the pair as a per-item input. The interpreter
  and validator follow from the one definition.
- **Core** (2 fields): Rate's `alt` (the data-phase pair, expressions
  like a and b), and Word's `alt` (the select). A Seg needs none:
  segments count cycles.
- **ISA / bus**: the select is a 14th bit of the port bus's `f`, so the
  broadcast bus grows from 80 to 81 shared bits. OUT needs the bit (an
  encoding bit or a second OUT form: Bisa bump). The measurement reads
  the select from f_late's bus bit (a live stand-in), so it counts the
  port's flop and muxes but not the extra bus wire or decode.
- **Checked in Cyclesim** (docs/studies/canfd-brs-src/run.sh; tport `rate`, a = b = 6,
  a2 = b2 = 2). Three 4-bit words, the middle one alt. Changes at
  8 20 32 44 | 52 56 60 64 | 72 84 96 108 120: the first word's last
  bit (44) is read at 50, so the fast phase starts there (52 = 50 + b2).
  The fast word's last read is at 66, and the nominal word starts at
  72 (= 66 + b). Off: 12 cycles throughout.
- **Users**:
  - CAN FD BRS (can_fd, can_fd_arbitration with BRS = 1) and CAN XL's
    data phase;
  - I3C SDR (held-out set 1 #6): the open-drain address header at a
    slower SCL, then push-pull at 12.5 MHz in the same transfer. It is
    the Clock_out timing's a / b, so the same pair; the od switch is a
    second, separate need;
  - a PECI client (held-out set 4 #10): the rate is measured from the
    first two bits, then the message goes on at that rate. That needs
    a2 / b2 written while the port is busy (variant a's write, but to
    the idle pair, so it is safe: the select decides when).

  No other protocol in docs/studies/heldout-1..4 or the board benches
  switches rate mid-frame. FlexRay, USB PD, PSI5, 1553 and DP AUX are
  one rate. ISO 7816 (after PPS), 1-Wire overdrive, POCSAG and IO-Link
  change rate at idle, which Config does today. LIN autobaud changes
  between bytes, where the UART port is idle and the start bit re-times.

### c. A TDC delay line in the port
- **Rule**: with a delay `t` (1..16 cycles), a driven bit that is not
  arb is checked not at its read but `t` cycles later, against the read
  then: ISO's SSP with a configured offset.
- Arbitration (nominal phase) keeps the plain check.
- ISO measures the delay at the FDF-to-res edge. Here a thread could
  measure it with a Stamp or an Edges port and write the delay, so that
  is library work.
- **Checked in Cyclesim**: a loop delay of 8 cycles, a = 3, b = 9. The
  plain check flags mis; with delay 6, no mis.
- **Cost**: 32 flops and two 16:1 muxes on every port, for one protocol
  at data rates of 4M and up. Not recommended.

### d. Shadow words: TDC by composition (recommended if TDC is wanted)
- **Rule** (Port_spec): an RX word with mon is a shadow word.
  - The port's coder runs it as a TX word, so its cells, stuff bits
    included, are the expected levels, but the pin is not driven.
  - Each read compares the line with the expected level and sets mis on
    a difference.
  - The word's reads are deposited as an RX word's are (keep).
- **Use for TDC**: the CAN node puts each data-phase word twice:
  - on can_tx, driven, `check = No`;
  - on can_rx's own port (a second port), as a shadow word.

  can_rx's port resyncs on the bus edges (rsy), so its sample point
  follows the received bits: the bit's start plus the loop delay plus
  `a`. That is the SSP, with no delay to measure. Both ports also take
  variant b's pair for BRS.
- **Cost**: a second port per CAN FD node (R5 has 6), the thread's
  second Put per word, and almost no area.
- **Core**: no new field. `Word {drive = false; check = Mon}` gets a
  meaning, refused today.
- **Checked in Cyclesim** (shadow, NRZ, rsy, 12-cycle bits): expected
  0110, line 0110: no mis. Line 0100: mis (off: no mis, as today, where
  mon without drive checks nothing).
- **Other users**:
  - echo-compare on a separate receive pin through a slow transceiver
    (LocoNet, RS-485 half duplex, LIN with a transceiver);
  - a bus monitor that checks a line against an expected word (a 1553
    or DALI monitor) without software compares.

## 3. Recommendation (A/B for the owner)

- **A (recommended): b + d**, about +8k µm² (b measured +8.1k, d ~0; not synthesized together) on R5's 6 ports, plus 1
  bus bit and an OUT encoding bit (Bisa bump).
  - CAN FD runs with BRS at a real data rate: 2M with the plain readback,
    and 4-5M with shadow-word TDC.
  - I3C's header-to-push-pull clock switch and a PECI client become
    expressible.
  - Core: 2 fields (Rate `alt`, Word `alt`) and one meaning for an
    existing combination.
  - Proofs: Port_spec's timer rule plus the shadow rule, through the one
    definition (tport_props, interpreter, cc).
- **B: no change.** CAN FD stays at one rate. BRS is honoured only as a
  flag, and the data phase runs at the nominal rate, as today. That is
  correct on a bus of our own nodes but not interoperable with real
  CAN FD nodes at BRS = 1. It costs 0 µm².

Cheaper partial options, if the area is tight:
- **b alone** (+8.1k): BRS up to 2M, no TDC. That covers the
  competition's likely CAN FD tests; real transceivers at 4M+ would
  need d.
- **b on fewer ports**: put the pair only on the Uo class (4 of 6
  ports), at about two-thirds of the area.

Not recommended:
- a: the switch timing would depend on the thread;
- c: 32 flops a port for a single protocol, where d covers it by
  composition.

## 4. Reproduce (at faa9e2d)

```
dune build ./hw/bin/gen.exe
for v in "" rate tdc shadow; do TPORT_VARIANT=$v hw/pkg_area.sh R5 _build/area_$v; done
```

With TPORT_VARIANT unset, the generated R5 top equals src/'s (checked:
cmp identical).
