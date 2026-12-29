# DisplayPort AUX channel, source (VESA DisplayPort v1.2, 2.7 / 3.4)

Base: origin/r4-heldout4 0f6ae74 (dsl-v4 d640727).

Files: dpaux.ml (dp_source on one inout uio pin: request with SYNC, COMM/ADDR/LEN, data, STOP; reply hunt, Manchester read, 400 us timeout), dpaux_test.ml (bench with a behavioural sink).
Feature probed: Manchester-II at 1 Mbit/s; the SYNC pattern (16 zeros + sync end, a 2 UI high / 2 UI low violation); the 400 us reply timeout; native and I2C-over-AUX requests. Spec caveat: written from memory (polarity and sync form cross-checked against patent text only); see the source header.

| variant | expressible | checker engine / barrel | slots | words (checker est / compiled) | speed vs standard |
|---|---|---|---|---|---|
| request: NRZ half-bit line (30 cycles = 1 UI), constant SYNC/STOP cells, data bits as 2 cells from a nibble table; all data in one frame (popped into an array first); reply: sync end found by timing high phases (~elapsed), fresh Manchester receive started 1.25 x the measured 2 UI after the sync end's fall, `stream ~count ~until:(stable high 3 us)` | workaround | pass / pass | 1 | 862 / 271 | 100 % (UI exact 0.5 us; replies at 0.45-0.6 us UI read) |
| direct: a Manchester line with a raw violation item ([cells "1100"]) for SYNC end and STOP; the Manchester reader taking the reply's sync end | no (language) | - | - | - | - |

jsc (CHIP_PKG=C): dp_source 271 words, 1 slot, 1 port, 3 watches, tables 17; hottest transfer P=30 send, 960/196 cycles.
Image, package C: `image board: fits (words 301, data words 85, slots used 1)`.

Bench (interpreter and barrel checker, 0 failures): the request wire decoded by the bench on the 30-cycle UI grid (26 zeros, sync end, Manchester-II bits, STOP, release; every edge on the grid) and the sink's reply 100 us after the STOP at its own UI:
- native read DPCD 00000, 4 bytes (request 90 00 00 03; reply ACK + 4 bytes, UI 0.5 us);
- I2C write MOT to 0x50, 1 byte (40 00 50 00 00; ACK, UI 0.55 us);
- I2C read MOT, 2 bytes (50 00 50 01; ACK 00 FF, UI 0.45 us);
- native read DEFER (UI 0.6 us);
- I2C address-only request (00 00 50, no LEN) with no reply: status Timeout exactly 24 000 cycles (400 us) after the STOP.
Every reply's first data bit is a 0, the case the Manchester reader gets wrong after a sync end.

e2e (RTL, CHIP_PKG=C, E2E_MAX_CYCLES=100000, the whole bench; local): **FAIL** `host pop dp_source.reply #0: want 0, got ff` (569 pin changes, no port faults; the request pins match). Diagnosis: the fresh Manchester receive must start inside the first data bit's first half (2.5 UI after the sync end's fall, +-0.5 UI = +-15 cycles); it is placed by a hold after the run that follows the fall, and on the RTL that run costs more (ops at 1 slot), so the receive starts after the first bit's middle, takes the next bit edge as a middle, and reads every bit inverted (00 -> FF). The interpreter's run is a few cycles. A target-independent start needs an anchor on the edge (`receive ~from ~at` on a Manchester line is refused: "its start is its first transition, either way: a port start event, hardware ask 6") or a reader that knows the violation.

## Gaps

1. **No raw cells on a Manchester line** (language). SYNC end and STOP are a deliberate violation (2 UI high, 2 UI low); `cells` is for NRZ and Coding.cells lines only. Workaround: send the whole request on an NRZ half-bit line with software Manchester (a 16-entry table, 2 lookups a byte). Smallest fix: allow `cells` on Manchester period lines (each cell a half bit). Classification: language.
2. **The Manchester reader cannot take a sync-end violation** (language). After the 1-bit-high/1-bit-low pattern it takes a bit edge as a middle when the first data bit is 0, and misreads the frame. Workaround: time the high phases, then a fresh receive started at 2.5 UI. Smallest fix: a `~hunt` on raw cells for Manchester (e.g. `receive ~sync:"1100"`), or Manchester resync on a violation. Classification: language.
3. **The fresh receive's start depends on run cost** (compiler / hardware feature): the e2e FAIL above. Smallest fix: `~at` (or an anchor on the triggering edge) for a Manchester receive, which needs the port start event (hardware ask 6). Classification: hardware feature.
4. **A separate send per data byte continuing the grid is late** (compiler/language cost model): pop + encode in the 15-cycle half cell before the next bit raised `Timing_violation` "a transfer continuing a bit grid starts 27 cycles late" in the interpreter. Workaround: pop all data into an array first and send one frame with a field per byte (16 branches). Classification: language (a `stream` with a per-word encoding, e.g. a table-mapped stream, would remove it).
5. Minor: the transceiver direction is the inout pin's drive (no separate DE pin): `line ~de` is refused with "a line code", but is not needed here.
