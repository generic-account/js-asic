# Futaba S.BUS2 telemetry sensor

Files: sbus2.ml (sensor: syncs on >= 1 ms idle + header 0F, reads the 25-byte frame (100 kbaud 8E2 inverted, raw NRZ characters), takes the slot group from the end byte (04/14/24/34), and in its slot (2000 + 660 k us after the frame's end) sends slot ID (bitrev5(slot) << 3 | 3) + 2 data bytes; tx through a buffer with oe), sbus2_test.ml (bench: behavioural receiver sending frames, two sensors at slots 3 and 13 on the wire), sbus2_ext.ml + sbus2_ext_test.ml (lang-ext).

No public Futaba spec: the slot numbers (2000 us, 660 us, the ID table, end bytes) are as the open implementations document them, from memory.

| variant | expressible | engine checker | barrel checker | slots | words (checker est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|---|
| dsl-v4 (raw NRZ characters with software parity on idle-low lines; slot by `hold (cycles_of (mux k ...))` after the end byte) | with workarounds | pass (std) | pass | 1 | 375 / 231 | 100% (100 kbaud; slot start +0.8 us late) |
| lang-ext (`line ~inverted:true ~de:sb_oe`, `chars ~parity:\`Even ~stop:2`, `receive ~mark:fs` + `send ~from:fs ~at:(exactly t)`) | yes | pass (program_words 92 vs 132) | refused (no barrel lowering); jsc crashes (compile/target.ml:50) | - | - | interp only; slot start +4 cycles (pin latency), also under JS_ASIC_JITTER=5:20 |

Bench (interpreter, both 0 failures): end 04 -> slot 3 answers `C3 12 34`, parity good, back to back (3 x 120 us), first start bit 3980.8 us after the frame's end (dsl-v4: +48 cycles, the run before the hold; ext: +4); end 14 -> slot 13 (`B3 BE EF`) at 5300 us; end 24 and a plain S.BUS end 00: silence; a new value from the host FIFO is used in the next slot; events Frame/Answered/Bad_end as expected.

e2e (barrel RTL, E2E_MAX_CYCLES=600000): FAIL fault #0 (cycle 120916): port 15 (ui0) overrun, 0 pin changes: the RTL's rx port overruns on the frame's first character (the raw receive started by `wait (rises sb_rx)`), so the sensor never syncs. The barrel checker passed it: a checker/RTL mismatch for an edge-started raw receive at 600 cycles a bit (not chased).

Gaps:
- **G-INV** (language/port): no inverted line: S.BUS idles low with a high start bit, so `chars` (start = fall) cannot be used. Workaround: raw NRZ frames on an idle-low line, `wait (rises rx)` before each receive, data/parity inverted in expressions, parity in software (a reduce per byte). Smallest fix: `line ~inverted` (a per-port tx/rx XOR, 2 flops a port, or a compiler mapping). lang-ext closes it (`line ~inverted:true`; hardware ask 9 or the compiler fallback).
- **G-ANCHOR** (language): the slot start is a hold counted from the end byte's receive, so the run between (and its per-target cost) shifts the slot (+0.8 us here; the barrel's run costs differ). Smallest fix: anchors. lang-ext closes it (`receive ~mark` on the frame's first start bit, `send ~from ~at:(exactly ..)`), with two residuals: `~at` needs a constant, so the 8 slot offsets are an if-else chain of 8 sends (separate branches are paths with two sends: refused), and the send needs a timed step (`hold (cycles 1)`) to start a fresh grid after a receive on the same line.
- Half duplex on one wire: tx + oe + rx (a buffer) in both variants; the oe drives go away with lang-ext `~de`.
- The receiver side (sending frames, collecting slots) is not written; it is the same constructs (a send of 25 characters, then 8 anchored `receive ~at:(window ..)` with `~else_` for empty slots: lang-ext F1).
