# PlayStation controller: console (host) poll

Files: psx.ml (psx_host: /SEL uo 0, CLK uo 1, CMD uo 2, DAT ui 0, /ACK ui 1), psx_test.ml (bench: a behavioural pad).
Base: r4-heldout4 0f6ae74 (dsl-v4 d640727).
Feature probed: SPI mode 3, LSB first, 250 kHz; the pad's /ACK pulse after each byte but the last (100 us timeout); a reply whose length the ID byte's low nibble gives (digital 2 bytes, analog 6, DualShock2 18; 0 = 32).

| variant | expressible | checker engine / barrel | slots | words (checker est / compiled) | speed vs standard |
|---|---|---|---|---|---|
| host: `clocked ~sample:Rise ~idle:high` full-duplex send (`field tx ~into:b`), `wait ~timeout (falls ack)` per byte, a `machine` loop over 2 x nibble bytes; /SEL as the tx of an idle-high line (workaround) | workaround (/SEL rest level) | pass / pass | 1 | 155 / 69 (image 81) | standard (CLK 2 us low / 2 us high, 240-cycle period in every byte) |

Package C image: `image psx_board: fits (words 81, data words 48, slots used 1)`.

Bench (interpreter and barrel checker builds): digital pad 5A41h (2 data bytes), analog 5A73h (6), DualShock2 5A79h (18), and no pad. Per poll: FIFO = ID then the data bytes; CMD bytes seen by the pad 01 42 00 01 C0 00..; 8 CLK falls a byte; first fall 1200 cycles (20 us) after /SEL falls; CLK low 120 every bit, period 240 inside a byte; each next byte's first fall 5-6 cycles after the /ACK fall; /ACK pulses = bytes - 1; /SEL high after the poll. No pad: No_controller exactly 6000 cycles (100 us) after the last CLK rise, /SEL high again. PASS (0 failures, both builds).

e2e (RTL, CHIP_PKG=C, E2E_MAX_CYCLES=200000; on the RTL the bench runs the digital and no-pad polls): FAIL. First failure, no-pad poll: `uo0 #2 (cycle 9562): want 1, got no more changes` - /SEL (uo 0) never returns high when the transaction fails (No_controller, after the RTL's first byte, which is right: 22 pin changes). The digital poll fails the same way at /SEL's rise (cycle 10033), with 62 pin changes and no ID pushed (`host pop psx_host.pad #0: want 41, got nothing`): the RTL stops after the third byte, most likely the 5Ah check failing on the open-loop DAT replay (not diagnosed further). Diagnosis of the first: the rest level of an output that is the tx of a line with `~idle:high` and is otherwise driven by `drive` (proto.mli Pins: a line's tx rests idle) is not restored by the RTL at a `fail` (nor after the 1-bit deselect send); the interpreter does. A compiler/RTL bug the checker does not model.

## Gaps

1. **An output pin's rest level** (language). An output rests low when a transaction ends, however it ends (proto.mli Pins); /SEL must rest high (deselected), also after a `fail`. Workaround: make /SEL the tx of a line that idles high (`line ~tx:att ~idle:high (Timing.period (us 2))`), drive it low at the start, and end with a 1-bit send of a 1 (2 us). Smallest fix: `let%pin att = output ~rest:high` (or `~idle` on any output pin). Classification: language, minor.
2. **Rest level not applied on the RTL** (compiler, bug). See e2e: /SEL stays low after `fail` on the chip; the interpreter rests it high. Smallest fix: the transaction-end path (fail and done) drives each line tx pin to its line's `~idle` (as the interpreter's rest), or the port's idle level for a pin used by a line only through a 1-bit send. Classification: compiler/RTL bug, e2e only.
3. **Spec caveats.** psx-spx gives no /SEL-to-first-clock delay (20 us used) and the motor bytes' meaning was not read on the page (from memory). Not a gap.

Classification: dsl-v4 workaround (rest level only); the probed features (mode 3 LSB first, /ACK with timeout, variable length) are as-is.
