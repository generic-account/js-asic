# IrDA SIR 115.2 kbit/s transceiver (IrPHY 1.4 section 5.1 / Table 1, from memory: spec caveat in irda.ml)

Base: r4-heldout4 0f6ae74 (origin/dsl-v4 d640727).

Files: irda.ml (irda_tx: TXD uo 0, the LED drive; irda_rx: RXD ui 0, the receiver module output, active low; variants irda_tx_loop and the `~inverted` line), irda_test.ml.
Feature probed: 3/16-bit RZI pulses (a 0 bit is a 1.63 us light pulse, a 1 bit is no pulse), the sense inverted from a UART, the 1.41-2.23 us pulse width a reader must accept, and +-0.87 % rate tolerance.

Bit 521 cycles (115 163 baud, -0.03 %), pulse 98 cycles (1.633 us).

| variant | expressible | checker engine / barrel | slots | words (checker est / compiled) | speed vs standard |
|---|---|---|---|---|---|
| TX direct: `Timing.pulses ~zero:[(low,98);(high,423)] ~one:[(high,521)]` (an alphabet) on `line ~inverted:true ~idle:high`, `chars ~stop:1` | as-is (interpreter) | pass / **refused**: "line ~inverted with this timing: the port has no invert bit ...; lowered on NRZ period lines only" | - | - | standard |
| TX at wire levels: `~zero:[(high,98);(low,423)] ~one:[(low,521)] ~idle:low`, a character per frame (`pop; send`) | as-is | pass / **refused**: "its compiled code needs more than 8 slots" (the next frame's first item 3 cycles late at any slot count) | >8 | - / 21 | - |
| TX at wire levels, n characters in one frame (`chars [ stream tx_bytes ~words:n ]`, the host gives n) | workaround | pass / pass | 1 | 31 / 24 | standard: back-to-back characters, pulses on the 521-cycle grid |
| RX: `chars ~ok` on `Timing.period ~sample:(cycles 40) (cycles 521)` (an early-sampled UART: the receiver output is low for each pulse) | as-is | pass / pass | 1 | 34 / 14 | standard; accepts 85-134-cycle pulses at bit 516..525 |

Package-C image: `image irda_board: fits (words 50, data words 80, slots used 2)` (the n-character TX and the RX).

Bench (interpreter on all three boards, barrel checker on the chip board; 0 failures):
- (1) Loopback through a behavioural transceiver: RXD is low while the LED was on 12 cycles (0.2 us) earlier. The 8 bytes C0 FF 00 55 AA 01 80 C1 are received. Every TXD pulse is 98 cycles. The TXD trace decodes (pulse = 0, LSB first) to the same bytes. Every gap between pulse starts is a multiple of 521 cycles (characters back to back). TXD idles low.
- (2) A far-end sender drives RXD with pulses of 85 cycles (1.41 us, the spec minimum), 134 (2.23 us, the maximum) and 98, at bit times 516, 521 and 525 (+-0.87 %), with idle gaps of 0-1000 cycles. All 6 bytes are read with no framing error.

e2e (RTL, CHIP_PKG=C, E2E_MAX_CYCLES=120000): not finished at hand-back (the run was stopped; the orchestrator reruns the RTL column).

## Gaps

1. **`line ~inverted` has no barrel lowering on a `pulses` line** (hardware feature). The port has no invert bit, so the direct RZI form (a UART's symbols, inverted) is refused. Workaround: write each symbol at its wire level; no cost. Smallest fix: an output/input invert bit in the timed port (tport), or invert the symbol table at compile time (enough for a `pulses` line, whose levels are constants). Classification: hardware feature (compiler-only fix possible for `pulses`).
2. **A character per frame needs > 8 slots** (compiler). With `pop; send [ chars [ field b ] ]` in a loop, the compiler finds the next frame's first item 3 cycles late at any slot count. A chars start bit is never due for its sender (proto.mli Lines: due), and the line has 521 cycles a bit, so this is the "next transfer's first item is not queued across a run" gap (set 3 gap 1), here refusing a 115 kbit/s TX. Workaround: n characters in one frame from a counted stream; the host must give the count. Smallest fix: let a chars frame's start bit wait for its item, as the language says. Classification: compiler.
3. **RZI receive is a UART read early** (none). The receiver module's active-low output makes an RZI pulse a UART 0, so `~sample:(cycles 40)` is the whole decoder. A reader that must accept the 1.6 us option at lower rates (a pulse much shorter than 3/16 bit) needs the same early sample: a constant, fine.

Classification: RX **as-is**; TX **as-is** in the language, a **workaround** on the barrel (wire-level symbols, one frame per message).
