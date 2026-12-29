# HART FSK modem (Bell 202 tones) on digital pins (HCF_SPEC-54, HCF_SPEC-81)

Base: origin/r4-heldout4 0f6ae74 (dsl-v4 d640727).

Files: hart.ml (hart_tx: FSK square wave on uo 0; hart_demod: comparator input ui 0, decided level out on uio 0; hart_rx: 8O1 UART reading uio 0, the same pin), hart_test.ml.
Feature probed: phase-continuous 1200/2200 Hz square-wave FSK generation; period-based demodulation; 1200 baud 8O1 framing. Spec caveat: from memory (see the source header).

| variant | expressible | checker engine / barrel | slots | words (checker est / compiled) | speed vs standard |
|---|---|---|---|---|---|
| board (chip form): NRZ period line of 757-cycle cells, each HART bit a 66-bit field chosen by a 16-way mux from (bit, phase state), the state (phase third, level) in a var; start/parity/stop by hand; demodulator: `machine` with `wait crossing ~timeout:(19 318 cycles)` (space if a crossing comes first, mark when it does not); receiver `chars ~parity:Odd` at 50 000 cycles a bit | workaround | pass / pass | tx 1, demod 1, rx 1 | tx 774 / 282, demod 16 / 10, rx 38 / 18 | 1200.96 baud (bit 49 962 = 66 x 757 cycles, +0.08 %); tones 1200.96 / 2201.8 Hz (+0.08 %), inside +-1 % |
| board_cells (direct form): `Coding.cells ~n:66 ~states:6` (the phase walk as the coding's table), frame items start / odd-parity `crc` / stop | as-is in the language (interpreter only); chars by hand | pass / not declared (Coding.cells refused as declared) | - | - / not compiled | same |

jsc (CHIP_PKG=C): hart_tx 282 words (P=757, 25 738/52 cycles), hart_demod 10, hart_rx 18; board 3 threads, 3 ports.
Image, package C: `image board: fits (words 321, data words 144, slots used 3)`; board_cells REFUSED (Coding.cells not lowered).

Bench (interpreter, 0 failures; barrel checker, 0 failures):
- (1) TX looped into the demodulator and receiver: preamble 5 x FF + 82 1A 00. The bench's own decode (crossings per bit window: 2 = mark, 3-4 = space): the 8 characters, parity and stop good. Every half period 13 626..24 981 cycles (18 and 33 cells): both tones within 1 %, and no shorter or longer crossing anywhere (phase continuity across every bit change). The receiver: FF x5, 82, 1A, 00, parity good. The cells form gives the same crossings at the same offsets.
- (2) the receiver from an ideal phase-continuous Bell 202 source (float phase, 1200 baud exact), x1.00, x1.01 and x0.99 (tones and baud): FF FF FF 86 26 B4, parity good, all three.
- Fixed in the probe: a demodulator deciding at the end of each half period put a mark up to one 1200 Hz half period (25 000 cycles) late; at x0.99 the UART then read bit 7 of the last byte as 0. It now decides a mark as soon as 19 318 cycles pass without a crossing.

e2e (RTL, CHIP_PKG=C): not run locally (stopped for the orchestrator's GCE sweep). Needs E2E_MAX_CYCLES=4700000 (each bench is its own chip: the loopback is ~4.64M cycles, each ideal-source run ~3.6M); board_cells will SKIP (Coding.cells).

## Gaps

1. **`chars` is not for a Coding.cells line** (language; set 4's KNX G-CHARS-CELLS): start, parity (a 1-bit `crc ~xor_out:1`) and stop are items. Smallest fix: allow `chars` over a cell coding (the start bit is a coded 0). Classification: language.
2. **Coding.cells needs whole cells a bit**: 50 000 / 66 is not whole, so the bit is 49 962 cycles (+0.08 %). Smallest fix: fractional cell lengths (a cell accumulator). Classification: language (minor).
3. **Coding.cells is not lowered** (compiler; no port cell table, asks 4/8), and the barrel checker raises on it as the process is declared (the cells board is declared on the neutral target only). The chip form spends 282 words on the 66-bit pattern mux. Classification: compiler.
4. Two engines on one uio pin (demod output read by the receiver) is accepted by the checker and the image builder; no copy path is needed. (Not a gap; noted because set 3's copies were refused.)
