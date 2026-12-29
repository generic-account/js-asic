# Intel PECI originator (Microchip DS00002372A Table 3-1, Intel US 6 532 506, Linux drivers/peci; the framing from memory: spec caveat in peci.ml)

Base: r4-heldout4 0f6ae74 (origin/dsl-v4 d640727).

Files: peci.ml (peci_originator: the PECI wire through an inverting open-drain shifter on uio 0; params addr, wl, rl, q (quarter tBIT), aw; FIFOs wr, rd; results tbit_m, fcs_w), peci_test.ml (bench with a behavioural client CPU).
Feature probed: a self-clocked variable bit rate. Every bit starts with a rising edge, and a 1 is high 3/4 tBIT, a 0 high 1/4. The rate is set by timing negotiation from the first bits: ATN (two 0s, tBIT-A), then MTN (a quarter we drive, which a slower client stretches; tBIT-M = 4 x the high time). tBIT runs 0.495-500 us. The client returns the write and read FCS (CRC-8 x^8+x^2+x+1), and an Assured Write FCS (crc ^ 0x80) closes a write.

| variant | expressible | checker engine / barrel | slots | words (checker est / compiled) | speed vs standard |
|---|---|---|---|---|---|
| each PECI bit as 4 NRZ quarter bits on `Timing.period (cycles_of q)` (a run-time period), bytes expanded by a 16-entry table; client bits: our first quarter, `skip`, `by_receiver [ field f ]`, `skip`; MTN by `wait (is peci high) ~elapsed:th`, `qm := max(q, th - 1)`, the message continues on a second line timed by `qm`; FCS and AW FCS by a bit-serial CRC in `loop`s before and after the message; write bytes popped and expanded into an `array` first | workaround (wire through an inverting shifter; PECI bits as quarter cells; run-time rate by a run-time period line; MTN padding bench-calibrated) | pass / **refused** at every bit time tried (quarter 52 to 1000 cycles): "the first item after the transfer before on its port is 54 / 615 / 820 / 844 cycles late" | >8 (jsc: "slots > 8 (between transfers)") | - / 540 | interpreter: fastest tBIT 208 cycles (3.47 us, 288 kHz; 14 % of the 2 MHz the spec allows); slower rates and the negotiated rate exact |

Package-C image: `image peci_board: fits (words 547, data words 145, slots used 1)`. The image builder does not refuse it, but jsc puts the thread at > 8 slots.

Bench (interpreter, 0 failures, quarter q = 52):
- (1) Ping (wl 0, rl 0): done, and the write FCS returned = crc8(30 00 00). GetTemp (0x01, wl 1, rl 2): 34 12 read, tBIT-M = 4q. On the wire: every originator bit is high 0.2-0.4 or 0.6-0.8 of its tBIT; the ATN is two 0s of q; tBIT-A = 4q; every message bit starts tBIT-M after the last.
- (2) The client stretches the MTN to a 100-cycle quarter. The originator's negotiated tBIT-M (result) is 400, the client measures 400 rise to rise, and GetTemp reads 80 FF at that rate.
- (3) WrPkgConfig (0xA5, wl 10 with the AW FCS made on the chip, rl 1): completion 40. The client checks the AW FCS = crc8(30 0A 01 A5 ..) ^ 0x80 and finds it good.
- (4) The same write with a wrong last byte (aw 0): the client aborts its FCS, and the transaction fails Bad_write_fcs.

e2e (RTL, CHIP_PKG=C, E2E_MAX_CYCLES=200000): not finished at hand-back (the run was stopped; the orchestrator reruns the RTL column). Expected SKIP or FAIL: jsc puts the thread at > 8 slots.

## Gaps

1. **No run-time symbol lengths** (language). `Timing.pulses` symbols are constant segments, so a bit time that the host sets, or that the negotiation sets mid-message, cannot be a pulse alphabet. Workaround: 4 NRZ quarter bits per PECI bit on a `period` line with a run-time period. This costs a byte expansion table, a 4x item count, bit-wise read slots (32 items a client byte) and a software CRC, since the line's `crc`/`crc_acc` would see the expanded bits. Smallest fix: `Timing.pulses` with run-time segment lengths (`cycles_of` per segment, or a symbol scaled by a run-time unit, "1/4 and 3/4 of tBIT"). Classification: language.
2. **No wired-OR (high-wins) pin** (language). PECI is active high and every driver pulls high; the chip's shared pins are wired-AND. Workaround: an inverting open-drain shifter outside (PECI's Vtt level needs a translator anyway), so chip low = PECI high. Smallest fix: an `open_source` pin kind (drives high or releases, low pull). Classification: language.
3. **The negotiation's time must be padded by hand** (language). The MTN bit must last 4 x the measured high from its rise. `send ~from:mtn ~at:` takes constants only, so it is `hold (cycles_of (3 qm - 27))`, a run cost calibrated on the interpreter. Smallest fix: `~at` / `hold ~from` with a run-time offset (`cycles_of` from an anchor). Classification: language.
4. **Grid-continuing sends are refused on the barrel at any bit time** (checker / compiler). The lateness ("54 / 615 / 820 / 844 cycles late") does not change from a 52- to a 1000-cycle quarter. So the barrel model does not credit the bit time to the run between two frames that continue a grid on a run-time `period` line (set 3 gap 1, and PSI5 gap 3, where it fitted at a slower line: here no rate fits). jsc agrees: "slots > 8 (between transfers)", with 5-31 ops between transfers. Smallest fix: time the run between continuing frames against the bit's own time (it has P - sample cycles), not the port's one queued item. Classification: compiler (and the checker's model of it).
5. **Run costs cap the interpreter's speed at 14 % of the spec** (language / workaround cost). A table lookup is a 255-case mux (~255 cycles a byte: the 256-entry CRC table had to become a bit loop). A 16-entry array read is 15 ops. Between two bytes there are ~40 cycles of run against a quarter bit's time. Smallest fix: gap 1 (the expansion and per-bit items go away); a table read as a memory access, not a mux. Classification: language (cost model).
6. **`peek` has no barrel lowering** (hardware feature). Precomputing the write FCS would leave the bytes in the FIFO for a retry; it pops them instead ("peek (hardware: a channel read at head + i without removing it ...)"). Classification: hardware feature.
7. **A `loop` with an 8-bit count before a transfer is not compiled** ("loop: up to 255 passes between transfers that may follow on, too long to time"). Counts are clamped into 5-bit vars (the arrays hold 16). Classification: compiler, minor.

Classification: dsl-v4 **workaround** (interpreter); barrel: **no** at any rate (gap 4).
