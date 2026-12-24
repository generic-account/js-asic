# S.BUS (Futaba), 100 kbaud 8E2 inverted, 25-byte frames

Files: sbus.ml (TX, RX after an inverter, RX on the raw inverted line; board), sbus_test.ml (bench).

| variant | expressible | engine checker | barrel checker | slots | words (est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|---|
| TX (chars 8E2 around [0x0F; stream of 16 x 11-bit words; flags; 0x00]; 7/14 ms period by a stable timer) | with workaround (inversion by `copy ~inverted` onto a 2nd uo pin) | pass | pass, 7197 cycles spare | 1 | 79 / 52 | 100% (600 cyc/bit) |
| RX, line already inverted externally (chars + stream of 11-bit words; ~on gap guard) | yes, given an external inverter | pass | pass | 1 | 158 / 106 | 100% |
| RX on the inverted line (NRZ period line per character: start read as 1, odd 1-bit crc over inverted data = even parity, stops read as 0; host unpacks channels) | with workaround (host unpacks the 11-bit channels; no `chars`) | pass | pass, 588 spare | 1 | 96 / 45 | 100% |

Engine target needs 3 engines for the 3-process board (`chip ~engines:[times 3 std]`); each process alone fits std.

Bench (interpreter): 2 frames (7 ms mode), TX -> inverted copy -> raw RX and TX level -> RX: all 16 channels, flags, header/footer and per-frame first-byte marks exact on both receivers.

Notable: the 11-bit channel packing needed no code at all: `chars` cuts the item bit string (any widths) into characters, so `stream ~words:16` of 11-bit words inside `chars` is exactly S.BUS's packing, both ways.

Gaps:
- G-INVERT (port hardware for RX; language for both): no line polarity. TX worked around with `copy ~inverted` (costs a second output pin, uo/uio only). RX: a copy cannot invert an input, so either an external inverter or giving up `chars` (per-character NRZ receive, host unpacking: a 12-item frame per byte, 3.7 ops/bit on the barrel vs 1.2). Smallest fix: `line ~inverted:true` (language) mapped to an invert bit in the port's pin path (tport has `idle_lvl` but no read/drive inversion; one XOR on pin_s and pin_o, ~10 um2). The line-coding LUT (data, prev level, phase, state -> level, oe) covers TX inversion (level = ~data) but not RX; an RX-side inversion still needs the input XOR. Also used by: ARINC 429 receivers with inverted comparators, DCC decoders with optocouplers of either polarity, UPDI no, inverted UART GPS/SmartPort (FrSky S.Port is inverted half-duplex too).
- G-CHARS-POLARITY (language): `chars` fixes start = 0 / stop = 1 at a high idle; with G-INVERT fixed it follows.
