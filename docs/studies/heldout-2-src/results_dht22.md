# DHT22 / AM2302 single-bus sensor: host + sensor model

Files: dht22.ml (host `read`: start pulse 1 ms, wait for the response, 40 bits, checksum, 2 s minimum interval; a sensor model `sense`), dht22_test.ml.

| variant | expressible | engine checker | barrel checker | slots | words (checker est / barrel-a compiled) | speed vs standard |
|---|---|---|---|---|---|---|
| host (open drain; pulses line read from the rise) | with workaround (bits framed from the rise, rx-only line; no width checks) | pass (std) | pass, 7059 cycles to spare | 1 | 94 / 71 | standard (fixed timing; 1 slot) |
| sensor model (pulses send, start-pulse length via `~elapsed`) | yes | pass (std) | pass, 1556 to spare | 1 | 96 / 72 | standard |

Bench (interpreter): host ↔ sensor model on one open-drain net: too soon after reset → Too_soon; read → RH 652, T 0x8065 (-10.1 °C); read again at once → Too_soon; s_bad → Checksum. Outside waveform model at the data sheet's typical, all-minimum (T_go 20, 75/75, low 48, 0-high 22, 1-high 68) and all-maximum (T_go 200, 85/85, low 55, 30, 75) timings: all read 0x0292 / 0x0065.

## Gaps

- **G1 symbols that differ only in the length of their last level (language).** A DHT bit is low 50 then high 26 (0) or 70 (1). Framed from the fall, the two symbols are equal until the 0 ends, so `~read` must lie after the shorter symbol: "Timing.pulses: read outside symbol". Workaround (no cost here): frame bits from the rise (`high 22/68`, then `low 48`, read at 48 us); the 80/80 response becomes a leading `expect vdd` bit after a `wait (falls dq)`. Smallest fix: let a reader's read lie past the shorter symbol (a later start means that symbol), or M2 symbol sets with min/max per segment. LUT: no. Covered by **M2** (symbols with tolerances, `width ~into`). Others: PT2262/EV1527 (pulse ratio, both orders), possibly RC-5 receivers that measure widths.
- **G2 no pulse-width tolerance check (language).** The reader takes any timing, so a glitch, a 0-high of 35 us or a short T_rel are not reported; only the checksum catches errors. Smallest fix: M2 segment tolerances with `~else_` (port stamps exist for the lowering). LUT: no. **M2** (same as the earlier probe's G-PULSE-WIDTH-CHECK). Others: PT2262/EV1527, RC-5 RX, SDI-12 break/marking lengths, KNX bit-cell width.
- **G3 response anchored by a wait (language, soundness).** The preamble is seen only as one bit's level at its read; its 75..85 us low and the T_go window rest on `wait (falls dq) ~timeout`. **M1** (`receive ~on_edge`, windows).
- Interp finding (not a language gap, outside scope): the reference interpreter's pulses reader takes a symbol whose first level is `released` as low-first (`is_first` compares with `High` only, dsl/interp/interp.ml:872), so a reader line on an open-drain `tx` with `released`-first symbols waits for falls instead of rises. The workaround uses an rx-only line with `high`. The checker accepted both forms.
