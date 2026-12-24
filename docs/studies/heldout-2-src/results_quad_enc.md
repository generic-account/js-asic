# Quadrature encoder with index (A/B x4 decoding, Z latch; MCU-QEI-style), target 1 MHz edges (60 cycles between edges)

Files: quad_enc.ml (4 variants), quad_enc_test.ml (bench). Run: `bash .hub/tmp/run.sh quad_enc both`, `bash .hub/tmp/btest_pq.sh quad_enc engine` (bench), `bash .hub/tmp/list_pq.sh quad_enc` (barrel-a listings, used for the op counts).

The decoders compare levels against the last state taken, never edges. An edge that comes during an update is therefore seen at the next wait. Two edges in one pass show up as a double change: v1 and v2 count it as an error, and lean counts it wrong.
- The count is 16 bits; the host extends it.
- Reports (errors, count) go out after `report_cycles` with no edge. v1 and v2 also send one every 256 steps.
- On Z's rise the count is latched to the host, and zeroed if `zero_at_index` is set.

| variant | expressible | engine checker | barrel checker | slots | words (checker est / barrel-a) | speed vs standard (barrel, hand count from the listing) |
|---|---|---|---|---|---|---|
| v1: one loop, wait `(a^pa)\|(b^pb)`, checks + index + motion reports | yes | pass | pass (no edge-rate model, G1) | checker 1; needs 2 (the interlock caps any thread at 4 cycles/op) | 120 / 53 | 33 ops an edge → ~140 cycles → **~0.43 MHz edges** (1 slot: ~0.22) |
| v2 fast: (A,B) as machine state, wait on pins vs constants + Z vs a var (exactly 4 inputs) | yes | pass | pass (G1) | 1 / really 2 | 321 / 166 | 22 ops (4 are outlined CALL/RET, G3) → ~96 → **~0.62 MHz** |
| v2 quiet: v2 without the every-256 report | yes | pass | pass (G1) | 1 / really 2 | 513 / 138 | 18 ops → ~80 → **~0.75 MHz** |
| lean: no double-change check, no index | yes | pass | pass (G1) | 1 / really 2 | 39 / 19 | 15 ops → ~68 → **~0.88 MHz** |

Standard: 1 MHz edges, 60 cycles each. No variant reaches it on barrel. At the best issue rate (one op per 4 cycles) plus ~8 cycles of wake-up, a full decoder needs ≤ 13 ops an edge.

Bench (interpreter, engine step costs). The encoder model moves +1000, -437, +250, -1200 (net -387), with a gated Z every 400 counts, at 100 kHz and at 1 MHz edges. All 4 variants report the right final count (65149 = -387). All 3 indexed variants latch exactly [397; 797; 797; 797; 797; 397; 65533]. The interpreter uses the engine's costs, so its 1 MHz pass says nothing about barrel speed; the barrel numbers come from the listings.

## Gaps

- **G1 No edge-rate contract, so wait loops aren't checked (language/checker).** No pin can carry the other side's fastest edge rate, so the barrel checker gives every wait-driven loop "slots 1, pass". 1 slot reaches only about 0.22-0.47 MHz.
  - **Fix:** M1 rule 3 as designed (`input ~min_gap:(ns 1000)`): a loop that waits on that pin must be back at its wait within min_gap, minus the wake-up. Use it to pick slots or reject.
  - **Layer:** language/checker.
  - **LUT:** no.
  - **M1-M10:** **M1** (rule 3).
  - **Also in:** IEC (9), DHT22 (14), PT2262 (16), the RC-5 RX (6), KNX bit-level (3), SDI-12 break detection (4): every protocol with an edge-driven wait loop.
- **G2 No counting in hardware: per-edge software tops out at ~0.9 MHz edges (port hardware).** The interlock caps a thread at one op per 4 cycles. Even the lean loop takes 15 ops, and an edge is 60 cycles.
  - **Smallest fixes:**
    - (a) A port **count mode**: on each selected edge of net[csel] or the pin, cnt += f(pin, net, prev), from a 4-bit LUT, with a 16-bit counter readable by PSTAT/IN. About 400 µm² on one or two ui ports.
    - (b) No new counter: M7 net = A xor B (it toggles on every quadrature edge), plus M5 both-edge `clocked_by` on that net reading A. Each 16-bit word then holds 16 edges, and the direction bits are A ^ (A<<1) ^ 0x5555, so count += 2·popcount − 16 (~15 ops per 16 edges, far beyond 1 MHz). But a partial word sits in the port at standstill, so the position is up to 15 edges stale. That needs a new port op that reads a partial RX word (bits + count) without stopping it.
  - **Layer:** port (frozen).
  - **LUT:** the line-coding LUT is an output coder (data bit, previous level, phase, state → level, oe). It doesn't see a second pin and doesn't count, so it does **not** cover this. An RX LUT that sees (prev A, prev B, A, B) and outputs ±1 to a counter would.
  - **M1-M10:** **new** (M7 + M5 cover part of (b); the partial-word peek is new).
  - **Also in:** among the 16, only this one needs a 1 MHz edge rate. A partial-word peek would also help PDM's latency and PT2262 (16).
- **G3 The compiler outlines CALL/RET into a wait loop's per-edge path (compiler).** It outlines code off "timed paths", and a wait loop with no transfer doesn't count as timed. In v2 that adds 4 of 22 ops an edge (-20% top speed).
  - **Fix:** with G1's min_gap, treat an edge-driven loop as timed and don't outline in it. Also test a pin with RDP + BEQI/BNEI (2 ops) instead of RDP + XOR + CMP + Bcc (4).
  - **Layer:** compiler.
  - **LUT:** no.
  - **M1-M10:** follows from M1.
  - **Also in:** IEC (9), DHT22 (14), PT2262 (16).
- **G4 (minor) The 4-input watch limit (condition unit, frozen).** A, B, Z and Z's last level fill the 4 inputs. A host "report now" FIFO (`has_data`) can't be added to the same wait, so reports are periodic (timeout, or every 256 steps) instead of on request.
  - **Workaround:** periodic reports, which are free.
  - **Layer:** hardware/ISA watch inputs (Chip.inputs).
  - **LUT:** no.
  - **M1-M10:** M6 (a shared var polled by a second thread) would allow request-driven reads instead.
  - **Also in:** IEC (9: ATN, CLK, DATA, and a host request).
