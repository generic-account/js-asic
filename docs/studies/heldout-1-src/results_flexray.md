# FlexRay node (v2.1 coding + frame format), channel A, 10 Mbit/s

Files: flexray.ml (TX: chip-coded `send_frame`, host-coded `send_frame_hostcoded`; RX `receive_frames`), flexray_test.ml (each TX looped to RX; wire bits against a model coder with header CRC-11 and frame CRC-24).

| variant | expressible | engine checker | barrel checker | slots | words (est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|---|
| TX chip-coded: TSS, FSS, BSS as `chars` stop/start bits, frame CRC-24 (init FEDCBA) by `crc` around chars, header CRC from the host (the spec's own split) | with workaround; NOT compliant at the end (1,0,1 instead of FES 0,1) | pass at 6 cyc/bit | pass, 57 cycles to spare | 2 | 100 (process, both TX) / 82 | full 10 Mbit/s |
| TX host-coded: host pushes 10-bit BSS+byte symbols incl. the frame CRC; chip adds TSS, FSS, FES | with workaround (host codes bytes + CRC) | pass | pass | 1 (this transfer) | (same process) | full |
| RX: chars reader (re-aligns on every BSS fall, as FlexRay does), frame CRC-24 checked on chip, FES low read as the last stop bit (chars ~ok, no ~else_), FES high expected; header CRC pushed for the host | with workaround | pass | pass, 26 cycles to spare | 2 | 163 / 122 | full 10 Mbit/s |

Bench (interpreter): host-coded TX: wire = model FlexRay coding bit for bit; RX: crc ok, FES ok, header/length/cycle and payload DEAD BEEF. Chip-coded TX: wire identical up to the last CRC byte (so the chip's CRC-24 = the model's), then the extra stop 1; RX reports crc ok, FES missing. Both pass.

Gaps:
- G-BYTEFRAME (language; port none needed): no "fixed bits before every byte" framing. `chars` happens to equal BSS between bytes, but always ends with a stop bit, so a chip-coded frame cannot end with FES directly. Smallest language fix: chars `~last_stop:false` (or a general `framed ~before:[1;0] ~after:[] ~every:8`, excluded from crc like chars' bits, the reader resyncing on the before-pattern's edge). Port: tport's es/rsy already re-arm per character; the stop is software (chars framing is software on the barrel), so this is compiler-only. LUT: not relevant (framing, not coding). Also used by: none of the other 12 directly (UART-family protocols want the stop).
- G-NESTED-CRC (language/compiler + engine CRC unit): a crc may not be inside another non-parity crc, so RX cannot check the header CRC-11 inside the frame CRC-24; pushed to the host. Smallest fix on the barrel: allow two CRC accumulators per frame (the barrel CRC is an instruction on register pairs, so only the language rule blocks it: compiler-only). LUT: no.
- G-CRC-ON-ELSE (language semantics): with a chars `~else_` that fires on the last stop bit, the crc's ok is never stored (the transfer ends first). Worked around with chars `~ok` and no `~else_`. Doc/semantics fix: store a crc's ok when its last bit is read, before an enclosing item's handler. Compiler-only.
- G-STROBE (port): FlexRay strobes at 8 samples/bit with a 5-sample majority vote (glitch filter); at 60 MHz a bit is 6 cycles and the port reads one sample. A per-port majority/glitch filter (3-of-5 over the synchroniser) would cover it; also useful for 1553/ARINC/DCC noisy lines. LUT: no.
- G-NODE (language): no communication-cycle time base (macroticks, static slots, clock-sync correction, startup/wakeup symbols CAS/WUS); the host starts each slot's send. A free-running "at time T" step (the barrel has DRV @T / timeline T) exposed as `hold_until t` with a run-time t would cover static-slot sending.
- ~resync needs a line with tx (CAN's bit-error-aware resync); a receive-only line cannot resync per edge, only per chars start bit. Fine for FlexRay (BSS every 10 bits).
