# AVR UPDI programmer (tinyAVR 0/1, AVR-Dx data sheets), 8E2 half duplex

Files: updi_prog.ml (programmer: enable with optional double BREAK, LDCS, STCS, LDS, STS with ACKs, ST ptr + REPEAT + LD *ptr++ burst, KEY SIB read, KEY 64-bit), updi_tgt.ml (a model target, bench partner only), updi.ml (board), updi_test.ml (bench).

| variant | expressible | engine checker | barrel checker | slots | words (est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|---|
| programmer | with workaround (8-transaction limit: double BREAK folded into `enable` by a param; answer timeout by a `stable` on a var under a `machine ~on`) | pass (std) | pass, 381 cycles spare at the min divisor | 1 | 856 / 623 (engine estimate 104) | 32 cycles/bit = 1.875 Mbaud >= UPDI's max (~0.9 Mbaud); default 115.2k |
| model target (test only; fixed baud) | with workaround (no autobaud) | pass with divisor >= 128 cycles (run between dispatch and the next receive on the grid is 16 cycles) | pass | 1 | 728 / 543 | 468 kbaud min period |
| board (both) | - | pass (2 std) | FAIL: 1584 words > 1024 SRAM (856 + 728) | - | - | - |

Bench (interpreter, 115.2 kbaud, guard 2 bits on the model): enable (double BREAK 2 x 24.6 ms, handshake, STCS CTRLB/CTRLA, LDCS STATUSA = 0x30), LDCS, STS (both ACKs; target saw 0x1234 <- 0x5A), LDS, ST ptr + REPEAT 5 + LD *ptr++ (5 bytes), SIB read (16-byte string), KEY; silent target -> No_response. All pass.

Notes: BREAK, the enable pulse and the handshake are plain drives/holds/waits; the guard time costs nothing on the programmer side (a receive waits for the start fall); `stream` inside `chars` gives REPEAT bursts and the SIB for free. Half duplex on one open-drain pin needs nothing special.

Gaps:
- G-CODESIZE (compiler/ISA): barrel program words are 6-8x the engine estimate (856 est / 623 compiled vs 104) for a protocol that is mostly one-character sends and receives; one UPDI programmer takes 61-84% of the 1024-word SRAM and a programmer + target pair does not fit. Language-side fix after tape-out: share the per-transfer code (a called "send chars"/"receive chars with timeout" routine; prior-art.md's fused port ops/DBNZ); ISA fix: none needed if the compiler calls. Not a port issue; LUT irrelevant. Also hits: SMBus (many transactions), any multi-command programmer/debugger.
- G-TRANSACTIONS (language/engine class): at most 8 transactions per process on every engine class; UPDI's natural host API (break, enable, LDCS, STCS, LDS, STS, burst, SIB, KEY, ...) has 9+. Workaround: fold by params. Fix: raise the class limit or a generic "instruction" transaction driven by host FIFOs. Barrel: no such limit reported.
- G-AUTOBAUD (language): target-side SYNC autobaud is possible only as 8 edge waits with ~elapsed, then a `cycles_of` var; a `chars` receive cannot time itself from its own first character. Smallest fix: a period line option "measure from the first n edges" (port: tport's stamp mode already timestamps edges; software can set PCFG a/b). Only needed for a UPDI/LIN target (LIN slaves too).
- No port-coding gap; the LUT is not needed.
