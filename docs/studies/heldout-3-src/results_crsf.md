# TBS Crossfire (CRSF): the TX module side

Files: crsf.ml (module: waits for 50 us of idle, receives a whole frame to address EE in one `chars` receive (len, type, the payload streamed to the host, CRC byte), and after an RC_CHANNELS_PACKED (16) frame answers 20 us after its end with the host's queued frame to EA), crsf_test.ml (bench: behavioural handset at the exact 420 kbaud, edges at round(k x 142.857) cycles; CRC-8/DVB-S2 worked out here).

420 kbaud = 142.86 cycles a bit; the line runs at 143 (419.58 kbaud, -0.1 %).

| variant | expressible | engine checker | barrel checker | slots | words (checker est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|---|
| dsl-v4, one pin (inout, tx = rx) | with workaround (host CRC) | pass | REJECT: "send on crsf: the first item after the transfer before on its port is 225 cycles late; it fits at 588 cycles a bit (102.0 kbit/s)" | - | - | 24% |
| dsl-v4, two pins tied on the board (tx inout uio 0, rx input ui 0) | with workarounds (host CRC, 2 pins) | pass | pass | 1 | 137 / 83 | 99.9% (419.6 kbaud) |
| dsl-v4, CRC in software per byte (9 steps) | no at speed | REJECT: "a receive continues a bit grid ... costs 80 cycles; the bit is due in 72" | REJECT: receives 865-869 cycles late, the answer's send fits at 541 cycles a bit (110.9 kbit/s) | - | - | <100% (engine), ~26% (barrel send) |

No lang-ext variant: lang-ext's `crc_acc` is fed in wire order too (G-CRCORDER stays), and the turnaround is already one hold (anchors would only make it exact).

Bench (interpreter, two-pin variant, 0 failures): RC frame `EE 18 16 <22 bytes> <crc>` -> the 22 payload bytes and `16 @ crc` to the host, the host's CRC check passes; the answer `EA 0C 14 <10 bytes LINK_STATISTICS> <crc>` on the wire, starting 19.98 us after the RC frame's last stop bit, ending 353.6 us after it (well inside the 4 ms period); no answer queued: silence, No_reply; another type (2D) to EE: payload to the host, silence; a frame to C8: ignored; the next RC frame gets the queued answer.

e2e (barrel RTL, E2E_MAX_CYCLES=300000): FAIL host pop crsf_module.frames #1: want 16b6 (type @ CRC), got nothing [RTL: 69 pin changes, 62 host results]; the payload pops before it match, so the first divergence is the `push frames (typ @: b)` after the receive (a 16-bit concatenation of two byte vars) missing on the RTL (not chased).

Gaps:
- **G-CRCORDER** (language / CRC unit): `crc` takes a frame's bits in wire order; CRSF's CRC-8/DVB-S2 (poly D5) is MSB first over each byte's value while the UART sends LSB first, so the unit cannot compute it. In software (9 steps a byte) the per-byte receive is late at 420k on both targets. Workaround: the host checks the received CRC and supplies the answer's CRC. Smallest fix: a `crc ~order:Msb_first` (per-byte bit reflection of the CRC unit's input, i.e. a reflect-in flag: a mux on the unit's input bit by bit index; the CRC unit config gains one bit). lang-ext: no (`crc_acc` is wire order; a table + `loop` could do it only after the frame, from vars).
- **G-JUNCTION** (checker/barrel model): on one pin (half duplex, tx = rx), the answer after the receive is found 225 cycles late although a 1128-cycle hold separates them: the model adds the run's ops before the hold to the next item's time on the same port (Jhold adds to both the item time and the dead time). Workaround: rx and tx on two chip pins tied together (no same-port junction). Smallest fix: let a hold absorb the ops before it in the junction rule. lang-ext: no.
- **G-LENGUARD** (language, minor): a frame cannot leave on an out-of-range length byte except through an item's `~else_` (no `branch ... [fail]`/`goto` items); a len under 2 wraps the stream count. Smallest fix: an `abort ~else_` item or `expect_range`. lang-ext: no.
- 420 kbaud is not a whole number of cycles: 143 cycles (-0.1 %); fine for a UART receiver, but `Timing.period` cannot express a fractional bit (a fractional-N period would fix it). lang-ext: no.
