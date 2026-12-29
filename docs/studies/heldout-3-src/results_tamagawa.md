# Tamagawa T-format (Smartabs) encoder master, 2.5 Mbit/s RS-485

Files: tamagawa.ml (master: one `transfer` per request, data IDs 0, 1, 2, 3, 7, 8, C, EEPROM write ID6 and read IDD), tamagawa_test.ml (bench against an encoder model written from the spec: UART-style receiver of the request with parity/delimiter/CRC checks setting CA0/CA1, response t_R = 1 us after the delimiter; the bus is the master's TX while DE is high, else the encoder's driver, else idle high), tamagawa_ext.ml + tamagawa_ext_test.ml (lang-ext: `line ~de`, `receive ~from ~at:(window ..)`).

2.5 Mbit/s = 24 cycles a bit, exact. A field (start 0, 8 bits LSB first, delimiter 1) is `chars ~stop:1`; the CRC (x^8 + 1 = XOR of the bytes) is `crc ~width:8 ~poly:0x01` inside the `chars`, so its 8 bits are framed as a field.

| variant | expressible | engine checker | barrel checker | slots | words (checker est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|---|
| master, dsl-v4 | workaround (DE driven by steps; CF echo compared after the frame) | pass (std, 64 words est) | pass | 1 | 373 / 214 | 2.5 Mbit/s (100%). Engine passes down to 12 cycles/bit; barrel checker and compiler down to 6 cycles/bit (10 Mbit/s, 2 slots; 1 slot to 8) |
| master, lang-ext | yes (DE workaround gone; t_R window checked); CF echo still after the frame | pass (std, 63 words est) | refused: "not on the barrel target yet (no barrel lowering): line ~de, ~at, ~from, ~mark" | - | - | 2.5 Mbit/s in the interpreter |

Bench (interpreter, dsl-v4): 29/29 checks pass. ID0: request CF 0x02, ABS 0x01ABCD, SF 0; TX edges on the 24-cycle grid, CF 0x02's edges at bits 0, 2, 3, 9; DE up 6 cycles before the start bit, down 14 after the delimiter's end, 46 before the encoder answers; ID1 CF 0x8A / ABM; ID2 CF 0x92 / ENID; ID3 CF 0x1A / ABS ENID ABM ALMC SF(EA1); ID7/8/C CFs 0xBA 0xC2 0x62; ID6 request CF ADF EDF CRC = 32 21 C3 D0, EEPROM written; IDD request EA 21 CB, read back C3; bad response CRC -> Crc_error; CA0 in SF -> Request_error; no encoder -> No_response after 3875 cycles; no bus conflict. The same bench passes with the barrel checker (JS_ASIC_TARGET=barrel) at 24, 10, 8 and 6 cycles a bit.

lang-ext bench (interpreter, lang-ext worktree): 30/30 pass. DE rises exactly with the start bit and falls exactly at the delimiter's end (0 / 0, vs 6 / 14 in dsl-v4); an answer 4 us after the delimiter -> Late (t_R window); no encoder -> Late after 451 cycles (the window ends before the frame timeout); the rest as dsl-v4.

e2e (RTL, dsl-v4): **FAIL** `fault #0 (cycle 5062): port 15 (ui0) overrun`. First divergence before that: the 2nd transaction (ID1) reads ABM = 0 (interp 0x2A), the 3rd (ID2) ENID = 0 and then the RX port overruns, ID3 reads SF 0x3E. ID0 (the frame's last `~else_` path) is right. So the compiled frame seems to take the ID0 layout whatever the `branch` on the param `id` inside `chars` + `crc` says (compiler; not chased).

## Gaps

- **G-DE (language).** RS-485 DE is a separate pin driven by steps: `drive de high` lands with the send's start (a `hold (cycles 2)` puts it ahead), and the steps after a send start at the delimiter's read (mid bit), so a `hold` of half a bit comes before `drive de low`; DE timing depends on run costs (up 6 before, down 14 after). Smallest fix: `line ~de:pin`. **lang-ext closes it** (`line ~de`; bench: DE rises with the start bit and falls exactly at the delimiter's end). Same as heldout-2 gap 10 (PROFIBUS, IO-Link).
- **G-EXPECT-VALUE (language, minor).** `expect` takes only a constant, so the echoed CF (a function of the param `id`) is read into a var and compared after the frame: a wrong echo is found after the whole response, not at its first field. Smallest fix: `expect e` for a register value (one compare at the field's last bit; on the barrel a decision, so after-the-frame is what it would lower to anyway). lang-ext: no.
- **G-RESP-WINDOW (language/checker, M1).** The encoder's t_R <= 3 us is not checked: dsl-v4 only bounds the whole response with a `machine ~on (stable armed)` frame timeout (a `chars` reader takes any idle before and between fields). **lang-ext closes the t_R part** (`hold ~mark` after the request, `receive ~from ~at:(window 0 (12 + 180))`; bench: an answer 4 us late fails Late). The no-idle-between-fields rule (a field's start bit right after the delimiter) is still unchecked in both: heldout-2's `chars ~max_gap` (new).
- **G-COMPILE-FRAME-BRANCH (compiler, e2e).** See e2e above: a `branch` on a param inside `chars` + `crc` in a receive frame goes the wrong way on the RTL from the 2nd transaction on. Fix: compiler (not diagnosed further).
- Checker words estimate 1.7x the compiled count (373 vs 214), harmless here.
- No gap: the field framing (`chars ~stop:1`), the CRC (x^8 + 1 as `crc ~poly:1`, inside the `chars`), the CF parity (an XOR of 4 param bits), the request-length and response-layout choice by data ID (`branch` on the param in the frame), the EEPROM request CRC, and 2.5 Mbit/s (exact 24 cycles).

Classification: dsl-v4 **workaround** (DE by steps; CF echo after the frame); lang-ext **cleaner** (`line ~de`, `receive ~from ~at` window), the CF-echo workaround stays.
