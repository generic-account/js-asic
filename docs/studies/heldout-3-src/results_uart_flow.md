# UART with RTS/CTS hardware flow control (16550D/16750 auto-flow), 115200 8N1

Files: uart_flow.ml (uart_tx: auto-CTS, a CTS check right before each start bit; uart_rx: auto-RTS, RTS deasserted once fewer than 4 of 16 FIFO entries are free, the characters still in flight received, RTS asserted again after a character time of idle and room), uart_flow_test.ml (two chips crossed; a CTS sweep on one transmitter).

115200 baud: 521 cycles a bit (+0.03 %). `UART_FLOW_BIT` overrides it for the speed probe.

| variant | expressible | checker engine / barrel | slots | words (checker est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|
| dsl-v4 | workaround (barrel: has_room cannot be combined in a watch; no RTS hysteresis) | pass / pass | tx 1, rx 1 (rx 2 at the fastest) | tx 21 / 10, rx 73 / 44 | 100 %; barrel fits down to 217 cycles a bit (276 kbaud, 2.4x); engine down to 12 cycles |
| lang-ext | not written: no construct helps (see gaps) | | | | |

Bench (interpreter, 0 failures): 30 bytes A -> B with B's host not draining. B deasserts RTS at the 13th byte (67595), holds 13 bytes 20 characters later, never overflows. After the drain B asserts RTS again and all 30 bytes arrive in order with no framing errors; no start bit while CTS is deasserted. CTS sweep: CTS deasserted at -2000..+2000 cycles around the 3rd start bit. The latest start bit after the deassert reaches the pin is 3 cycles (2 synchroniser + 1). Deasserted mid character, that character still goes out whole, stop bit included, and no further one starts. Spec: at most the current character.

e2e (RTL): **FAIL**. First divergence: B's rts_n (uo1) never rises on the RTL. The interpreter has it at 67595, after the 13th byte. So the RTL's `has_room ~words:4` did not go false at 13 of 16 entries. Then A's 14th character goes out at 83253, where the interpreter has it after the drain at 93659. Not chased: probably the RTL channel's depth or its threshold compare.

Gaps:
- **G-ROOM-WATCH** (barrel condition unit; layer: cond unit). `has_room ~words:4 rx_bytes &: stable (is rxd high)` in one `~on` is refused on barrel ("the condition unit has no channel sources" combined by & or ^). Workaround: an `~on` on the idle line, then a `wait` on has_room alone. This is sound here because the partner has stopped once it has been idle a character time. Smallest fix: channel threshold flags as condition-unit inputs (an AND term), or a compiler split into nested waits. lang-ext: no.
- **G-HYST** (language, 1 threshold per FIFO). The 16750 deasserts RTS at the trigger level and asserts it again only when the FIFO is emptied (or below a lower level). `Chip.thresholds = 1` allows one `~words` besides 1 per FIFO, so this uses a single level (4 free) for both. Smallest fix: 2 thresholds per channel (THR0/THR1). lang-ext: no.
- Character time from CTS: the bound is 3 cycles from the pin, as checked. The barrel's own check-to-start latency (an op every 4–8 cycles) is not modelled by the bench, which runs engine costs. The e2e would show it, but it fails earlier, on RTS.

Classification: dsl-v4 **workaround** (barrel watch split; single threshold). lang-ext: same (no construct for either gap).
