# N64 / GameCube joybus: console (host) + controller (device)

Files: joybus.ml (console `poll` transaction with run-time command/reply lengths; controller answering 0x00/0xFF info, N64 0x01 buttons, GC 0x40 03 0r poll), joybus_test.ml. Both on one shared open-drain pin (uio 0).

| variant | expressible | engine checker | barrel checker | slots | words (est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|---|
| console: send command (`field ~bits:n`) + stop bit, receive reply (`stream ~words`), no-device timeout via `machine ~on stable` | with workaround (reply stop bit not read) | pass | pass, 56 cycles to spare (pulse segment) | 1 | 90 / 75 | standard 4 us cells |
| controller: receive command, its stop, answer 4 us after the stop cell's read, own 2 us stop bit by drive/hold | with workaround (stop bit as steps; unknown commands skipped by a quiet-line wait) | pass | pass, 56 to spare | 1 | 266 / 169 | standard |

Bench (interpreter): N64 info -> 05 00 00, buttons -> 12 34 56 78; GC info -> 09 00 00, poll 0x400300 -> 8 bytes; reply starts 2 us after the console stop cell (within 2..4 us); an unanswered command fails No_device. Barrel-a: one port event per bit (8 ops/bit at 240 cycles) — fine here, the tightest of the three.

Gaps:
- G-THIRD-SYMBOL (language; port could do it): the controller stop bit (2 us low, released) and the console stop are neither the 0 nor the 1 symbol; written as drive/hold steps after the send (and not read back by the console). Fix: a `pulse` item (a named symbol, e.g. `symbol [ (low, us 2) ]`) usable in a frame; the port already sends segment items, so it is language/compiler only. LUT: not needed. Also: DCC none, 1-Wire reset, S/PDIF preamble (as a level-violation symbol), I3C/SMBus START/STOP-like conditions.
- G-PULSE-WIDTH-CHECK (as DCC): reads at 2 us, no rejection of malformed cells.
- Command length by content (pak read 0x02 = 3 bytes, write 0x03 = 35) needs a table of lengths; done with branches; pak commands not implemented (a branch per command, 32-byte payload + CRC8 0x85 would fit the language: crc item exists).
