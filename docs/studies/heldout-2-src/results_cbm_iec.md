# Commodore IEC serial bus (C64 PRG ch. 6 timing table; 1541 device side)

Files: cbm_iec.ml (controller = the computer, device = a peripheral at address `dev`; boards: controller alone, device alone, both on one chip on the same 3 open-drain pins), cbm_iec_test.ml.

| variant | expressible | engine checker | barrel checker | slots | words (checker est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|---|
| controller: ATN assert + Tat presence check, command bytes under ATN, data bytes as talker with EOI by timing (waits for the listener's EOI ack), Tbb, Tr, turnaround (DATA true, release ATN+CLK, wait device's CLK), listener until EOI (200 us timeout -> 60 us EOI ack), frame handshake both ways, No_ack/Not_present | yes (one 1-cycle hold workaround, below) | pass (std) | pass, slack not reported (slow) | 1 | 171 / 97 | standard (Ts 70 us, Tv 20 us, 90 us a bit; the C64's typical) |
| device: `~on` ATN -> DATA true (ATN acknowledge), command decode (LISTEN/UNLISTEN/TALK/UNTALK, other-address TALK untalks, secondaries pushed while addressed), listener with EOI, turnaround (Tdc, Tda 80 us), talker from a FIFO with EOI | yes | pass (std) | pass | 1 | 201 / 100 | standard |
| loop board (both on one chip, wired AND) | yes | pass (2 std) | pass (2 threads, 2 slots) | 1+1 | 372 / 197 | standard |

Bench (interpreter, chip 0 = controller + device 8 sharing pins, chip 1 = device 9 on the same bus): LISTEN 8, SECOND 15, "IN" + EOI "X", UNLISTEN, TALK 8, SECOND 15, turnaround, read "OK" + EOI "!", UNTALK in 10.6 ms. Device 8 got 49 4E 158 (EOI@byte) and commands 28 6F 48 6F; the controller got 4F 4B 121; device 9 acknowledged ATN (wired AND) and took nothing. On the wire: every data-valid CLK-false phase is 20 us, every CLK-true phase is >= 20 us, two EOI acks of 60 us, each >= 200 us after ready-for-data. Controller alone: Not_present (Tat). All checks pass.

Notes:
- Workaround (cost: 1 cycle): a listener's frame-handshake `drive data low` followed by an ATN entry's `drive data released` in the same run is a build error ("drive twice in one run"). A `hold (cycles 1)` at the top of the token loop separates them. This is a language rule, not a gap.
- Not attempted (not in the basic standard): C128/1571 burst ("fast serial", SRQ + the CIA serial port) and JiffyDOS-style loaders.

Gaps:
- G-RESPONSE-DEADLINE (language/checker). The standard has upper bounds from an edge we see to our next drive: Try <= 60 us (talker after the EOI ack's release), Tne <= 200 us, Tf <= 1000 us (frame handshake), Tat <= 1000 us (ATN ack), Tdc. They hold here only because runs are short. On barrel the checker never checks a run from a `wait`'s wake-up to the drive or transfer after it, so it cannot reject a program that misses them. The margins are huge here (us against cycles), so this program is correct in practice but unchecked. Smallest fix: a deadline on a step relative to the wait it follows (`send ~at:(window 0 (us 60))`, `drive ~within:`), which the checker bounds with the run's worst case. LUT: no (timing, not coding). M1-M10: covered by M1 (anchored timing: the wait's end is the anchor; window plus checker rule 2, run overrun). Shared with: PROFIBUS (TSDR), KNX (ACK slot after 15 bit times), SDI-12 (sensor reply windows), IO-Link (device response time), MDB (ACK within 5 ms), DHT22 (host response to the sensor's start).
- None at the port or ISA layer: three open-drain pins, a clocked open-drain talker line (the high phase starts when CLK reads high, so listener hold-off and stretching come free), a clocked_by listener line, edge waits with timeouts and one `~on`. 1 slot, with large slack.
