# MIL-STD-1553B remote terminal, 1 Mbit/s

Files: mil1553.ml (RT; plus a bus controller and a bus monitor for the bench), mil1553_test.ml (model bus: positive/negative from each enabled transmitter).

| variant | expressible | engine checker | barrel checker | slots | words (est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|---|
| RT: commands BC->RT / RT->BC, broadcast, mode codes 2/16/17/18/19 + no-data codes, status ME/BCR/BUSY, contiguity + parity checks | with workaround | pass | pass (944 cycles to spare) | 1 | 374 / 205 | full 1 Mbit/s |
| BC word sender (bench) | with workaround | pass | pass | 1 | 77 / 40 | full |
| bus monitor (bench) | with workaround | pass | pass | 1 | 37 / 20 | full |

Bench (interpreter): BC->RT 3 words (RT pushes cmd+3 data, status answered, words contiguous at exactly 1200 cycles, response 6.00 us mid-parity to mid-sync); RT->BC 2 words from the host FIFO; broadcast (no status) then Transmit Status shows BCR; Transmit Last Command and BIT word; a short message (2 announced, 1 sent) gives no status and ME in the next Transmit Status. All pass.

How: Manchester line at 1 us; words sent complemented (the DSL's Manchester is 802.3's, 1553's is the inverse), which makes 1553's odd parity exactly the DSL's even 1-bit crc. Sync TX = two drives and holds, the first landing at the release of the previous word (keeps data words contiguous). Sync RX = a stable of rx (command) / rx_n (data) over 1.25 us, then the mid-sync edge times a hold that starts the Manchester reader inside a 30-cycle window (after the sync, before the first bit's middle).

Gaps:
- G-VIOLATION (language; port): no way to send or read a deliberate non-Manchester symbol (sync) on a Manchester line. Worked around with drive/hold and stable/edge/hold; costs the timing hazards below. Smallest language fix: a `violation` item on coded lines: a list of (level, half-bits) segments sent/expected as-is, the reader matching it by levels at half-bit points (like ~hunt but on raw half bits). Port: a line-coding LUT indexed by (data bit, previous level, half-bit phase, state bit) plus a "raw" item flag covers the TX sync (raw segment items already exist: `seg`); RX needs raw half-bit reads (an RX word with manch off on the same port, i.e. a per-item mode switch). Also used by S/PDIF preambles, (DCC no), FlexRay no.
- G-MANERR (language + port): the Manchester reader reports no error for a bit without a mid transition (1553 requires rejecting the word; DALI and CEC have the same note). Fix: a `~else_` on Manchester items fired when no transition lands in [1/2, 3/4]... window; port: a sticky "no-middle" flag (tport has flags 0..3 in use; one more bit). The LUT does not cover it (it is a timing check).
- G-TIMED-START (language/checker): correct only because fixed step costs put a start in a window (reader start, sync drives, response 4-12 us). The engine checker counts these exactly; the barrel checker passes without checking them and barrel run lengths are op counts, so cycle-exact holds (sync 90/90) need re-tuning per target. Fix: let the checker verify "start in [edge+a, edge+b]" windows (a `~window` on receive, or `hold_until edge+t`).
- G-DUAL (language): dual-redundant buses need two engines sharing state (superseding command on the other bus); processes share only host FIFOs.
- Simplification: one transmit FIFO for all subaddresses (an RT has per-subaddress buffers: host-side work, not a chip gap given 6 FIFOs max).
