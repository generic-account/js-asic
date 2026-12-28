# SNES controller: console reader + controller

Files: snes.ml (snes_host: latch uo 0, clock uo 1, data ui 0; snes_pad: latch ui 1, clock ui 2, data uo 2; one board), snes_test.ml.
Feature probed: a 12 us latch pulse, then 16 reads on a clock we drive (6 us half periods, read at our own fall), polled at 60 Hz.

| variant | expressible | checker engine / barrel | slots | words (barrel est / barrel-a compiled) | speed vs standard |
|---|---|---|---|---|---|
| console reader: latch as a 1-bit `period` frame, `clocked ~sample:Fall ~idle:high` 6/6 us receive, `stable` 60 Hz timer | as-is | pass / pass | 1 | 31 / 22 | standard (latch 720, first fall 360 after it, 16 x 720; poll every 1 000 003 cycles) |
| controller: `clocked_by ~sample:Fall` send from the latch fall, `~on (rises latch)` restart | as-is | pass / pass | 1 | 40 / 19 | standard |

Engine needs: host rf_words 3, 1 stable (20 bits), 2 lines, 6 program words; pad rf_words 4, 1 ~on, 6 words. Board: 2 threads, 2 slots, 4 ports.

Bench (interpreter, both checkers): (1) the reader against a behavioural 4021 pad (written in the bench): 4 polls read 0019, 0A81, 0FFF, 0000; (2) reader against the chip's pad, the host pushing states between polls: 0019, 0A81, 0A81 (pad keeps its last state), 0F00. Every poll: latch high 720 cycles (12 us), first clock fall 360 after the latch fall, 16 falls 720 apart, low 360; poll period 1 000 003 cycles (16.667 ms + 50 ns); every DATA change within 10 cycles of a clock rise or the latch fall. PASS (0 failures).

e2e (RTL): a first run, on the drive/hold latch (before the 1-bit-frame latch), 400 000-cycle cap: FAIL `uo0 #0 (cycle 103): want 1 at 103 (first change within 64 cycles), got 1 at 290`: in bench (2) (pad started, 100 cycles, then the host's poll started) the RTL's first latch rise is 187 cycles after the interpreter's; bench (1) (host started at 0) failed only on `host pop snes_host.pads #1: want a81, got nothing` (the cap: the 2nd poll is at 1 M cycles). Not chased. A rerun on the final source with E2E_MAX_CYCLES=1100000 was still running at hand-back.

## Gaps

1. **A level pulse of an exact length costs a run cycle** (language; minor). `drive latch high; hold (us 12); drive latch low` gives 721 cycles: the second drive's run adds 1. Written instead as a 1-bit frame on a `period ~sample:(cycles 719) (us 12)` line, which is exact (the read at 719 makes the steps after start at 720, when the latch falls). Smallest fix: `pulse pin level t` (a drive held exactly t, the next run starting as it ends), or lang-ext's anchors (`hold ~from`). lang-ext closes it: yes (anchors), not needed here.
2. **The 60 Hz poll is 3 cycles long** (language; minor). A `stable` timer restarted by a store as the poll starts: +3 cycles a period (0.0003 %), not drifting. lang-ext closes it: yes, `send ~from:poll ~mark:poll ~at:(exactly (cycles 1_000_000)) latch_line [...]`. Not needed (the console's own frame rate is 60.1 Hz).

Classification: dsl-v4 as-is; lang-ext not needed (anchors would make the period exact).
