# lang-ext F2 (line alphabets): barrel lowering plan

Status: PLAN for a later job. The F2 constructs are in the IR (version 2),
the interpreter and the checker; `Ir.extensions` names them and the
engine compiler and barrel checker refuse them until this lands. Terms
are hw/src/bisa.ml's (ports section 2, ISA A section 3).

## Summary

| construct | port | ISA | Barrel_model / checker |
|---|---|---|---|
| `Coding.cells` | NRZ at the cell rate (period / n); a per-port cell table (assumed) or software | none with the table; else LDX per bit | cells per bit in the bit cost; table in the image |
| `cells "..."` | NRZ OUT/IN of the cells, table bypass flag | OUT flag `raw` (assumed) | n cells = n port bits |
| `coded ~else_` | violation sticky event (port event source +2) | EVT/WAIT on it | an else_ edge like `monitored` |
| alphabet (`Timing.pulses` symbols) | none (software, as pulses today) | DRV at T, ADDT; TSMP or WAIT on edges + TIME stamps | per-segment slot cost |
| `~tol` reader | none | WAIT edge, ADDT stamp, compare BLTUI | the decision latency (len + tol) as the bit's work window |
| `sym` / `syms ~into` | none | as one symbol each; syms: a branch chain over the candidates | as an item of one symbol |
| `chars ~data:5..9` | none (framing is software) | the char loop's count constant | data bits a char from the IR |
| `line ~inverted` | an invert bit per port, tx and rx (assumed), plus DRV level map | none | none (timing unchanged) |

## Coding.cells

Port: run the period timer at the cell rate (bit / n, a constant
multiple, the checker already demands it) with NRZ coding; each data bit
becomes n port bits. Two ways to produce them:

1. Port cell table (assumed, preferred): a 2 x states x n-bit table
   (biphase mark: 2 states x 2 x 2 cells = 8 bits; at most n = 4,
   states = 4: 128 bits) loaded by PCFG at transfer start, plus the
   state register. TX: each data bit indexes the table and shifts n cells
   out; RX: n cells collected at their middles are matched against the two
   entries of the state; no match sets the sticky event (port event 4p+2,
   shared with mon/arb) and delivers 0, state kept. OUT/IN keep counting
   data bits, so the item lowering does not change.
2. Software: the thread expands each bit (LDX from a table in the data
   page, OUT n cells) and decodes on read (IN n, compare, branch). Costs
   about 4 ops a bit: only at slow rates.

Sampling at each cell's middle is the port's period sample point at the
cell rate (sample = cell / 2); `~sample`/`~resync` are refused on cells
lines, so no SJW logic is needed per cell.

Needs: port table + state (about 140 flops), a `raw` flag on OUT/IN
(bypass the table: raw cells and sync patterns), PCFG field for the
table; Barrel_model: a cells line's bit time is n port bits, its RX
deposit happens after the last cell.

## Raw cells (`cells "0110"`)

OUT p, r, n with the `raw` flag: the n cells go to the port as NRZ bits
at the cell rate (NRZ lines: a cell is a bit). Read: IN raw, compare
against the constant (SUB/XOR, B NZ to else_). Not seen by CRC (the
port's CRC tap, when it has one, takes data bits only: raw bits skip it).

## coded ~else_

With the port table: the violation sticky event, tested as a `monitored`
item's is today (EVT after the item's last IN, or a WAIT on the event and
rx data). On `~tol` alphabets the software matcher branches to else_
directly. Checker: same edge rules as monitored (the else_ jumps).

## Alphabets (Timing.pulses with other starts, ~others, ~tol)

No port support (pulses are software today: timed drives and samples).

- Sending any symbol (data bit, `sym`, `syms`): one DRV at T per segment
  (level, ADDT segment length): k segments = k DRV + k ADDT. Symbols
  start where the previous one ended (T chain), so different start levels
  cost nothing extra. `syms ~into:v`: a branch on v (BEQI chain or LDX of
  a per-symbol segment table in the data page) then the same DRV loop.
- Point reader (no ~tol): as pulses today: WAIT on the start edge (now
  any level: the watch slot on rise or fall; released = rise), ADDT read,
  TSMP. The released-first fix is the edge choice.
- `~tol` reader: per segment WAIT on the next edge (watch slot on rx
  change) with a timeout at len + tol (WAIT src1 = T); the stamp (ADDT
  base 2) gives the edge time; BLTUI against len - tol: early is a
  violation; the timeout on a last segment is the held case. Candidates
  are decided by comparing the measured lengths (they share the measuring:
  one pass of edge stamps, then a compare tree over the candidates' bounds:
  about 3 ops a segment + 2 a candidate). The decision for a held last
  segment comes len + tol in: Barrel_model must give the work after it
  (store, next symbol's first WAIT) a window from that point to the next
  segment's first edge minus tol.

Needs: none in the port or ISA (watch slots on rx change exist; WAIT with
a T timeout and stamps exist). Barrel_model: per-symbol costs (k DRV/ADDT
pairs; matcher ops by segments and candidates) and the held-decision
latency; the checker's existing pulse rules generalise per segment.

## chars ~data:5..9

Character framing is software already (start bit, data bits, parity,
stop): the data count is the loop constant (OUT/IN n = data). 9 bits: an
IN of 9 into one register (n <= 16). Parity over 9 bits: the same XOR
fold. Needs: Barrel_model and the lowering take `data` from the IR node
instead of 8; nothing in hardware.

## line ~inverted

Port: an invert bit for tx and one for rx (XOR at the pin, after the
open-drain conversion is decided: logical 1 drives low, logical 0
releases on open drain), set by PCFG with the line. Timed drives (DRV)
of an inverted line's tx map the level in the compiler (high <-> low,
released kept); TSMP/RDP of its rx and watch slots on it XOR in the
compiler (EOR of the LUT output: free). The rest level is the inverted
idle (image: the pin's rest drive). Needs: 2 flops a port plus the PCFG
field; nothing in Barrel_model (timing unchanged).

## Lowered (r4)

Branch r4-lx-alpha. `Barrel_model.lx_alpha` = `chars ~data`, `line
~inverted`, `Timing.pulses symbols`, `sym`, `cells`; what these names
cover but the lowering does not do is refused by both the compiler and
the checker with the reason (`Barrel_model.lx_symbols_refusal`, the
`lx_issue`s, `Barrel_lower.inverted_ok`). Board images (dsl/examples,
dsl/fanout: 43) are byte-identical to r4-lang's.

| construct | status | ops / how | Barrel_model cost | e2e (RTL) |
|---|---|---|---|---|
| `chars ~data:5..9` | lowered | the character loop's data count from the IR (OUT/IN 1 + d + parity + stop bits, parity over d + 1 bits); a read that is not whole characters is refused | the same ops with d for 8 | chars_widths c9_a, c9_b PASS (9 bits); e1_a, e1_b PASS (7E1) |
| `line ~inverted` | lowered on NRZ period lines of one wire | no port invert bit (ask 9): XOR #0xFFFF before each tx OUT, XOR #mask(n) after each IN (character INs too); port idle/rest level, a held end level and the character start edge are the wire's (`wire_idle`); fused channel words off. Refused with other timings, ~resync, codings, lanes, a hunt, stuffed / monitored / arbitration items, a run-time-count read-back | +1 op per tx word, per IN, per character | chars_widths e1_a, e1_b PASS (7E1 inverted, idle low on the wire) |
| alphabet sends (`Timing.pulses ~others`, other start levels, `~tol` lines' sends) | lowered | a send on an alphabet line is a pulses send (`lx_symbols` rewrites its line to `Pulses`: the bit subroutine's DRV-free segment items, LDI + OUT seg per segment); the port tick also covers the syms' segments; such sends are not pinned by a machine nor sent through the code table | as pulses (2 a segment + 4 a bit) | symbols_tol sym_a PASS (x3: trit 0, 1, 2); knx_like knx_a PASS |
| `sym` / `syms ~into` (sent) | lowered | inline: LDI + OUT seg per segment; `syms ~into:v`: BNEI chain on v (past the last: the last), each arm its segments + JMP; one pulse-bit event with the worst arm's ops and the shortest arm's bits (later items' due times never later than on any path) | eval + (k - 1) + 1 + 2 x longest; the other arms' code as words | symbols_tol sym_a PASS |
| `cells "..."` on an NRZ period/clocked line | lowered | `lx_symbols` rewrites it to `expect` of the cells (`reserved` without ~else_), the constant in the line's bit order, outside crc/stuffed/chars/feed/coded (which it would bypass: refused there) | as expect / reserved | raw_cells raw_a, raw_b PASS (x2: match, else_) |
| receives on alphabet lines (the `~tol` length reader, point-read `sym`/`syms`) | refused | no hardware needed (tport stamp mode gives exact edge stamps; WAIT with a T timeout for a held segment): the matcher (about 3 ops a segment + 2 a candidate) is not written. Note the bench's 8-cycle segments are below what software can measure at any slot count (4 cycles an op); KNX/PT2262-rate segments (thousands of cycles) are not | refused | sym_b, sv, knx_b SKIP |
| `Coding.cells`, `coded ~else_` | refused (the `Coding.cells` / `coded` gate) | ask 8 (port cell table + state, about 140 flops a port; the violation sticky event). Software (LDX per bit) is about 6 ops a bit: the bench's 32-cycle bits do not fit. Note: tport's existing code table (uio and lead classes only) has `bmc`, `manchester`, `fm0`, `miller`, `diff_manchester` and `nrz_inv`, and sets mis on a violation: Coding.cells codings equal to one of them could be lowered there with no new hardware (not done; raw cells inside such a line still need ask 4) | refused | bmc_a, bmc_b SKIP |
| raw cells on a Coding.cells line | refused | ask 8 + ask 4 (the table bypass flag) | refused | bmc_a SKIP |

Checker fixes found on the way (v1 model bounds, not alpha constructs):

- Pulse bits are not held as FIFO words before a send's start
  (`sim_tport`): the port takes one segment item ahead, and the
  lowering holds none. pr_a/p_sender: checker 1 < compiler 2 slots, fixed
  (checker 2).
- A transfer's setup (PCFG mode, a, b, an extended register) now counts
  as program words, not only as ops: c9_a's one-character send had no
  other slack (checker 7 < compiler 8 words).

Open: pulses_released pr_a still FAILs on the RTL: its `drive low; hold
50; drive released` releases about 9 cycles late at its 2 slots (the
ADDT starts the hold one issue after the DRV; the next DRV issues after
the WAIT wakes); the e2e tolerance on a 50-cycle interval is 5. This is
the v1 drive/hold lowering (neither model bounds a drive's lateness
after a hold), not the pulse reader (pr_b PASS).
