# The condition unit (2026-12-24)

A standalone, proven and measured block: `hw/src/cond.ml` (spec in its top
comment), `hw/src/cond_props.ml` + `formal/cond.sby`, `hw/test/test_cond.ml`,
`hw/bin/cond_blocks.ml` (the area variants). It is not wired into the chip
yet; the wiring plan is at the end, to apply after the ISA merge.

## What it is

8 chip-wide entries, replacing bchip.ml's 4 nets (council-1: all three
reviewers). Each entry:

- 2 sources a, b (6-bit select: pin_s 0-23, entry outs 24-31 including
  itself, soft flags 32-39), plus their previous values a', b';
- a 16-bit LUT over (a, a', b, b'): any 2-input condition with edges
  qualified by levels (I2C START = ~a & a' & b with a = SDA, b = SCL), a
  quadrature step, a toggle (self-feedback);
- an N-cycle filter (N = 1..8; f flips once L has differed from it for N
  cycles: I2C's 50 ns = N 3);
- modes: plain, held (out = f stable for thr + 1 cycles), count (cnt +=
  f), count-to (out = cnt >= thr), with a C-bit counter and threshold;
- out (the level), fired (sticky on out's rise, CLR, a rise in the CLR's
  cycle kept), stamp (tbase of the rise);
- optional pad outputs: any entry onto any uio/uo pad, push-pull or open
  drain, registered.

8 soft flags (SFLG set/clear masks). One command bus (CFG / CLR / SFLG /
PAD, 16-bit wd, wd_q for the silicon latches). Reads: level, fired, flags
vectors; rdata = stamp or cnt of rsel.

Timing (exact, static, stated in cond.ml §2): a pad change at p is on
pin_s at p + 2, in L at p + 2, in out at p + 2 + N (+ thr held), fired
from the next cycle, stamp = tbase(p + 2 + N [+ thr]); each chained hop
adds its own N (+ thr); pads one cycle after out. So a plain pin copy is
pad-to-pad 4 cycles, START without a filter is p + 3, with the 3-cycle
filter chain p + 6.

Design change against the council's sketch: the first version had 4 slots,
each a 40:1 source select with a 3-bit qualifier (level / prev / rise /
fall / either). It cost 42.0k for 8 bare entries; the source muxes
dominate. 2 sources with their previous values in the LUT give the same
edge-qualified conditions over 2 inputs for 22.1k. 3- or 4-input
conditions chain (1 cycle per hop, static). Quadrature is one entry per
direction; eth10's nested stables are a chain.

## Area and path

hw/barrel_area.sh's method (yosys + abc, CMOS5L typ, OpenSTA, no wires),
silicon build (config in dlhrq latches behind dllrq+and2 gates, stamps in
gated flops). um2; path = longest internal reg-to-reg, ns.

| variant | um2 | flops | latches | ns | delta |
|---|---|---|---|---|---|
| 8 entries bare (2 src, LUT16, fired; N = 1, plain only) | 22,101 | 48 | 240 | 1.43 | base |
| 8 entries, 1 source (LUT4) | 11,087 | 40 | 96 | 1.19 | -11.0k |
| 4 entries bare | 10,870 | 28 | 120 | 1.40 | -11.2k |
| (first design: 8 x 4 qualified slots, bare) | 42,042 | 64 | 456 | 1.74 | +19.9k |
| + filter on 8 / on 4 entries | 25,709 / 24,060 | | | 1.84 | +3.6k / +2.0k |
| + stamps 16-bit on 8 / on 4 | 31,291 / 26,330 | | | 1.42 | +9.2k / +4.2k |
| + counters 16-bit on 4 / 12-bit on 4 / 16-bit on 8 | 33,299 / 30,568 / 43,980 | | | 2.30 | +11.2k / +8.5k / +21.9k |
| + pad outputs on 15 pads | 29,542 | 93 | 330 | 1.50 | +7.4k |
| **recommended: 8 entries, filter + 12-bit counter + stamp on entries 0-3** | **36,576** | 172 | 324 | 2.47 | |
| recommended + pads 15 | 44,382 | 217 | 414 | 2.83 | |
| full: 8 entries, all features on all, pads | 64,458 | 373 | 530 | 2.76 | |
| 4 entries, all features, pads | 34,664 | 213 | 310 | 2.60 | |
| 4 entries, filter 4, stamps 4, 12-bit counters on 2 | 21,348 | 128 | 172 | 2.23 | |

The 1.208 mm2 core: 1% = 12.1k. Recommended = +3.0 points of utilisation
(minus the 4 nets it replaces, about 1.5k: 20 net_sel flops and 4 20:1
muxes). Pads are +0.6 points; 8 uio pads only would be about half.

Path: cnt flop -> cnt >= thr -> out -> another entry's source mux -> LUT
-> filter -> f, 2.5-2.8 ns before wires, far under the barrel's 7 ns. The
nets and the barrel's event mux see out as a function of flops and
latches (no new long path into tport; +1 level of logic vs a raw pin_s).

What each feature costs per entry: base 2.8k (12 select latches, 16 LUT
latches, 2 40:1 muxes, prev flops, fired); filter 0.45k; 16-bit stamp
1.15k; 12-bit counter 2.1k (16-bit 2.8k); pad 0.5k per pad.

Recommendation: **8 entries, 2 sources, filter + 12-bit counter + 16-bit
stamp on entries 0-3, plain on 4-7, pads deferred** (36.6k). Reasons:
- Entries 0-3 also drive the port nets; filtered, held and stamped
  conditions go there. 4-7 are cheap glue (edges, chains, toggles, flag
  conditions, quadrature second half needs a counter: put up/down on
  0/1).
- 12 bits hold 4095 cycles = 68 us: I2C bus free (282), eth10 quiet (576),
  CAN idle down to 250 kbit/s (2640); CAN at 125 kbit/s (5280) needs 13:
  chain a count-to entry or take 16 bits on 2 entries (+0.7k each).
- Stamps on 4 cover the exact anchors in council §3 (1553 RT, LIN, UPDI,
  PS/2): one or two edges per protocol.
- If area is tighter: 4 entries with the same features is 21.3k; the
  first cut after that is stamps (they need an IN path anyway).

## Proof and tests

- `formal/cond.sby` (k-induction, smtbmc bitwuzla, depth 20): PASS in 88
  s. Instance: 3 entries, 2 pins, 2 flags, 2 pads, 3-bit counters and
  4-bit stamps on entries 0-1, filter on 0-1, entry 2 plain. Ghost from
  the spec: config as written, sources from ghost outs (chaining end to
  end), an 8-deep L history for the filter ("flip when the last N L
  differ"), the counter per mode, fired / stamp from ghost out. Checked
  every cycle: level, fired, flags, rdata (stamp and cnt), pad_en / pad_o
  / pad_oe; held declaratively (out = f(t-thr..t) all 1, once thr cycles
  past the last ctl write / CLR); helpers (config, prevs, f, cnt, filter
  count = run of mismatches). Mutation check: filter off by one,
  CLR-beats-rise, held without saturation, stamp on level instead of rise:
  each fails BMC at depth 12.
- `hw/test/test_cond.ml` (cyclesim, chip size), all pass:
  - reference model from the spec, 40 runs x 3000 cycles of random config
    / CLR / SFLG / PAD / pins: 0 mismatches on every output;
  - I2C START / STOP with the 3-cycle filter: START out at pad + 6, STOP
    at pad + 6, stamps equal, a 2-cycle SDA spike while SCL is high
    rejected; START unfiltered in one entry at pad + 3;
  - CAN idle (P = 12, held 11 P - 1): fires at the last dominant bit's end
    + 11 P + 2 exactly, a dominant bit in the idle restarts it;
  - eth10 carrier sense (scaled): carrier_lost, busy (stable ~lost 27),
    quiet (stable lost 60) as a 4-entry chain, every rise at the cycle the
    spec's latency sum gives;
  - SPI CS: fall / rise entries, fired and stamps at pad + 3, CLR of one;
  - quadrature x4, random walk with steps every cycle, 5000 cycles: up -
    down counters = position;
  - count-to: fires after the 8th SCL rise, CLR rearms;
  - soft flags as sources; a toggle (pin 0 / 2) by self-feedback.

Run: `dune build hw/test/.js_asic_test.inline-tests/inline-test-runner.exe`
and the runner with `-only-test test_cond.ml`, or `make test`; `make gen`
then `cd formal && sby -f cond.sby`; areas: `hw/barrel_area.sh
_build/default/hw/bin/cond_blocks.exe OUT`.

## Wiring plan (apply after the ISA merge; nothing here is edited yet)

bchip.ml
- Delete net_sel / net_v (host 0x3200 + k) and nets' read-back.
- Instantiate `Cond.Make (struct let p = { Cond.chip with cnt_bits = 12;
  cnt_entries = 4; stamp_entries = 4; filt_entries = 4; pads = 0 (or 15);
  silicon = silicon () } end)` with pin_s = concat_lsb pin_s (20),
  tbase = bo.tbase.
- Command bus: from the barrel's W stage (below) or the host. Host: 0x3200
  + 2j (low byte, staged) / + 2j + 1 (high byte: commits), j = op:k:fld
  (2 + 3 + 3 bits), so 0x3200-0x33FF; a host command waits in a 1-deep
  register for a cycle with no barrel command (barrel cond commands are
  rare: setup, SFLG, CLR). wd_q: move the chip's existing `wd_q = r
  bo.p_wd` after the host/barrel mux (ports are not written in a host
  cycle), so no new 16 flops.
- Port nets: `nets = sel_bottom cond.level 4` (entries 0-3). tport is
  unchanged; csel picks one of the 4. Timing for clocked ports moves from
  pin_s to pin_s + N (N = 1 for a plain copy): +1 cycle against today, the
  checker's ck model adds it.
- Pads (if taken): pin_out p = pad_en ? pad_o : port pin_o, pin_oe p =
  pad_en ? pad_oe : port pin_oe, for p < 15 (uio 0-7, uo 0-6; uo pads
  ignore oe). The qspi lane override stays above it.
- Host read-back: 0x3400 + k: {fired, level} per entry, flags; 0x3410 +
  2k: stamp / cnt (rsel from the address when the barrel is not reading).

barrel.ml
- Events: add `c_level`, `c_fired` [8] inputs; in ev_bits put c_level k at
  kind 3 index 24 + k (free today) and c_fired k at kind 2 index 26 + k
  for k < 6 and kind 3 index 20 + (k - 6) for k = 6, 7 (ports 20-23 do not
  exist on this chip), or wherever the new ISA's source table frees 16
  codes. Soft flags need no source of their own (an entry reads a flag).
- Pseudo-ports 24-31 = entry k = port - 24 (the P format's 5-bit port
  field). W stage: when wp_port >= 24 do not raise p_wr; raise c_wr with
  c_k = wp_port[2:0] and
  - PCFG 24 + k, aux f, r: aux 0-3 -> CFG field aux, wd = r; aux 7 -> SFLG
    (wd = set | clear << 8, k ignored); aux 8 -> PAD (wd = the pad word);
    aux 9 -> CLR (wd = masks). Never blocks (busy = 0).
  - PSTAT r, 24 + k: r = {busy 0, rxv fired, txr level, flags 0}; CLR of
    fired k (c_op CLR, wd = 1 << k), as ports' PSTAT clears what it read.
  - IN r, 24 + k: blocks until fired k; r = stamp k (rsel = port[2:0],
    rcnt = 0); CLR of fired k in W. With a P-format flag (keep): r = cnt
    k, no wait, no clear (rcnt = 1).
  - PABORT 24 + k: CLR of fired k and cnt k.
  - txr/rxv/busy/q for p >= 24 come from the cond unit (txr 1, rxv fired,
    busy 0, q rdata) in the X-stage muxes (pbit / pword), not from p_*.
- ~on and WAIT then take any condition; the per-thread watch slots, soft
  flags and stable counters that bisa.ml assumes are not built.

bdecode.ml / bisa.ml
- Document sources: kind 3 24 + k cond level, the fired codes above;
  pseudo-ports 24-31 and their PCFG aux / PSTAT / IN / PABORT meanings.
  The "pin low" watch (kind 3 0-23) can stay (free) or go.
- Drop from bisa.ml (study ISA): watch slots, per-thread soft flags,
  stable counters, TSMP on a watch; RDP / EVT become WAIT-with-branch or
  PSTAT 24 + k; `ADDT base = stamp` becomes IN 24 + k + SETT/ADDT.

tport.ml: nothing (nets now come from cond entries 0-3; update §4's
text).

Compiler (compile/barrel_lower.ml)
- Allocate the 8 entries chip-wide at link time (a program's conditions
  across all its threads; fail if > 8, counters / stamps / filters only
  on 0-3, nets only on 0-3: a port's csel needs its condition there).
- Lower: `is p high/low`, `rises/falls p`, 2-input conditions -> one
  entry; started/stopped (I2C) -> 1 entry (or 3 with the spike filter:
  2 filtered copies + the edge entry); `stable c ~for_:t` -> held, thr =
  cycles(t) - 1 - (the hops' N + thr below it); nested stables chain,
  each subtracting its inputs' latency; `wait c` on an edge -> WAIT on
  fired + PSTAT 24 + k (clear) at the step's start ("edges remembered
  from the step's start"); exact anchors -> IN 24 + k then SETT stamp +
  delta - (2 + N); cross-thread 1-bit vars -> soft flags (PCFG aux 7) and
  an entry on the flag; quadrature -> 2 count entries, position = SUB;
  pin copies / MITM -> PAD.
- Emit the entry config words (cond.ml §3: src, lut, ctl, thr) in the
  setup code or as host writes in the image (bhost.ml: 0x3200 map).

Checker (barrel model)
- Model the unit exactly from cond.ml §1-2 (or call a shared OCaml model:
  test_cond.ml's Ref is one, move it to a library): level at pad + 2 + N
  (+ thr) + hops, fired sticky, stamp values, cnt; WAIT / ~on sample
  level / fired every g cycles of the thread; a clocked port's net = the
  entry's out (+N).
- Rules: <= 8 entries chip-wide, features on 0-3 only, thr < 2^12, N <= 8,
  a filtered entry's edges taken in the next entry (a filter > 1 drops
  1-cycle edge pulses), CLR / PSTAT of a fired bit only by the thread
  that owns it.
