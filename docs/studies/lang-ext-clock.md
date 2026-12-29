# lang-ext F4 (clocks and line properties): barrel lowering plans

Status: PLAN, lowered in part in r4 (branch r4-lx-clock: section "Lowered (r4)" below; where it and the table differ, the r4 section is what the compiler does). The constructs, their checks
and the interpreter's semantics are in dsl/src/proto.mli and
dsl/interp/interp.ml; the benches in dsl/interp/test_ext/t_ext_clock.ml
are the reference for each one's exact edges. Port terms are tport.ml's
(section 1 and 2): a/b phases, E_change/E_read, modes ck, erise/efall,
nsel, od, idle_lvl/idle_drv; barrel terms are barrel-rtl.md's.

None needs a port change except where marked "hardware".

| construct | lowering | port/ISA change | checker (barrel) |
|---|---|---|---|
| `Timing.clocked ~read:t` | the data port, when timed with the clock port's a/b (started by the same @T): a = t, b = bit - t: E_read lands t after the bit's first edge reaches the pin (the port reads the synchronised pad, as the interp's 3 + t after issue). When the data port is clocked by the clock's net (nsel + ck), not possible: the read is the sample edge. So `~read` forces the timed form | none | the model's read time = the interp's (3 + t after issue); room after the read as `room_after` |
| `park c` | per bit: a TX segment with the level for the change-to-read part, then a release segment (tx = 0) for the rest of the bit. Our clock, timed: a then b; period: a = read point; clocked_by: one TX bit then a release item queued for the sample edge (port ck: the release item waits E_read) | clocked_by: none if a release item can start on E_read; else hardware (a "release at E_read" item flag, P spare bit) | due rule per park bit as a constant; tx must be od or inout (already a build error) |
| `~sample:Both`, our clock | the clock port sends alternating bits a phase each (a = t_low, b = t_high, one bit a phase = a TX word of 1010.. with a = b = phase); the data port timed with a = t_hold, b = phase - t_hold, so a bit per phase; reads: a = ~read (default phase/2). Different t_low/t_high: two-segment items per bit (seg), or require t_low = t_high (first lowering: require it, a barrel build error) | none | due per phase (half period): the shortest phase bounds every bit's room |
| `~sample:Both`, their clock | mode ck with erise and efall both set: every edge is E_read, and E_change for the next bit (a = t_hold after it). The port's ck mode takes the change edge as ed_n, the edges not selected; with both selected there is none: hardware, E_change = E_read + a when erise & efall (a 2-input term in the edge logic) | hardware (small): ck with both edges | min_period/2 - 1 per bit, as the interp |
| `clocked_by ~preload:true` | port ck preload (minimal-changes.md M10: exists): the first TX bit is placed on the pin at the item's write, and the first E_change takes the second bit | none | the first bit has no due point; the second is due at the first change edge, which the other side makes |
| `clocked_by ~release_at_edge:true` | the last driven bit is followed by a release item queued behind it (ITEM seg, tx = 0) that starts on the next E_change, instead of the transfer end's immediate release (PABORT/idle). The step after the transfer waits for idle (PCFG blocks while busy) | none (if a seg item can wait for a ck edge; else the same flag as park) | the following step's start = the next change edge, unbounded: a timed step after it is the other side's clock |
| `field ~order:Lsb_first` | BREV (n bits) on the field's register before OUT, after IN; on a mixed field the compiler splits the word at the field boundary | none | one ALU op per field per word in the due budget |
| `line ~de:pin` | a third port on the DE pin: a DRV high (r = 3) at the first driven bit's @T, a DRV low at the release (the line's last-bit end, or a by_receiver bit's @T); by_receiver inside a transfer: DRV low at its start, high at the next driven bit. Same @T as the tx items, so edges are exact | none | +2 port instructions per driven run in the due budget; the DE pin is a port (uo or uio) |

## Notes

- `~read` and `park` on a line we clock with the timed form need the data
  port's a/b to differ from the clock port's: they already are separate
  ports, so this is a CFG per transfer.
- `~sample:Both` on our clock: the first bit of a fresh transfer is the
  phase at the clock's idle level, from at once (no edge before it); the
  last bit ends at an edge, which the clock port must send (16 bits = 16
  edges, idle level restored on even counts).
- Both, their clock: the interp's fresh first bit changes t_hold after the
  last edge seen, or at once; the port's ck mode starts on the item's
  write in the same way.
- `~preload` with `~sample:Both`: the first edge reads the first bit (no
  separate change edge): it is the plain fresh Both send.
- M10 "release at the next change edge": the interp already releases a
  last by_receiver bit at the next change edge on clocked_by when the
  transfer is followed by another bit of the same line; but a following
  fresh timed step (wait/hold) or the transaction's end releases it at
  once (the SPI modes 1/3 rule: rel_s2). Changing that default changes
  existing benches, so it is opt-in (`~release_at_edge:true`).

## Lowered (r4)

Code: compile/barrel_lower.ml and dsl/src/barrel_model.ml, in
`(* lx-clock *)` blocks; `Barrel_model.lx_clock` lists the names the gate
lets through. e2e: `e2e/test_ext/test_ext.exe <bench>` (RTL against the
interpreter); benches in dsl/interp/test_ext/t_ext_clock.ml. No port, ISA
or cond change; images of dsl/examples + dsl/fanout unchanged (42
identical); xcheck green on the boards (49 instances), and xcheck_ext
breaks only the 3 bounds that were already broken (pr_a/p_sender x2,
retry_rx/partner_p).

| construct | status | ops (compiler) | model cost | e2e bench (RTL) |
|---|---|---|---|---|
| `field ~order` | lowered (not by BREV, as the plan said): the field is flushed out of the pack and sent or received as its own port words in its own bit order (the port's lsb flag per item) | the field's own OUT/IN items; no EXT packing inside it | the same per-item costs, with the frame's order flipped for the field; also counts the process's first port configuration words (v1 undercounted them) | `field_order_rtl` PASS (x4). `field_order` FAILs on v1 issues (below) |
| `line ~de` | lowered on period sends: a DE port (Pm.idle_drv, the data port's a/b, its tick) gets a word per data word (all ones while driven, zeros for a by_receiver part), aligned by an AT in the transfer's lead | +1 OUT per data word; per transfer: PCFG of the DE port, LDI 0xFFFF (and zeros when there is a readback), an AT in the lead | +1 op per port word, +4 to 6 ops a transfer, one more port | `rs485_de` PASS (x2), `rs485_de_lead` PASS |
| `Timing.clocked_by ~release_at_edge` | lowered: a driven last bit (an ACK) is queued before the receive's IN, so the ck port releases it at its own next change edge; the next step that is not a transfer on that port waits for the port to go idle (PCFG x_wait) | the ACK's OUT and LDI move before the IN (the RX item before it: rep off); +1 PCFG (x_wait) | +1 op | `release_at_edge` ack_at_edge PASS; ack_early FAILs on a v1 issue (below) |
| `Timing.clocked ~read` | lowered for a fresh receive of one port word with constant phases: the data port reads at its own E_read, a = t after the clock's first edge (es + nsel + the clock's net through rnet; a, b = t_low + t_high - a), not via the AT lead (that read one bit late) | the data port's config (+3 words, rnet); the RX item without rep, last | +1 op, +8 program words | `strobe_read_rtl` PASS; `strobe_read` FAILs at its second start (the harness's host latency, below) |
| `park` | lowered on a period line's send: per bit a driven segment at the bit's level to the read point, then a released one, when both parts are 16 cycles or more (the second segment must be queued during the first) | LDI of the two counts; 2 OUT (segments) per bit | 2 + 2 ops a bit, one Out event a bit | `park_period40` PASS. `park_period` (10-cycle parts) and `park` (our clock) are refused |
| `Timing.clocked_by ~preload` | lowered for a fresh Rise/Fall send whose first item is a 1-bit constant (PS/2's start bit), by a rewrite both the checker and the compiler apply (`Barrel_model.lx_preload`): drive that bit on tx, wait for the clock's first change edge, then the rest as a plain clocked_by send (a fresh ck TX word drives its first bit at once and changes at the change edge after a read). The interpreter keeps the original | DRV + WAIT on the edge + the plain send | the rewritten process's | `ps2_pre` PASS (cycle-exact). `ps2_preload` FAILs on the v1 hold (below) |
| `~sample:Both` | refused (both clocks) | | | `ddr`: SKIP with the reason |

Refused, and the hardware each needs (estimates are the gate count of the
edge/phase logic in hw/src/tport.ml, not synthesized):

- `~sample:Both`, their clock: tport's ck mode reads on one edge and
  changes on the next, so with erise|efall it moves one bit every two
  edges. Ask: in ck mode with both edges selected, make every edge both
  E_read and E_change (the change a later). A few gates in the edge
  logic, no flop.
- `~sample:Both`, our clock: no hardware needed (the plan's timed form:
  the clock port sends 1010.., the data port a bit a phase), but not
  lowered in r4. Refused as not lowered.
- `~preload` beyond the rewrite (a first bit from a field, Both): tport ck
  takes a fresh TX word's first change at the change edge after a read,
  so a preloaded data bit's change at the first change edge can't be
  queued. Ask: a preload mode bit (Pm bit 13 is free) that starts a TX
  word in ph_cw. About 1 flop for the config bit and 2 muxes on the
  phase's start.
- `park` on our clock: in segments the clock-out holds the clock at
  idle, so a segment cannot be a clocked bit. Ask: a segment item that
  clocks, or the release-at-E_read flag below.
- `park` on their clock: the release must start at the sample edge
  (E_read), and items start at E_change. Ask: an item flag "starts at
  E_read" (one spare item bit, a mux on the item start's edge select),
  the plan's M10 flag.
- `park` with a part under 16 cycles; `~read` on Both, runtime phases,
  open-drain clocks, sends or several port words; `~de` on receives,
  by_receiver transfers, runtime periods, stuffed/coded/lane/raw lines:
  compiler limits, refused by name (the checker reports the same).

The refusal texts: Barrel_model.lx_clock_hw (the gate's message, via
lx_why) and the `unsupported` calls in the lx-clock blocks.

Corrections to the plan above: the port has no ck preload (tport ck
starts a fresh TX word waiting for E_read); `field ~order` uses item
order, not BREV.

Open issues (v1, outside this group, found by these benches):

- `hold` after a drive is `ADDT now+d`, issued a slot after the drive: on
  a 1-thread barrel (8 cycles a slot) a 50-cycle hold lasts 72 cycles,
  outside a 40-cycle clocked_by line's 5-cycle edge tolerance
  (`ps2_preload`'s request to send).
- A period receive whose first RX word is 1 bit (a start bit) overruns
  (`field_order` o_rx; the same without `~order`).
- On clocked_by, v1 queues an ACK behind the receive's repeat, so it goes
  out a bit late (`release_at_edge` ack_early; the i2c_pair board's e2e
  fails the same way).
- The e2e harness starts a host transaction after cycle 0 about 167
  cycles late, so a bench's second start fails its first change
  (`strobe_read`, `field_order` o_tx).
- A fresh v1 clocked_by send without ~preload drives its first bit at
  once (the port's behaviour), where the interpreter waits for the first
  change edge (`ps2_preload`'s host_send_late).
- The v1 model undercounts PCFG and clock-port words; r4 counts the
  process's first configuration and ~read's words only (counting every
  configuration pushed onewire_master over 1024 words).
- `~de` on a transfer whose AT lead is dropped leads tx by up to one
  issue (exact with the lead: JS_BARREL_LEAD_FREE=0).
