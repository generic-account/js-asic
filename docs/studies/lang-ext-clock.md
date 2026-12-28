# lang-ext F4 (clocks and line properties): barrel lowering plans

Status: PLAN (for the later lowering job). The constructs, their checks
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
