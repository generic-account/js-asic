# USB 1.1 full speed on the barrel chip (study, 2026-12-28)

Question: can the barrel chip be a USB full-speed (12 Mbit/s) device or
host at 60 MHz, i.e. 5 cycles a bit and 40 cycles a byte, and what does
each way of getting there cost? Branch r4-usbfs. Today usb_ls (1.5
Mbit/s) does not even fit at low speed: jsc reports `usb_ls usb_device
998 words, >8 slots, 10 op/bit` (software NRZI and stuffing, ISA rev 2
dropped them from the port: council-1.md, minimal-changes.md). Area is the
binding constraint (area-levers.md: the chip must shrink to ~330k um2 of
synthesis to route; package B has 6 threads and 6 ports behind an any-pin
mux), so every option is priced in um2.

## 1. What USB full speed requires (USB 2.0 spec; its FS text is USB 1.1's)

| requirement | spec | at 60 MHz |
|---|---|---|
| bit rate 12 Mb/s +-0.25% | 7.1.11, Table 7-9 (T_FDRATE) | 5 cycles a bit; the two ends drift up to 0.5%, 0.025 cycles a bit: half a bit after 100 bits, so the receiver must re-time on edges |
| receiver re-times on every transition (a DPLL); jitter T_JR1 18.5 ns, T_JR2 9 ns | 7.1.15.1, Table 7-10 | read ~mid-bit, re-timed at each edge (both directions of change) |
| J = D+ high, D- low (FS); K the opposite; SE0 both low | 7.1.4, Table 7-2; 7.1.5.1 | two pins, one differential pair |
| device identifies as FS by a 1.5k pull-up on D+ | 7.1.5.1 | external resistor (or a pin driven high through 1.5k); idle J is the pull-up |
| NRZI: a 0 is a change, a 1 none | 7.1.8 | after stuffing on send, before destuffing on receive |
| bit stuffing: a 0 after six 1s, from SYNC on (SYNC's last 1 is the first of a run), also right before EOP | 7.1.9 | changes word lengths and bit positions: data-dependent timing |
| receiver: drop stuff bits; seven 1s = stuff error, ignore the packet; up to six bit times without a change before EOP are accepted (dribble) | 7.1.9.1 | the SE0 must win over the stuff check |
| SYNC = KJKJKJKK (00000001) | 7.1.10 | hunt the end of SYNC (hubs may eat its first bits) |
| EOP = SE0 for 2 bits then J for 1 bit; source SE0 T_FEOPT 160..175 ns; receiver accepts SE0 >= T_FEOPR 82 ns | 7.1.13.2, Table 7-10 | send SE0 exactly 10 cycles (166.7 ns) on both pins in the same cycle; receive: the packet ends at the first SE0 read |
| an SE0 shorter than T_FST (14 ns) may be skew, not SE0 | 7.1.4, Table 7-10 | sample mid-bit, not at edges |
| inter-packet delay >= 2 bit times; a device answers within 6.5 bit times (7.5 with a captive cable) of the host's EOP | 7.1.18.1, Table 7-10 (T_RSPIPD1) | >= 10 and <= 32 cycles from the host's SE0-to-J |
| a host times out after 16..18 bit times | 7.1.19.1 | 80..90 cycles |
| reset: SE0 > 2.5 us; suspend: 3 ms idle | 7.1.7.5, 7.1.7.6 | the condition unit's stable watches (as usb_ls) |
| CRC5 (tokens) x^5+x^2+1, CRC16 (data) x^16+x^15+x^2+1, LSB first, residuals | 8.3.5 | the barrel's CRC op, one per byte |
| SETUP is always ACKed (no NAK, no STALL) | 8.4.6.4 | the ACK after a SETUP's CRC16 must make the 6.5-bit window |
| packets: control EP0 8..64 bytes, bulk 64, iso <= 1023 | 5.5.3, 5.8.3, 5.6.3 | 64 bytes = 512 bits + stuffing: resync is not optional |

Per byte the line gives 40 cycles (more with stuff bits, never fewer). A
thread with s of the 8 slots issues every k = 8 / s cycles (issue variant
C: back to back where independent, a branch holds the next fetch 3 cycles).

## 2. Options

Areas: hw/barrel_area.sh (yosys abc area script, CMOS5L typ, silicon
build), one uio port, d = 16, TPORT_VARIANTS=1 (hw/bin/barrel_blocks.ml).
"min" is the uio class without co, rnet, code, hs (10,373 um2, 4.42 ns);
package B's uio (no code table, with hunt) is 12,711 um2.

| port | um2 | delta | longest path (ns) |
|---|---|---|---|
| min | 10,373 | | 4.42 |
| + nrzi (rel, inv) | 10,652 | +279 | 4.53 |
| + lend (end on a net) | 10,914 | +541 | 4.30 |
| + pair (aux = ~pin, SE0 segment) | 10,750 | +377 | 4.64 |
| + stuff (run counter, insert / drop / check) | 11,758 | +1,385 | 5.29 |
| + all four (option a) | 12,495 | +2,122 | 4.54 |
| + all four + hunt | 14,233 | +3,860 | 4.23 |
| + code table | 13,830 | +3,457 | 4.53 |
| + code table + stuff | 15,318 | +4,945 | 5.39 |
| + code table + stuff + lend + pair (option b, still no resync) | 15,688 | +5,315 | 5.34 |
| uio as built (code, hunt, ...) | 15,986 | | 4.79 |
| uio as built + option a | 17,992 | +2,006 | 5.47 |
| package B uio (no code) | 12,711 | | 4.01 |
| package B uio + option a | 14,789 | +2,078 | 4.85 |

With the pin mux the features go on one port of the pool (the one with
the hunt), not on every pin: option a costs the chip ~2.1k um2 for one
USB-capable port (0.6% of package B's 330k), 4.2k for two.

### a. Port line features: NRZI + stuffing + end on SE0 + the D+/D- pair (recommended)

tport.ml section 9, generator flags stuff, nrzi, lend, pair (TPORT_LINE=1
puts them on uio / lead; default off). Four small, separately useful
mechanisms, each a config field:
- stuff (x6): after k equal bits or k ones the next bit is a stuff bit
  (sent / dropped and checked, mis on an error), the run spans a frame's
  words. Existed as an unbuilt A/B feature; fixed here (a stuff bit just
  before a word's last data bit ended the word: byte 0x7E; a hunt's
  matching read now counts in the run, as USB's SYNC needs).
- nrzi (x9 rel, inv): level := (rel & previous level) ^ bit ^ inv on send,
  bit := (rel ? read ^ previous read : read) ^ inv on receive. NRZI (USB,
  HDLC), NRZ-M, inverted NRZ (S.BUS, inverted UART) for 279 um2, against
  the table's 3,457.
- lend (x9 end, esel): a read of an RX word that sees net[esel] high ends
  the word: its bits so far are deposited, flag lost is set (IN's P), the
  queue is dropped. The nets are the cond unit's LUTs (entries 0-3), so
  SE0 = ~D+ & ~D- is one cond entry; the stream loop needs no per-word
  check of the condition and the end is exact (the SE0 read is no bit,
  so a dribble bit or a pending stuff check cannot fail the packet).
- pair (x9 pair): the port's aux output (ck_o, routed to the D- pin by a
  clock net) is the complement of the pin, driven with it; a segment with
  mon drives aux = level, so an SE0 segment drives both pins low in the
  same cycle. With rsy, edges re-time only while the pin is released.

Thread work at P = 5 (40 cycles a byte):
- receive (OUT / SETUP data): `IN r, p, 8` (P set: the packet ended, the
  word is the partial rest) / `B P` / `CRC r` / `PUSH ch, r` / count /
  loop: 5-6 ops, 20-24 cycles at 2 slots (k = 4);
- send (IN data): `POP` / `CRC` / `OUT p, r, 8` / `DBNZ`: 4 ops, 16 cycles
  at 2 slots; SYNC and PID are constant words; EOP = 3 segment items;
- the turnaround (answer within 32 cycles of the host's SE0-to-J, SE0
  seen ~10 cycles before it): token checks (PID, CRC5 flag, address) and
  the first OUT, ~10 ops at 2 slots, ~20 at 4.
Slots (jsc, measured): usb_fs 2 slots, 697 words, 6 ops a byte; usb_ls
1 slot, 689 words (without the features both are > 8 slots, ~1000
words, 10 ops a bit). The slot count is not the binding limit: the work
between two host packets is (section 4).

Generality: stuff serves HDLC / SDLC / AX.25 (k = 5 ones), CAN / CAN FD
(k = 5 equal, complement: frees CAN's 1-3 slots of software stuffing,
council-1.md), USB LS and FS; nrzi serves HDLC / SDLC NRZI, NRZ-M, any
inverted line; lend ends any receive on a condition (SPI target frames on
CS, I2C STOP, eth10 carrier loss, a variable-length frame with an
end-of-frame line state); pair is the only USB-specific part (377 um2) and
also gives a differential driver pair (RS-485-style D / ~D from one port).
Conceptual complexity: low; each is a few lines of the port spec and one
config field, and stuffing is the one that changes timing (word lengths
grow by stuff bits; the contract's earliest due / deposit is the
unstuffed one, so the checker's bounds hold as they are).

### b. The line-code table as the single coding path, with a run-length stuff counter

The owner's A/B: one programmable table (tport section 7) for every code
versus fixed modes plus the rel / inv bits. The table already gives NRZI,
Manchester, biphase mark / space, differential Manchester, Miller, pulse
widths and pin pairs. For USB FS it needs, on top of the table (+3,457):
stuff (+1,488 measured on the table port), lend (end on SE0), an aux that
releases with the pin (the table's aux is driven whenever the table is
on, so D- would fight the host at idle; pair's +377 logic), and resync in
table mode, which the table does not allow (code is illegal with rsy:
its receive samples at fixed phase ends). Without resync a 0.5% clock
difference walks the read point ~1.5 cycles off after ~60 bits, so only
packets of about 6 bytes or less are received reliably: not USB. So b is
>= 5.3k um2 a port plus a new resync-in-table mechanism (not built), for
the same USB result as a at 2.1k; its extra generality (biphase, Miller,
pulse widths) is used by no board today (area-levers.md: "no board uses
the code table"), and package B drops it.

Verdict on the A/B: fixed modes (plain timer, Manchester, clocked) plus
rel / inv. The table costs 12x the rel / inv bits for codes no board uses;
the codes it adds over rel / inv are Manchester-family variants that the
fixed Manchester mode with rel would mostly cover (biphase mark = rel
Manchester: not built, a follow-up if a protocol needs it).

### c. Software only

Proof that no slot count works without port changes:
1. One thread: NRZI and stuffing per bit in software are ~5-10 ops a bit
   (tport.ml section 1; jsc today: usb_ls 10 op/bit at P = 40, >8 slots).
   At P = 5 a thread issues at most 5 ops a bit even with all 8 slots
   and back-to-back issue, and every per-bit loop has a branch (3-cycle
   hold): impossible.
2. The best software method: raw 16-bit port words, NRZI decoded a word
   at a time (~5 ops), destuffing by table lookups on (run, nibble) in the
   data SRAM (~10 ops a nibble: EXT, OR, LDX, unpack 3 fields, shift-in,
   count), byte assembly with CRC and PUSH (~6 ops and a branch a byte):
   ~70 cycles of issue per 80-cycle word, so the throughput fits only
   with all 8 slots on one thread (the whole chip), hand-written (the
   compiler cannot emit it).
3. It still fails the turnaround. A raw RX word is deposited only when
   full, so the last data bits arrive up to n - 1 junk bits (the EOP and
   idle) later, then need ~n/16 x 70 cycles of decoding and the CRC16
   verdict before the ACK; the deadline is the host's SE0-to-J + 32
   cycles, ~47 cycles after the last data bit. n = 16: 75 + 70 cycles;
   n = 8: 35 + 35; n = 4: 15 + 18 but then the per-word overhead (IN,
   NRZI, a branch) exceeds the 20-cycle word. A SETUP cannot be NAKed
   (8.4.6.4), so the ACK must make it. Send could be pre-encoded while
   idle (the IN data is queued before the token), and tokens could be
   matched raw against precomputed patterns, but the OUT / SETUP data
   path cannot.
So c fails at every slot count; the minimum port change that rescues the
turnaround is lend's partial deposit, and with that the throughput still
takes the whole chip.

### d. Simpler variants

| variant | saves | costs | verdict |
|---|---|---|---|
| a without lend: `WAIT rxv, se0_fired` in the stream loop, PABORT at the end | 541 um2 | 1 op a byte; the junk after EOP keeps the port reading, so its stuff check can fire on the EOP itself (5 ones then SE0 SE0 = 7 ones when the last level was K) and the thread cannot tell; no partial word | worse: a false stuff error on legal packets |
| a without pair: D- on its own port, both ports fed the same words, starts aligned by AT | 377 um2 | a whole port (10-15k, one of package B's 6), 1 op a word more, two AT per packet | worse |
| software NRZI on words + port stuffing only | 279 um2 | not possible: a stuff bit changes every level after it, so NRZI must sit after the stuffer (send) / before the destuffer (receive) | impossible |
| a CRC unit per port (CRC5/16 on the bits in the port) | 1 op a byte | ~1.0-1.5k um2 a port (16-bit LFSR, poly), not built | not needed: 2 slots fit with the barrel's CRC op |
| low speed only (P = 40) with option a | | the same hardware | usb_ls from >8 slots to ~1 |
| a fixed USB SIE (sync, EOP, CRC, PID in the port) | thread work | more area, USB only | against the flexibility goal |

### Options table

| option | area (chip) | slots for FS | per byte (thread) | generality | complexity |
|---|---|---|---|---|---|
| a. port nrzi + stuff + lend + pair | +2.1k um2 on one port (+4.2k on two) | 2 (usb_ls 1); the gap between host packets needs receive-ahead (section 4) | 4-6 ops: IN / B P / CRC / PUSH (rx), POP / CRC / OUT (tx) | stuff: HDLC, CAN, USB LS; nrzi: HDLC, NRZ-M, inverted lines; lend: any receive ended by a condition; pair: USB, differential drivers | low: 4 config fields, one timing-changing (stuff) |
| b. code table + stuff counter (+ lend, aux release, resync-in-table) | >= +5.3k a port, plus unbuilt resync-in-table | as a | as a | + Manchester family, Miller, pulse widths, pin pairs (no board uses them) | high: a table program per code, a 3-phase receive, resync rules to define |
| c. software only | 0 | none: fails the turnaround at any count; throughput needs all 8 | ~70 issue cycles a 16-bit word | as today | high (hand-written, not compilable) |
| d. a without lend / without pair | -0.5k / -0.4k | 2 / 2 | +1 op | less | false stuff errors / an extra port |

## 3. Recommendation

Option a, on one port of the pool (the hunt port; package B already plans
hunt on two ports): +2.1k um2, all four features general except pair's
377 um2. Drop the code table (package B), keeping rel / inv as the NRZI
path. It also brings usb_ls, CAN (stuffing) and HDLC into 1-2 slots.

## 4. Prototype (r4-usbfs)

- RTL: tport.ml section 9 (stuff fixed, nrzi, lend, pair), Tport.version 3,
  behind TPORT_LINE=1 (bchip); default classes unchanged.
- Tests: hw/test/test_tport.ml "usb fs send" (D+ by the spec's reference
  encoder, D- = ~D+, SE0 10 cycles on both, J, release) and "usb fs
  receive" (66 bytes with 0xFF / 0x7E runs, host clock 5 cycles x 1.0,
  1.0025, 0.9975 and 1.005: all bytes right, the end at the first SE0,
  flag lost; seven 1s: mis).
- Formal: tport_props.ml's ghost model extended with the line features
  (section 8 of its comment); instance Line (all features but lanes and
  the table, plus stuff, nrzi, lend, pair): formal/tport_line.sby.
- Formal: make formal's tport (unchanged, PASS) and tport_line (the ghost
  model with stuff, nrzi, lend, pair, hunt; k-induction depth 20, PASS).
  It found three RTL corner cases, fixed: an item written in the cycle
  lend ends a word (kept in the buffer with the result: both in buf) is
  now dropped with the queue, and sets no late flag; trl (stuff bit after
  a word's last data bit) is cleared by STOP first; stuff needs k >= 1.
- Compiler (barrel lowering under TPORT_LINE=1, default build unchanged):
  NRZI -> x9 rel/inv, stuffed regions -> x6, stream ~until SE0 -> lend,
  the inverted D- copy -> pair, the SE0 segment, rsy, the SYNC hunt; a
  line of one configuration is set up once.
- Independent host (dsl/interp/test/t_usb_fs.ml, written from ch. 7-9, not
  from the device): NRZI, stuffing, SYNC, EOP, a resyncing receiver that
  checks PID, CRC16, stuffing, T_FEOPT, the bit grid, the 2..6.5-bit
  turnaround, 17-bit timeouts and retries; full enumeration (descriptors,
  SET_ADDRESS, SET_CONFIGURATION, strings with ZLP, EP1 NAK/DATA0/DATA1)
  with SOFs, host packets 2 bit times apart. Interpreter: passes at host
  clock offsets 0, -0.25%, +0.25% (41 / 39 / 40 transactions, 0 retries,
  device turnaround 3.8..6.0 bits, EOP SE0 always 10 cycles). It found
  four bugs in the device program (fixed).
- RTL (e2e, TPORT_LINE=1), first run: the device never answered. Cause:
  a compiler bug, not the port. The CRC op's LSB-first state is the
  reflected register (Bisa section 3: bit 0 is x^(w-1)), but the lowering
  BREV'd the received check bits (and the sent ones) as if it were not:
  the token CRC5 read right (2, the wire value), BREV made it 8, the check
  failed. Fixed in barrel_lower (init, xor_out and the residue go in
  reflected; no BREV). Only usb_fs has an LSB-first CRC check on RTL
  (hdlc's send path needs > 8 slots, untested on RTL). The port test "usb
  fs token: the last field bits right before SE0" (test_tport.ml) shows
  the port right: the 2/6/11/5-bit reads of a SETUP token at host clock
  x1.0, x1.0025, x0.9975 and SE0 seen up to 2 cycles early all read right;
  3 cycles early cuts the CRC5 short (lost). So the formal ghost model had
  nothing to catch here.
- RTL after the fix, variant C, host idle 64 bits, host gap 16 bits (the
  defaults, 8 and 2, are missed at once). Measured on the VCD, cycles from
  the host's SE0-to-J (bits at 5 cycles):

  | | 2 slots (compiled) | 8 slots (JS_BARREL_SPARE=all) | spec / host |
  |---|---|---|---|
  | SOF -> back at the SOP wait | 191..239 (38..48 bits) | 77..99 | next token 2 bits later (10) |
  | SETUP token -> DATA0 SYNC hunt armed | 245 (49 bits) | 107 (21 bits) | DATA0 SYNC ends 2 + 8 bits later (50) |
  | IN token -> device answers (NAK / DATA) | 226 | 101..137 | 10..32; host times out at 80..90 |
  | host DATA0 -> device ACK | (never: missed DATA0) | 74..76 | 10..32 |

  At 2 slots the hunt is armed mid-DATA0 and matches inside the data, so
  SETUP is never ACKed (the device NAKs every IN). At 8 slots SETUP is
  ACKed and descriptors go out, but every answer is 3-4x past the 6.5-bit
  turnaround and past the host's timeout; the e2e fails on the first
  answer's timing against the interpreter. A gap sweep cannot pass either:
  the interpreter's device times out past 18 bits of gap, the RTL needs
  ~49 (2 slots) or ~21 (8 slots) before it listens. The answer path
  (token check to first bit out) is the second blocker next to
  receive-ahead: ~100 cycles after the EOP even at 8 slots.

## 5. What it would take to ship

1. Receive-ahead (the remaining blocker, compiler + program): queue the
   next packet's hunt receive in the port behind the current one, so the
   port finds the next SYNC while the thread is still deciding about the
   last packet; the thread's per-packet work then only has to fit the
   whole packet time, not the 2-bit gap. Needs the hunt not to match in
   the EOP (gate the hunt with ~SE0, or start the next receive at the
   SE0's end: a small port rule) and lend not to drop that queued item
   (lend drops "the current item and the one pending" today). Issue
   variant C (chosen) cuts the gap work ~3x but not to 10 cycles.
2. The port change as prototyped on one or two pool ports (+2.1k um2
   each), Tport.version 3, documented (tport.ml section 9), proven.
3. The checker (Barrel_model) to model stuffing and lend exactly (today
   a conservative bound) and the e2e enumeration passing on RTL at the
   three clock offsets; then a board run (Urbana) against a real host
   with a 1.5k pull-up on D+ and the 27 ohm series resistors.
4. Owner decisions: the gap rule in item 1; whether pair (USB only, 377
   um2) is worth it over a second port; the A/B verdict (fixed modes +
   rel/inv, no table).

## 6. Receive-ahead on RTL (r4-t2a-cc, 2026-12-29)

The compiler now uses package C's port 1 lookahead (feature ahead,
tport.ml section 10: x9 keep, F8 + F9) for a machine whose receives all
hunt one pattern on one uniform line (barrel_lower.ml, r4-ahead; only
usb_fs uses it: no other board of any package changes, `jsc -emit` images
identical with JS_BARREL_AHEAD=0 and 1 on A, B, C). One mechanism:

- At a receive's frame end (the last read: the token's CRC5 check, or an
  arm that ends the frame, a handshake's PID) the next packet's hunt item
  H (2 bits, KK) is queued behind the EOP's RX word, that word's result
  taken (IN: else H's result would overrun it), then H's next RX item N1
  (6 bits, the PID's rest). The lend end keeps H, and a hunt that reads
  SE0 restarts, so the port hunts the next SYNC while the thread still
  checks the token. After our own packet, H and N1 are queued behind our
  EOP (its last, released segment at J, so NRZI's history is the idle
  line; a DRV would leave level 0 and the first J read a false 0).
- A state entered with the hunt queued (every path reaches a hunt site,
  `wait sop; hold; receive ~hunt`) lowers that site as a wait for H's
  result (rxv; its timeout later by 16 bits), no hold (the port's hunt
  times the grid), and the receive starts with its IN. A state entered
  only right after the token receive (Packet) knows the EOP's word taken:
  its EOP wait (`wait se0_seen`) is the lost flag's check. Gotos convert:
  to an idle state the port stops, to an armed one from idle it is armed.
- The thread then has until N1's end to take H's result and queue the
  item after N1: KK + 6 bits (the port holds one result and one item).
  That is the remaining deadline: host gap x 5 + 40 + 30 cycles after
  the token's SE0-to-J.

Measured on the RTL VCD (E2E_VCD, CHIP_PKG=C), cycles from the host's
SE0-to-J (E); host idle 40 bits, host gap 17 bits unless said:

| | 2 slots, before / after | 8 slots, before / after | spec / deadline |
|---|---|---|---|
| SETUP / OUT / SOF -> next hunt armed | 210..259 / 39..41 | 167..223 / 14..17 | the next SYNC's end: idle or gap x 5 + 40 |
| SETUP -> thread at the DATA0 receive (takes H) | - / 205..217 | - / 110..127 | gap x 5 + 70 (80 at gap 2, 155 at 17) |
| SOF -> thread at Idle's receive | - / 227 | - / 108..143 | idle x 5 + 70 (110 at idle 8) |
| IN token -> device answers (NAK / DATA) | 227..229 / 247..249 | 156..157 / 161..165 | 10..32 (USB 7.1.18.1) |
| host DATA0 -> device ACK | never / never | never / 138..140 | 10..32 |

(before: the same build with JS_BARREL_AHEAD=0; "never": the DATA0 was
missed.) The hunt is now armed before the next packet at either slot
count; at 8 slots, gap 17, the host's DATA packets are received and
ACKed 138..140 cycles after their E (2 of the 4 before the first fault;
before: none). The ahead costs the IN path 5..8 cycles at 8 slots
(the hunt queued and the EOP word taken at the token's end, the port
stopped at the goto to In).

The e2e still fails, at every host setting tried (8 slots: idle/gap 8/2,
16/2, 16/6, 40/6, 40/10, 40/14, 40/16, 40/17; 2 slots: 8/2, 40/17; gap
over 17.9 breaks the interpreter's own run, its device timing out after
18 bits): first fault a port 1 overrun.
- Defaults (8/2): the thread is at the DATA0's receive 110..127 cycles
  after a SETUP's E (8 slots), past the 80 the gap allows; after an SOF
  the next token's site 108..143 against 110.
- The answer paths: 161..165 cycles (8 slots) / 247..249 (2 slots) to the
  first bit of a NAK or DATA, 5..8x USB's 32. The e2e bench is open loop:
  the RTL chip sees the bench's bus, the reference device's answers
  included, at the reference's timing. An RTL answer that late overlaps
  the reference's on that bus and ends after the host's handshake has
  begun, and the queued hunt then finds the reference's packet or the
  handshake's tail (gap 17, 8 slots: cycle 5810, the hunt armed behind
  our late NAK finds the end of the reference's DATA1). So the e2e can
  pass only once the answer path is within about gap x 5 + 30 cycles of
  the reference's (115 at gap 17): ~50 cycles faster at 8 slots.
- The answer is the thread's work (CRC5 check, PID and address checks,
  the Packet -> In -> In0 dispatch, serve_in's tests, the send's setup:
  ~70 ops at ~2.4 cycles an op at 8 slots, branches 3). Queueing the
  reply behind the EOP word (F9's second use, as the port test does at +13
  cycles) needs the reply decided before the EOP: the CRC5 is read about
  5 cycles before the lend, so the decision cannot be made in time; it
  would have to be queued speculatively and stopped (PABORT) when the
  checks fail, which the compiler cannot derive from the program. Not
  done.

Open: the answer path (above) is the blocker for RTL enumeration; at 2
slots also the receive deadline (205..217 against 80..155).

## 7. Speculative reply (proposal, r4-usbspec, 2026-12-29)

Status: a proposal for the DSL core/library study (r4-dslcore,
docs/studies/dsl-core.md), which decides how it is expressed. Prototype
code is on branch r4-usbspec, not for merging. USB FS does not enumerate
on RTL yet (below).

**Problem.** USB lets a device 2 to 6.5 bit times (10..32 cycles at
60 MHz) from the host's EOP to its answer. The answer is chosen by the
packet's last bits (the token's CRC5; the DATA's CRC16). At 8 slots the
thread needs about 160 cycles from token to answer (section 6). Reading
ahead (section 6) does not help: the deadline for the decision and the
deadline for the first TX word are the same cycle, because the port holds
one pending item.

**Semantics (the reference).** `speculate ~commit ~after ?check body
~else_` after a receive means exactly
`check; branch commit (hold (after - c) :: body) ~else_`, where c is what
the check and the test cost in the interpreter. So the body starts
`after` cycles after the receive's end, whatever the check costs. The
body must reach a send on the receive's line through register work and
branches only. In the prototype this is sugar in `dsl/src/proto.ml`, with
no IR change and no interpreter change. The point is that a backend may
start the body's timing before it knows `commit`. usb_fs written this way
(prototype `dsl/fanout/usb_fs.ml`) passes the interpreter bench at
d = 0, +0.25% and -0.25%, with a turnaround of 17..23 cycles (3.4..4.6
bits) and no retries. Changes made along the way:
- The token's CRC5 is precomputed per address (`want0`), so the decision
  is a 16-bit compare.
- Packet does its EOP wait first.
- The EOP ends with a timed step, so the release lands at once rather
  than after the ACK's reports.
- Idle's wait times out after 20 bits, so a SET_ADDRESS command, which
  now has 7 CRC5 terms of work, is taken while the bus is idle.

**Hardware (F17, gated segment; `Tport.version` 6, feature ahead only).**
A segment with rep, pending behind a current repeating RX word with x9
keep, is not taken at that word's last read. The word repeats instead
until the lend end, and the segment then starts as an item written to
the idle port in the lend cycle. The reply's lead-in can therefore be
queued before the packet's last bits are read:
1. The segment is queued behind the last RX item.
2. It times the turnaround from the EOP.
3. The thread decides while it runs, then queues the reply's words
   behind it, or aborts with PABORT. The lend's lost flag stays for the
   EOP wait.

In RTL this is one 7-input AND term in `take_buf`
(`hw/src/tport.ml`), mirrored in the ghost (`tport_props.ml`).

Proof and test so far:
- `tport_ahead.sby` passes by k-induction with the change.
- The tport.sby and line sets, and make formal / formal-pkg C, have not
  been run.
- A port test in `test_tport.ml` reads the host's DATA0 through one
  repeating word with the gated segment queued. It gets all 76 words. The
  reply comes c + 2 cycles after the lend (J + 17 at c = 20, J + 7 at
  c = 10), the same at pb 4.9875 / 5.0 / 5.0125. Without rep, the stream
  stops after one word.
- Area and path: not measured (expected a few cells).

**Compiler (prototype, `compile/barrel_lower.ml`, `spec`).** It
recognises `receive; branch c (hold h :: body) else_` on the machine's
receive-ahead line. The lowering:
- `LDI S` before the receive.
- The gated segment's OUT right after the receive's last RX item. The
  OUT blocks while that item is pending.
- The commit test.
- Commit path: take the lend word, unless a lend stream took it, then
  the body. Its first send skips stop, configuration and the timed start,
  and goes behind the segment.
- Abort path: PABORT, then the else steps.

S comes from `after` and the receive's end relative to the lend.
Barrel_time and Barrel_model do not yet model the decision deadline,
and xcheck has not been run. A separate general fix: an armed hunt
whose timer runs out takes a result that is already there (EVT + BNEI),
so a timeout loop does not overrun N1.

**RTL e2e (CHIP_PKG=C, 8 slots).** FAIL, still on overruns. The first
one, an Idle timeout racing the hunt, is fixed by the EVT check above.
The next (cycle 1595) is in the path after a SETUP token. The abort
path, then Packet's EOP checks, take about 105 cycles. By then the
host's DATA0, 2 bits later, has passed the hunt and N1 (found at about
+80: the N1 deadline). The pid_ok test on that path also read a wrong
PID and has not been debugged. Token→answer and data→ACK have not been
measured on RTL, at any slot count.

**Timing budget with the segment.** The token's last read is about
L - 5 (L = the lend, the first SE0 read). J is about L + 8. The reply
must start by J + 32, so S ≤ ~36, and the decision plus the first TX OUT
must be issued within ~41 cycles of the last IN:
- About 17 ops at 8 slots (~2.4 cycles an op).
- About 10 at 2 slots.

The prototype's path to the first OUT is about 17 ops for ep0: 10 in
the test (vars reloaded from memory), 1 for the lend IN, 6 in the body's
branches. So 8 slots is marginal and 2 slots does not fit. Precomputing
the reply choice per endpoint (a 2-bit kind per endpoint, set in Idle)
would cut the body to one branch.

**Port-side select (prior-art.md section 0 #7) compared.**
- Psel queues two TX items and picks one by the last read bit(s) or a
  net, in the read's cycle: +2.1k µm² a port (tport section 8 / freeze.md
  F16; not built).
- It removes the round trip only when the choice is a function of the
  line. USB's choice is ACK vs NAK vs STALL vs DATA vs silence, decided
  by CRC5 + address + endpoint + PID + endpoint state. That is thread
  work, and "no reply" still needs an abort. Psel alone does not help.
- Combined with a port-side compare of the word read against a pattern
  (reusing the hunt's compare, like FlexIO match mode), the token check
  could become hardware. The thread would preload the expected token
  word (`want0`) and the replies, and the answer would no longer depend
  on the slot count. The cost would be psel's area plus the compare
  register and a new proof class.
- The gated segment instead keeps the decision in software and only
  moves the deadline: one gate term, proven in the existing ahead class.
  It is the smaller step, and it is general (any lend-ended receive with
  a timed reply: USB handshakes, a turnaround after a frame).

**Open for the owner / dsl-core.**
- How to express it: a core transfer plus a library function, a
  general hardware decision mechanism, or both.
- Whether to keep F17 (version 6).
- Whether the per-endpoint precompute belongs in the program or in a
  library pattern.
