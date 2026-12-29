# Differential fuzzing (round 4, branch fuzz-isa / fuzz-dsl)

Two fuzzers, variant C (BARREL_VARIANT=C).

- ISA level, `tools/fuzz/isa/fuzz_isa.ml` (`make fuzz-isa SEED=s N=n`,
  `REPRO=s` to shrink one, `-cases` for the directed repros,
  `tools/fuzz/isa/burst.sh` for GCE volume). It generates constraint-guided
  programs for 1-8 threads: ALU, LDI, LD/ST/LDX/STX, forward B/Bi/JMP,
  DBNZ loops, CALL/RET, WAIT (always/never/T/channel), ON/OFF, EVT, RDP,
  TIME, SETT/ADDT/AT, OUT (TX words, segments, RX words), IN (lsb/msb/raw,
  n and nr), DRV, PCFG/PCFGI (mode/a/b/x127), PSTAT, PABORT, PUSH/POP
  (blocking and nowait)/CHK, OUTC/INC, FAIL, undefined opcodes. Words get
  random don't-care bits, meaning bits that `Bisa.decode_a` ignores. The
  slot tables and channel kinds (thread-to-thread pipes and host-prefilled
  channels) are random. Each program runs on `Bchip` in Cyclesim, loaded
  over SPI. The reference executor is `Bisa.decode_a` plus
  `Barrel_check.alu`/`cc` (the ISA's data semantics) plus bisa.ml sections
  1-3 for the rest. The comparison covers per-thread status/code, the PC
  of a blocked thread, r0..r7, the data region, channel contents, and
  every command on the barrel→tport bus per port (`port_wr/op/f/wd`,
  masked where the value depends on timing).
- DSL level, `tools/fuzz/dsl/` (`make fuzz-dsl SEED=s N=n`;
  `tools/fuzz/dsl/repro/repro.exe [CASE]` replays each finding). It
  generates random in-language boards and runs them through the
  interpreter and through the compiled image on the RTL (the e2e harness).
  The shrinker works on the DSL program.

Volume: ISA about 2,500 programs, 2 GCE runs plus local runs. DSL about
220 RTL runs and 5,000 checker/compiler-only runs. GCE spend: ISA about
$0.20, DSL $0.01.

## Findings, ranked

### DSL level: compiler bugs (compile/barrel_lower.ml unless noted)

Found by the DSL fuzzer on 81a5132. Rechecked after merging dsl-v4 2a7e991 (repro.exe): `hold_after_send` and `crc_lsb_*` now PASS, so D1 is partly fixed and D3 is fixed upstream. `hold_between_sends` (D1's second shape) and D2, D4-D10 still reproduce. The minimal programs are in
tools/fuzz/dsl/repro/repro.ml, and each one is verified to reproduce.

| # | sev | what | repro (case) | root | fix |
|---|-----|------|--------------|------|-----|
| D1 | high | A `hold` after a `send` is timed from the send's OUT issue, not the frame's end. The interpreter raises o1 at cycle 1902; the RTL raises it at 321. `send; hold 30; send` goes out back to back. | `hold_after_send` | `Hold` (~5907) emits ADDT with no port wait. `Drive` has the `prev_send` x_wait (5895-5901). | Emit `Pcfg {p = sp; reg = 3; sub = Pm.x_wait}` before a Hold when `!prev_send` is set, as Drive does. |
| D2 | high | A receive whose first item is 1 bit, followed by more items, overruns and stalls (the port takes no item while a 1-bit keep word is in its last bit). | `rx_first_bit_alone` | rx_item hoisting (~2094; split_first ~5521) | Never queue an item behind a leading 1-bit keep word, or make the first word ≥ 2 bits. |
| D3 | high | `crc` on an Lsb_first line (outside chars) gives the wrong value: CRC-8 of 0xa5 sends 0x4e's pattern instead of 0x72, and a correct received CRC reads ok=0. This affects eth10 and usb_ls. | `crc_lsb_send`, `crc_lsb_init`, `crc_lsb_receive` | A BREV at 3539/3559 on an already reflected register. init and xor_out are not reflected (3505). | On lsb lines, load BREV_w(init), xor with BREV_w(xor_out), and drop the BREVs. |
| D4 | high | `chars` on an Msb_first line sends each character LSB first (0x12 goes out as 0x48). | `chars_msb_order` | `emit_char` (~2693-2709) ignores fr.lsb. | BREV8 the byte when `not fr.lsb`, and check the chars receive path too. |
| D5 | med | `field ~bits:n` (n < width) on an Msb line sends the low n bits, not the top n. | `field_bits_msb` | put_word_rt (~2752) | SHR by width-n before the OUT on MSB lines. |
| D6 | med | Constants inside a sent crc/parity are not fed in. | `crc_over_constant`, `parity_over_constant` | put_const (2762) only pends the bits. The width-1 branch (3484) runs before flush_pending. | flush_pending first, and feed constants through crc_value_feed. |
| D7 | med | NRZI is ignored under `chars`. | `chars_nrzi` | emit_char bypasses nrzi_tx (2066). | nrzi_tx the character word, or have the checker refuse chars on Nrzi lines. |
| D8 | med | A negated edge in a watched condition (`wait (~: rises i1)`) hangs or times out. This is in dsl/src/cond_net.ml. | `negated_edge`, `negated_edge_timeout` | `has_edge` (295) counts edges under `~:`, so Fired is picked. | Count only edges in positive position. |
| D9 | med | NRZI after a 1-bit word continues from a stale level (variant C). The root is not pinned. It passes under `E2E_DETAILS=1`, which also suggests that that flag changes global compile state (a harness hazard). | `nrzi_after_1bit` | ? (related to D2?) | - |
| D10 | low | In-language programs are refused late. `wait ~timeout (has_data q \|: is i1 high)` passes the checker but the compiler refuses it ("a WAIT has 2 sources"). `~: has_data` gets a misleading message. About 0.4% of accepted programs fail at the image with "slots > 8". | `wait_channel_or_pin`, `stuffed_after_parity` | checker/compiler disagree | The checker should refuse them, or the compiler should fit them. |

#### Status after r4-fuzzfix

All of D1, D2 and D4-D10 are fixed, each in the compiler
(compile/barrel_lower.ml unless noted), with the checker's cost model
(dsl/src/barrel_model.ml) counting the ops each fix adds. Each repro is a
regression test in dsl/interp/test/t_fuzz.ml. Those tests run on the
interpreter against hand-worked values (`@dsl/runtest`) and on the RTL
(the e2e, `make rev`). `tools/fuzz/dsl/repro/repro.exe` passes every
case, and the two refusals now come from the checker.

| # | fix | test | why TV and xcheck missed it |
|---|-----|------|-----------------------------|
| D1 | Every hold right after a send on a constant-period line waits for the port's idle (the send's release, which is where the interpreter's timed_begin starts it). It then holds n less `hold_release_lag` (8: the cycles from the idle to the timer, measured on the RTL). The old rest was n - (p - a), and a hold under p - a was not waited for at all. The junction model gets the ADDT's value as the wait and the whole hold as the due (`Gdue`, barrel_time). RTL: exact at holds of 30 and 60, +1/+2 at 49/50. | `flag_fuzz_hold` (strict) | Timing. TV proves order and content only. xcheck compares two cost models and never runs the code. |
| D2 | A repeating 1-bit RX item never has another item queued behind it: tport holds txr = 0 while a keep word is in its last bit, which for a 1-bit word is always. When a wider read follows, that item becomes a single word, and the next item goes right after the 1-bit IN (rx_item). | `fuzz_rx1` | TV's port model accepts an item behind a repeating word ("once when an item follows it") and does not have tport's last-bit rule. No board has a 1-bit first read on a period line. xcheck does not run code. |
| D4 | `emit_char` BREV8s the byte on Msb_first lines, and the chars receive BREV8s each read byte back to line order. | `fuzz_chars_msb` | TV proves only the boards in dsl/examples and dsl/fanout, and none uses chars on an Msb_first line. |
| D5 | put_word_rt shifts the word down by n - c on Msb_first lines. | `fuzz_bits_msb` | No board has a partial `~bits` field on an Msb_first line (TV's set). |
| D6 | Constants inside a crc or parity stay pending, and flush_pending feeds them a word at a time (adjacent constants are one word: LDI, the feed, OUT). A region's start flushes the bits before it, and its end flushes its own before it drops the CRC | `fuzz_crc_const` | No board has a constant inside a crc or parity. |
| D7 | `emit_char` NRZI-codes the whole character (nrzi_tx, LSB first). The receive decodes it (nrzi_rx). | `fuzz_chars_nrzi` | No board has chars on an Nrzi line. |
| D9 | Root cause: put_word_rt (a field with `~bits`) neither coded its word nor moved the NRZI level, so the next word started from a stale level. It now codes the word and takes the level from its c-th bit (`nrzi_tx ~last`). The E2E_DETAILS observation was not rechecked (details runs after the image is built and changes nothing in it). | `fuzz_nrzi_bits` | The NRZI boards (usb_ls, dshot) have no `~bits` field. |
| D8 | `Cond_net.pulse`: a condition with an edge that is not a pulse (`~: rises i`, `rises i \|: is j high`) can hold as its wait starts, and the fired bit (a rise of the entry's out) never sets then. The wait now reads the entry's level first (EVT, BNEI to its exit; `Cond_net.level_first`, which barrel_model also uses). A machine's `~on` uses `pulse` where it used `has_edge`. | `fuzz_neg_edge` | TV assumes that a WAIT on a fired source is "the condition that entry stands for, by name". The fired-versus-level difference (a sticky rise) is assumed away. |
| D10 | `Cond_net.check_wait` holds the WAIT-sources limit (2, with one taken by a timer) in one place, and both the compiler and the checker call it. The checker also takes the compiler's own slot count when one is linked (`Proto.Barrel.compiled_slots`, registered by compile/barrel.ml, the same pattern as compiled_words): an instance the image would refuse with "slots > 8" is refused at the checker. The `~: has_data` message now names `~:`. proto.ml listed b_issues twice; it now lists them once. | `fuzz_refused`, repro `stuffed_after_parity` | xcheck checks "the compiler rejects, so the checker rejects" only on the existing boards, and none has these shapes. |

The TT demo board (r4-ttcontent, docs/flow.md section 4) had a related
bug. The SPI target lost the data byte's first bit when it shared slots.
On Command -> Write the code read the command's last 5 bits, then did
PABORT and a fresh 8-bit item. The PABORT dropped the data word, which had
already started, and the new item waited for the next SCK edge. Nothing
bounded that gap, for two reasons:
- the command receive and the send that continues its grid share one
  xfer, whose x_port is the send's (miso), so the Write receive (on the
  mosi port) got no junction from it;
- barrel_time's armed junction treats a re-arm as a start from idle.

The fix is in the lowering (Goto into a self-armed state, on their
clock). The state's item is queued behind the running word, before the
word's last IN, and the word is not aborted. The port switches size at
the word's end, as rx_item's hoisting does. With the fix, test `tt_spi`
(the 3-thread board at an SCK period of 20) passes on the RTL. The
junction model's port filter (one port per xfer) is still a gap.

DSL comparator weakness: `Trace.compare` accepts any interval longer than
the gap tolerance. Because of that, a frame 1584 cycles early (D1) passed
the e2e. Long holds and gaps need an upper bound.
Not changed here: r4-e2e-start reworked trace.ml (it is now in dsl-v4).
The strict `flag_` tests compare every interval, so `flag_fuzz_hold` pins D1.

`~else_` blocks were timing cuts. The lowering (else_label) cleared the
junction, so the time from an `~else_` to the next transfer on its port
was never checked: a goto out of the block, or a transfer in it. Each
`~else_` now adds a junction edge from the transfer it leaves to the
block's label, so a shared block gets every source (resolve_junctions).
The checker's model does the same in its handler, with the machine's
states, so the block's gotos join them. One flag in Barrel_model turns
it off for both: `JS_BARREL_ELSE_JUNCTION=0`. `JS_BARREL_RX1_SINGLE`
(D2) also lives there now, and the model times D2's item after the
1-bit word's IN, as the lowering places it.

What the else junction flags (jsc -v, xcheck):

| board / instance | before | after | the path |
|---|---|---|---|
| usb_ls / usb_device | 8 | >8 | Data's stuffing `~else_` goes to Data_end, then Setup/Out, then `respond`. That is 2 bit times of hold, then the send, timed from the receive's end: 26-30 ops and hold 80, 90 cycles late at 8 slots. On that path good = 0, so Setup/Out go to Idle and the send is not reachable; the check is path-insensitive. The board was already an image SKIP (program > 1024 words). |
| hdlc / hdlc_receiver, transfer 1 | 1 | >8 | Zero insertion's `~else_` goes to Closing, whose receive goes on in the same bit stream (their clock). This is real. The instance was already >8. |
| hdlc / hdlc_transmitter, transfer 2 | 1 | 2 | The stream's `~else_` goes to Aborting. The instance was already >8. |
| ps2 / keyboard_device, transfers 1-2 | | >8 | The instance was already >8. |
| probe_and_can / can_node, transfer 5 | 1 | 2 | The instance was already >8 and was an image SKIP. |

No e2e result changes. The minimized forms of the 7 fuzz mismatches
left after the fixes have no `~else_`, so none of them comes from this
gap.

Gate on 4f744de (dsl-v4 5462b7e merged; GCE c2d-standard-8, base =
origin/dsl-v4 5462b7e):

- build, `@hw/test`, `@compile/test` and `@dsl/runtest` pass. `@xcheck`
  passes: all 49 instances are bounded. It had 12 broken bounds before
  the model followed the else junction and D2.
- e2e (`make rev STEPS=e2e`): 89 pass, 63 fail, 20 skip, against base's
  78 pass, 67 fail, 16 skip. No case that passes at base is lost. The
  11 new passes are the t_fuzz tests and `tt_spi`.
- sd and sd_errors go from FAIL to SKIP (image: sd_host slots > 8).
  D2's item after the start bit's IN is due 9 cycles before it can be
  queued on the response's 6-bit index word. At base, sd_errors showed
  the D2 symptom (port overrun on uio0).
- fuzz-dsl SEED=1 N=200: 109 pass, 6 mismatch, 79 refused by the
  checker, 6 crash ("no FIFO inq", a harness gap). The 6 mismatches
  (s1_62, 64, 99, 108, 147, 173) are new findings, not in D1-D10, and
  not investigated here.
- make prove (local, prlimit 3 GB): 55/55 spec obligations proved. TV:
  30 PROVED, 0 REFUTED, 2 STUB, 10 TIMEOUT, 3 XFAIL, 3 UNKNOWN. The
  UNKNOWNs are hdlc_transmitter, can_node and usb_device: TV runs out of
  memory ("allocation failure during minor GC", also at 6 GB), which
  makes `make prove` exit 2.

#### r4-fuzz2: the SEED=1 findings

The 6 crashes were in the interpreter, not the harness. `make_engine`
made a FIFO only for a channel that a step pops or pushes. A channel that
is only tested (`has_data inq`) and filled by the host had none, so the
host push raised `Invalid_argument("no FIFO inq")`. The interpreter now
makes one for every channel in a `has_data` / `has_room`
(dsl/interp/interp.ml). The shrinker drifted to other bugs: s1_62 shrank
to a 0-cycle drive pulse. It now keeps the divergence's place and kind
(count, time or other; tools/fuzz/dsl/lib/runner.ml).

| # | what | root and fix | test | why TV and xcheck missed it |
|---|------|--------------|------|-----------------------------|
| s1_99 | Nrzi: a send that continues another's grid (`send a; send b`, 1-bit field) started from the idle level, not the last bit's. | The level register was reloaded (LDI idle) at each transfer. Each Nrzi port now has a page word: a transfer that continues a grid loads it, and every Nrzi transfer stores it at its end (barrel_lower `nrzi_word`). The model counts the ST. | `fuzz_nrzi_grid` | TV proves order and content, but the level is a register the spec layer does not track across transfers. The Nrzi boards (usb_ls, dshot) start each frame from idle. xcheck does not run code. |
| s1_64 | Nrzi with stuffing: the last partial word went out uncoded, and the stuffing subroutine's temps overwrote the level, src, run and last registers. | flush_soft_partial codes the n bits below the sentinel (15 ops). The soft tx/rx subroutines take their frame's registers out of the free list while they are generated (`reserving`). The model counts the 15 ops. | `fuzz_nrzi_stuffed` | No board has stuffing on an Nrzi line (usb_ls stuffs in its own code). The subroutines are generated late (pending_subs), after the frame's registers are freed, and TV treats the subroutine as its spec, not the caller's registers. |
| s1_108 | A receive whose repeating RX word was left running (its frame ended without a stop) overran its port during a long send on another port. | A fresh transfer stops every open receive on another port that no state has armed (`stop_rx`). The model adds the op. | `fuzz_rx_stop` | TV checks one transfer at a time. The overrun is a port fault in time (the D2 class: tport takes no item behind a repeating keep word). |
| s1_173 | `hold n` after a send on our clock (`clk o2`) was timed from the OUT, not from the release (D1 on a Tours port). | The hold-tail rule now covers our-clock sends on a real port (x_mode Tours, the min of n and hold_release_lag). | `flag_fuzz_clocked_hold` (strict) | Timing, as D1. The original program is now refused by the checker (slots > 8). |
| dshot_bidir | The telemetry word read 0x2000 (Bad_code) on the RTL, 0x4fa wanted. | The resync Nrzi receive after `wait (falls esc) ~timeout ~else_` set up its port after the wait. At 1-2 slots the grid began more than 40 cycles after the fall, and the RTL sampled the wrong bits. The r3-b2 wake budget (the port configured before an edge wait that a receive follows) now also covers waits with a timeout, a resync receive (Rm.resync_seg) and inout pins. Both the lowering and the model use it, so the checker asks 2 slots. It passed at 8 slots (JS_BARREL_SPARE) and failed at 0, which pins the cause. | e2e `dshot_bidir` | No timing proof. TV proves the receive's content against the spec's bit grid, not where the grid starts. |
| dali_long | The monitor's 1-bit software hunt left its repeating RX word running, and the stream's next item (8 bits) was queued behind it. The port overran. | After any software hunt (not only on our clock), the stream reads bit by bit (`fr.bitwise`, port_in) and queues no item of another size. | e2e `dali_long` (1.75M cycles, long_tests) | The D2 class again. TV's port model accepts an item behind a repeating word. |

Open (no fix; owner decisions):

- s1_147 and s1_99's second shape: the latency of a fresh transfer right
  after a wait. `send a; wait ~timeout:1 (is io low); send d` (Nrzi) puts
  the second send's first bit 25 cycles late. A stuffed send right after
  a wait is about 700 cycles late, because the first word runs every bit
  through the stuffing subroutine before the first OUT. Nothing bounds
  the work between a wait and its transfer's first OUT: barrel_time's
  junctions start at the previous transfer, and the checker's slot count
  does not cover this lead. The options are a checker bound (refuse it,
  or count it in slots) or hoisting the setup before the wait (as the
  wake budget does for receives). A hoist of the timeout-wait setup was
  tried and did not help: the ops land after the x_wait and ADDT. Repros:
  `s99_nrzi_after_timeout`, `s147_stuffed_after_wait`. The original
  s1_64 (after its two fixes) is this class too: its second send
  (stuffed, Nrzi, period 240) comes after a wait and a machine, and the
  RTL's uo0 underruns at cycle 6069. Its shrink ran out of memory, but
  `s64_stuffed_after_hold` (a hold of 20, then the same send) puts the
  first change 1216 cycles late, and the same send alone passes.
- s1_62: a stuffed Manchester send and then a drive. The RTL's trace is
  shifted by about 270 cycles from the start. barrel_image's ready_cycles
  walk takes every loop path up to max_walk (256 ops), so it declares the
  thread ready at 525 while the first item goes at about 270. The e2e
  aligns on that estimate. This is a harness and estimate gap, not a
  wrong wire.
- dshot_bidir's Bad_crc and Bad_code sub-runs: the host values match
  now, but the last frame comes about 400 cycles late (uio1 #124, near
  cycle 31900). That is the known gap between transfers at slots > 8. It
  failed at base too.

Gate on a0fdb76 (GCE c2d-standard-8, base = origin/dsl-v4 eecbe23): build,
`@hw/test` (A/B/C), `@compile/test` and `@dsl/runtest` pass. `@xcheck`
(A/B/C) passes: all 49 instances are bounded. e2e (`make rev STEPS=e2e`):
97 pass, 61 fail, 21 skip, against base's 90 pass, 64 fail, 20 skip. No
case that passes at base is lost. The new passes are the 5 t_fuzz
tests, dali_long and dshot_bidir's Good run. usb_ls goes from FAIL to
SKIP: its image is 1167 words, over 1024.

#### r4-fuzz2: seeds 11 and 12 (GCE, N=300, on a0fdb76)

Seed 11: 300 programs, 169 pass, 11 mismatch, 120 refused by the
checker, 0 crash. Seed 12 stopped after 235 programs (11 mismatches up to
there): the VM's memory peaked at 31 GB. The fuzzer's memory grows while
it shrinks (a local shrink of s1_64 also died with "allocation failure
during minor GC" at 3 GB). Not triaged further. Minimal forms, by class
(the shrunk programs and traces are in the burst run 36ebf339's outputs):

| class | cases | minimal shape | divergence |
|---|---|---|---|
| F1 skip on Manchester | s11_140, s12_74 | `send l0 [skip 8'h1; field d]`, Manchester | The RTL sends 1 change and then nothing. Content is wrong. |
| F2 hunt, then a short read | s12_70, s11_213, s12_47 | `receive ~hunt:4'h1 l1 [field ~bits:3 rd]`: rd reads f, want e. `receive ~hunt:4'hb l1 [field rf]` on an idle line: ui0 overruns at cycle 29 (the D2 class after a hunt). | content / port fault |
| F3 stream, then a 1-bit field (receive) | s11_224 | `receive l1 [stream rin ~words:1; field rg]` | rg reads 1, want 0 |
| F4 `~on has_data` machine | s11_270 | `machine ~on:[has_data inq, S0] S0 (S0 -> push out 0)`, host pushes 8 | The RTL pushes nothing. |
| F5 monitored send with a 1-bit crc | s12_92 | `hold 1; send l3 [monitored ~else_ [crc ~width:1 [field q]; reserved 2'b0; skip 8'h3]]` (open drain) | The RTL drives nothing. |
| F6 skip after a drive (open drain) | s12_223 | `drive io low; send l3 [skip 8'h2]` | The RTL releases at 12, want 33 (the skip is not timed). |
| F7 a drive after a stuffed `~bits` field, Nrzi | s11_193 | `send l0 [stuffed ~after:3 [field ~bits:6 a]]; drive o1 high; hold 1` | o1 rises 283 cycles early (before the send ends) |
| F8 end-of-instance pin | s11_19, s11_208, s12_26 | `drive o1 high` as the whole program | The interpreter shows no change and the RTL drives at 1. The originals: the interpreter's pin goes back at the end (o1 at 94, io z at 171/486) and the RTL's stays. Interpreter or comparator rule to settle. |
| F9 wait ~timeout:1 race | s11_99 | `wait ~timeout:1 ~else_:[send ...] (is io high)` (io pulled up) | The RTL takes the timeout. The interpreter sees the condition hold at once. |
| F10 start alignment (harness) | s11_128, s11_243, s12_89, s12_112, s12_201 | `hold 1; send ...` (Nrzi or stuffed) | The trace is shifted by 259-273 from the start: s1_62's ready_cycles over-estimate. |
| F11 between-transfer latency | s11_295, s12_190, s12_235 | `wait ~timeout:1; send; ...; drive io low`; `send [crc]; machine ~on (drive o1)` | 65-170 cycles late after a send, past the 64-cycle first-change bound (the s1_147 class: no bound on the lead after a transfer or wait). |

F1-F7 are compiler bugs (content or a fault on the wire), and none is
fixed here. F8 and F9 need a semantic ruling (interpreter versus RTL at
the edges of time). F10 and F11 are the open items above.

### ISA level

| # | sev | what | minimal repro | root | fix |
|---|-----|------|---------------|------|-----|
| I1 | bug (ref model) | ADDC/SUBC Z: bisa.ml section 3 and the RTL (bdecode `z_chain = carry`) chain Z through ADDC, SUBC and CMPC. `Barrel_check.alu` and `verif/tv/isa_sem.ml` chained it only for CMPC. A 32-bit `SUB; SUBC; BZ` (the compiler emits these: barrel_lower 657, 770, 928) therefore meant one thing on the chip and another in the TV's semantics. Shrunk seeds 1061 (`ADDC r1; ADDC r6; SEL r3`: ref r3 8000, rtl 00ff) and 1791 (`SUBC; SUBC; BZ` skipped a PUSH in the ref only). | case "ADDC / SUBC chain Z" | compile/barrel_check.ml, verif/tv/isa_sem.ml | **Fixed upstream:** dsl-v4's hw/src/bisa_sem.ml (r4-single) now defines ADDC/SUBC/CMPC chaining once for Barrel_check and TV. This branch's own two-line fix (before that landed; `make prove` 31/31 with it) was dropped in the merge. The fuzzer still checks it (case "ADDC / SUBC chain Z"). |
| I2 | weakness (decode ≠ spec) | INC with aux bit 1 (nr) set: the RTL takes the alignment length from rs. `Bisa.decode_a` (the spec's decoder) ignores nr on INC, because INC has fixed n. Example: `OUT p15 keep n=5; INC ch0, p15, 5` with nr and rs=r6=0xF pushes 0x7c00 instead of 0x1f. The encoder never sets the bit, so compiled code is unaffected. Hand-written or corrupted words execute differently from the spec. Seeds 1287, 1731, 2036, 2093. | case "INC with aux nr set" | hw/src/bdecode.ml 266/302: `is_in` includes INC, and `nr = abit a_nr` is not gated. | **Fixed upstream** while this ran: dsl-v4's bdecode.ml:307 gates `nr` to OUT/IN (5876fb2, from the per-instruction proofs). The case passes after the merge. |
| I3 | weakness | The host's PC readback (0x3012/3) of a thread blocked in X under B/C with ≥ 2 slots is the next op's PC (blocked+1), not the blocked op's. With 1 slot it is the blocked op's. Only debug reads it, but "the PC" of a hung thread is then off by one. | cases "blocked: …, 8 slots" | barrel.ml 794: pc_t takes next_d when D accepts the following fetch. | Document it, or read back the X op's PC for a blocked thread. After the merge (Hostmap, variant C only) the directed 8-slot cases read the blocked op's PC, so it is not reproduced on 2a7e991; the comparator still accepts +1. |
| I4 | doc | The bchip.ml header said `prog_sram 2048x32, 2048 instructions`. The macro is 1024x32 (`Barrel.prog_abits = 10`). | - | hw/src/bchip.ml:7 | **Fixed** (comment). |

Clean, in about 2,500 random programs: ALU, flags, branches, CALL/RET,
DBNZ, ~on (always/never) and OFF, WAIT, data SRAM, LDX/STX, channels
(blocking, nowait, CHK, OUTC, INC without nr), the port bus words and
flags for OUT/AT/DRV/PCFG/PSTAT/PABORT, IN alignment, FAIL codes, and
undefined opcodes (FAIL 255). This held under random slot tables (1-8
slots per thread) and random don't-care bits. No B/C hazard bug showed
up, but the generator cannot separate a hazard bug from a correct stall
(see the gaps below).

Harness defects found and fixed while building the ISA fuzzer, each with
a symptom that looked like an RTL bug:
- A generator closure drew a JMP target at each assemble, so the
  reference and the RTL ran different programs. `check` now assembles
  once.
- The program layout assumed 2048 words (threads t and t+4 aliased).
- r7 was marked known after a TST/CMP with rd field 7.
- The end-of-run channel drain popped words while threads still ran,
  which unblocked a PUSH. Threads are now stopped first.
- INS reads rd, so r7 stays unknown under it.
- IN/INC's P is the port's event flag. An RX word without `last` sets
  `under` (timing), so P after IN is now unknown.

Last GCE run (1,200 programs, harness as of the INS fix): 17 mismatches,
all on r7. Every one is explained by the last two harness fixes; the 16
rerun locally after them pass.

## Gaps (not generated or not compared)

- ISA: CRC (Barrel_check hashes it; there is no reference), the cond unit
  (pseudo-ports 24-31, CIN, soft flags), rep/mon/arb words, TX words
  with keep (readback), lanes/manch/ck/stamp modes, ~on and WAIT on
  timing-dependent sources, and channel pairs with several
  producers/consumers. Timing is not checked: AT delays, cycle-exactness,
  and a slot count's issue rate are masked out. Results that depend on
  timing (TIME, PSTAT, RDP of a TX pin, IN raw) go only to r7, and r7 is
  not compared after them. The RX pins are constant, so IN/INC data is
  all-0 or all-1 words (a msb/lsb mix-up of mixed bits would not show).
- DSL: lanes, pulses, arbitration, by_receiver, ~within, stream
  ~until/~count, ~elapsed, run-time lengths, several transactions per
  process, external-clock targets with t_hold, Manchester/NRZI receives,
  and frame buffers.
- Speed: Cyclesim of bchip runs about 3-5k cycles/s, and SPI loading
  dominates. That is about 20 s per ISA program, and a shrink takes
  10-30 min.

#### r4-fuzz3: seeds 11/12 fixed, the lead after a step, usb_ls words

The fuzzer's memory: `e2e/rtl.ml` kept every chip in a list of (chip,
number) pairs (the host's half-word keys, `uid`), so each chip's
simulator lived to the end of the process. A shrink makes a chip per
try: about 19 MB a run, 2.8 GB for one 150-try shrink, and 31 GB on the
8-process GCE run of seed 12. The number is now a field of the chip. Live
heap over 10 shrink runs: 21 -> 188 MB before, 3 -> 5 MB after. The
runner also drains no FIFO that the build dropped (s12_186's crash: a
channel named only in an unreachable state).

| # | fix | test | why TV and xcheck missed it |
|---|-----|------|-----------------------------|
| F1 | A skip in a Manchester send was a released word, and tport takes a released word in manch mode for a Manchester RX word (`mrx`), which waits for the line's edges, so the thread hung. The skip now goes out as released segments at the idle level, each at most phase_max ticks (`Rm.skip_chunks`, shared by the model and the lowering; 2 ops a chunk, as the word was). A run-time bit time is refused by both. | `fuzz_manch_skip`, repro `f1_manchester_skip` | TV's port model has no manch RX/TX distinction for a word that is not driven. No board skips on a Manchester line. xcheck runs no code. |
| F2 | (a) A receive's constant `~bits` under the width was ignored by the lowering and the model (the whole width was read). (b) A software hunt pass was timed as its IN only. (c) The hunt register started at 0 (a false early match). (d) On our clock a pass queued 2 clocks. Fix: covered-bit reads (`Rm.rx_bits_cover`, `rx_parts_lo`), the whole pass traced with BEQI (`Rm.shunt_bi`), the start value `Rm.shunt_init`, the ahead clock before the loop. The model counts the covered words and the pass's ops, so a hunt under 18 cycles a bit is refused (s12_47, s11_213). | `fuzz_rx_bits`; repro `f2_*` | No TV board has a constant `~bits` receive, and the model shared the lowering's omission. TV's shunt_at takes the hunt loop as the IR's Hunt and ignores the register's start. |
| F3 | An item queued after a repeating word's last IN lands a word late: the next read's item could not hoist before a stream's INC (rx_item knew only In, an unused label blocked it, and a counted loop's last INC is inside the loop). Fix: `port_read` (In and Inc), the label placed only when used, constant receive streams of n > 2 peeled (`Rm.stream_peel`). | `fuzz_stream_bit`; repro `f3_*` | The D2 class: TV's port model accepts an item behind a repeating word. No board has the shape. |
| F4 | An `~on` that holds as its machine starts: the interpreter ran the start state's first step when it was untimed (a run's step ends before a cut), then the cut, then the state again (two pushes); the RTL's ON jumps at the next fetch (one). proto.mli says such an entry acts at once, so the interpreter now cuts before the first step (`exec_machine`). @dsl/runtest is unchanged by it. | `fuzz_on_start`, repro `f4_on_has_data` | The reference was wrong at a time edge. TV takes the handler as the spec's. Open: a channel `~on` (`has_data`) fires once on the RTL (a level source, not re-armed), the reference on each rise. |
| F5, F6, F11 | The lead after a wait, hold or drive (the s1_147 class). One rule, `Barrel_model.lead_budget`: a send's first item within 3 bit times of the step's end, at least 64 cycles. The checker uses it (`head ~to_delay`) and so does the compiler (`wake_late`, which also counts a fix_lead start delay), through r3-b2's wake budget. The lowering hoists the send's setup and its first item's work before the step (`hoist_lead`), and a wait with a timeout before a send takes the D1 hold tail. A send that cannot fit is refused, and the refusal names the compiler's reason (`Proto.Barrel.compiled_why`). Results: `f11_drive_after_send_wait` and `f5_readback_lag` PASS; s99_nrzi_after_timeout, s147_stuffed_after_wait and s64_stuffed_after_hold are refused by the checker; `f6_drive_then_send` goes from 11 to 5 cycles late; `f11_machine_after_crc_send` stays open (an `~on` machine arms when the send's last item is queued, before the interpreter's end of the transfer, the last read). usb_device's "slots alone" goes from 4 to 8 (its handshake sends after a wait). | `flag_fuzz_wait_lead`, `fuzz_lead_refused`; repro `f11_*`, `f5_*`, `f6_drive_then_send` | No bound existed on the work between a step's end and the send's first OUT. TV checks meaning, not time. xcheck compares two estimates, and both left the lead out. |
| F6 (rest) | `drive io low; send [skip 2]`: the interpreter's skip keeps the prior drive's level (it releases only the bits its own transfer drove), and its release at 33 is the end-of-transaction rest (F8's rule). The RTL releases at once. This needs a ruling, see held-out set 4 below. | repro `f6_skip_keeps_drive`, `f6_rest_control` | No board drives a pin before a skip. |
| F7 | Not a wire bug: F10. The frame and o1 are right relative to each other. `ready_cycles` walks the stuffing loop to max_walk and puts ready about 290 cycles after the first OUT. | repro `f7_drive_after_stuffed_bits` (open) | Harness alignment. |
| usb_ls words | r4-fuzz2's 15-op Nrzi partial-flush coding was inlined at each of usb_device's 10 stuffed sends: 1002 -> 1167 words, over 1024. The partial flush of an Nrzi stuffed send is now one subroutine (`nrzi_partial_sub`): a CALL per site, the same ops, RET after soft_init. The model counts the CALL, the path ops, soft_init and RET, and the body once. usb_ls is 972 words, and its e2e runs again: it FAILs on timing, the ACK about 890 cycles late, as at eecbe23. | the Nrzi t_fuzz tests (RTL PASS) | Barrel_outline does not share timed ops, the copies differed in their temps, and they held a loop. xcheck does not compare against the SRAM. |

Correction to the s1_64 row: usb_device does have stuffing on Nrzi lines (10 stuffed-send partial flushes).

#### r4-fuzz3: seeds 13 and 14 (GCE, N=300 each, on d41c234), and work in progress

Seed 13: 153 pass, 11 mismatch, 136 refused by the checker, 0 crash.
Seed 14: 155 pass, 12 mismatch, 133 refused, 0 crash. The fuzzer's peak
memory was 1.6 GB, against 31 GB on seeds 11/12. The shrunk programs are in
burst run ae2aa97a's outputs. By class:

| class | cases | state (branch) |
|---|---|---|
| G1: a crc or parity over a sent `field ~bits:n` (a constant count took the run-time path, which fed the CRC the whole word and a parity nothing) | s13_113, s13_291, s13_68, s14_272, s14_286 | fixed, tests pass on interp and RTL, gate not run (r4-fuzz3-g1 d707abe) |
| G5: a mux whose selector reaches past its list (the table's LDX read the next word; Hardcaml gives the last case) | s13_55 | fixed, same branch |
| G6: a receive's stuffed region, then a wider field (D2 class: port overrun) | s14_116 | fixed, same branch |
| G7: a port hunt right after a wait for its pin's edge: start unbounded | s14_285 | fix written, not run (same branch) |
| F9: `wait ~timeout:1 ~else_` whose condition holds as it starts: the RTL takes the timeout | s13_174, s14_280, s13_8, s13_24 (s11_99) | not started |
| F8 rest at a transaction's end | s14_83, s14_193 (F9 class in fact), s13_261 (a WAIT on `g \|: is i1 high` never fires on i1: open) | partial (r4-fuzz3-c3a feea50f) |
| the lead between transfers (C1) | s13_132, s14_297, s13_187 (now refused); s14_227 (across a goto), s14_249 (through a branch): open | partial (r4-fuzz3-c1 46e9d08) |
| an `~on` machine armed while the frame before it is still queued (its PABORT cuts the frame; the reference starts the machine at the last read) | s14_291, f11_machine_after_crc_send | open |
| a frame whose last item is a skip ends at its read point in the reference; the RTL waits for the port's idle | s14_115 | open (semantic) |
| Manchester loop: hold 3 after a pop, 4 cycles short | s13_86 | not triaged |

Work in progress, held-out set 4 (docs/studies/heldout-4.md): every
branch is off r4-fuzz3 d41c234 and pushed. None has run the gate
(@compile/test, @xcheck, @dsl/runtest, e2e), so none is merged here.

- r4-fuzz3-c1 46e9d08 (C1, queue ahead). A run of waits, holds, drives
  and assignments before a fresh send is one step for the lead
  (`lead_run`, the model's `lead_pre`). A drive that the send's first bit
  overrides is dropped (`drive_superseded`; f6_drive_then_send passes).
  Machine states are armed ahead. Junctions get receive read slack. Pinned
  run-time lengths come from machine-stable vars. A state's opening hold
  after a send is timed from that send's release. POCSAG and ISO 7816 go
  to 1 slot. PECI: transfers 1-3 go to 1 slot, 4-5 stay >8. Not yet
  re-measured: the jsc table after the last two changes. Next: s14_249
  (through a branch), s14_227 (across a goto), t_fuzz tests.
- r4-fuzz3-c3a feea50f (C3 rest/levels). The ruling: pins rest at every
  transaction end and at `fail` (a line's tx at its idle, any other output
  low; proto.mli Pins), so the reference is right for F8. A skip releases
  tx ("neither side drives"), so the interpreter was wrong for F6 and is
  fixed. Compiler changes:
  - `Rm.rest_sets` adds DRVs at FAIL and DONE (PSX passes);
  - outputs boot driven low (HART's cycle 0);
  - drives that the reference undoes in the cycle they land are dropped;
  - `chars` on a pulses line goes bit by bit through the symbols (IrDA TX passes);
  - x10's long constant loop runs its first block once.
  
  Words: i2c_node +14 (shared FAIL rest set), jtag -10. Open: fuzz_long_const's first change is 97 cycles late; HART's demod and receive share one port; s13_261.
- r4-fuzz3-c3b f01d826 (C3 timers). HX711 passes (a drive of a
  clock-out clock pin, `Rm.co_driven_clocks`; the cause was not the host
  stop). LTC passes (`~elapsed` across a forever loop, `Rm.el_loop`).
  LocoNet is partial (`Rm.tick_guess` seeds the pre-run tick select; the
  real bench is still 12479 cycles late, and a transaction started after go
  has no pre-run: owner decision). F9 not started.
- r4-fuzz3-g1 d707abe: G1, G5, G6 done, G7 written (above).

Carries over to a new core: both fuzzers as they are (tools/fuzz/isa,
tools/fuzz/dsl and its repro cases, which are semantic programs with the
reference's expectations). The t_fuzz tests (interpreter values). The
semantic rulings: F4 (an `~on` true at the start acts before the first
step), F8/F6 (rest at end and fail; a skip releases), G5 (mux past its
list = the last case). The classes any lowering must handle: a released
word on a Manchester port (F1), an item behind a repeating 1-bit word
(D2, F3, G6), the lead after a step (C1/F11) with one shared bound, CRCs
over partial fields (G1, D6), Nrzi level across transfers (s1_99).

Gate on 9111f60 (r4-fuzz3 with origin/dsl-v4 f89b719 merged; GCE
c2d-standard-8, base = f89b719):
- build, `@hw/test` (A/B/C), `@xcheck` (A/B/C), `@compile/test` and
  `@dsl/runtest` all pass.
- e2e (`make rev STEPS="image e2e"`): 104 pass, 62 fail, 20 skip, against
  base's 97 pass, 61 fail, 21 skip. No case that passes at base is lost.
  The new passes are the t_fuzz tests. usb_ls goes from SKIP to FAIL: its
  image fits now (972 words), and it fails on timing.
- `fuzz_lead_refused` shows as CRASH in e2e.txt. Its checks pass, but it
  builds no chip, so the harness prints no result line.
- make prove: rc 0. The spec layer proves 55/55. TV: 32 PROVED, 10 STUB,
  4 XFAIL, 2 MEMORY (biss encoder_master, hdlc receiver, out of memory on
  the 32 GB VM).
