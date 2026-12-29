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

DSL comparator weakness: `Trace.compare` accepts any interval longer than
the gap tolerance. Because of that, a frame 1584 cycles early (D1) passed
the e2e. Long holds and gaps need an upper bound.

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
