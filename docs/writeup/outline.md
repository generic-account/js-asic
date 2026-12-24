# Write-up outline

The order follows the judging: flexibility first, then protocols shown,
architecture, how it was built and verified. The write-up itself is weighted
heavily, so each section opens with its claim and points to its evidence
(claims.md). Sections marked **[dep: ...]** depend on unfinished work.

0. **Abstract** (1 paragraph). The chip is an XMOS-style timed-port barrel
   with FlexPRET/Ubicom-style static slots. Its compiler derives every pin
   deadline from a protocol DSL and allocates the slots. Programs load over
   SPI. Three headline numbers: protocols shown, protocols written later
   from the standard alone (held-out), and area/timing.
   [dep: e2e on the RTL, held-out set 3, PnR]

1. **Problem.** A protocol emulator on 1.2 mm² of 130 nm, at 60 MHz, with
   20 free pins. Judged on protocols nobody planned for. Why neither a CPU
   with bit-banging (too slow, timing unanalysable) nor one fixed controller
   per protocol (no flexibility, no area) works.

2. **Design goals and rules.**
   - G1 flexibility: a new protocol is a program, not a respin.
   - G2 exact timing: pins land on stated cycles; the build rejects what
     cannot meet its deadlines.
   - G3 composition: several protocols at once, each checked alone.
   - G4 verifiable: one small spec per layer, each layer checked against the
     one below.
   - Rules: only what an instruction cannot react to in time goes into
     hardware; the frozen layers (ISA, port) stay small; general mechanisms,
     never per-protocol blocks.

3. **Architecture.**
   - 3.1 Overview block diagram (fig 1).
   - 3.2 Barrel engine: 8 threads, 4-stage F/D/X/W pipeline, latch register
     file, CRC step, waits and `~on` vectors.
   - 3.3 Slot table and issue rule: the 8-entry table, rule A (interlock),
     B (scoreboard) and C (B + forwarding); the separation table shared by
     the RTL, compiler and checker (fig 2).
   - 3.4 Timed ports: one per pin, the item interface, the timing contract
     (start at w+2, successor due by c−2), @T, readback and arbitration,
     Manchester, clocked_by, es/rsy, stamps, lanes (fig 3).
   - 3.5 Condition unit **[dep: planned, not in RTL]**: chip-wide watched
     conditions (edges, levels, held-for, filters, soft flags).
   - 3.6 Memory and host: 1024x32 program SRAM, 2P 1024x16 data SRAM, FIFO
     channels as rings, host SPI protocol and image.
   - 3.7 Design history: microcode engines → area gap (~2.3x) → barrel.
     What the pivot bought.

4. **The DSL.** Declarations, steps, lines (period, clocked, clocked_by,
   pulses), frames and items, transactions, processes and boards. One
   worked example (UART or SPI target) from source to slots and words.
   Positioning against Esterel/Lustre, XC, pioasm.

5. **Compiler and checker.**
   - 5.1 IR → ISA A lowering (frames to port items, timed steps to @T,
     machines to ON/OFF), the optimiser and outliner, the receive split and
     the early clock.
   - 5.2 The checker: deadlines derived from the line semantics (per-word
     due rule, decision rooms, our-clock pauses), the minimum slots per
     process, the chip fit (slots, threads, ports, words); "decision too
     fast" with suggested slots/speed.
   - 5.3 The one-sided bound: checker ≥ compiler on every instance (xcheck).
   - 5.4 What is a proof and what is a check here (be exact: the deadline
     rules are checked, not proven; known soundness holes).
   - 5.5 ISA A vs B: why 32-bit one-op words.

6. **Verification.** The chain (fig 4), each link with status.
   - 6.1 Reference interpreter and board tests against partners.
   - 6.2 Block proofs (SBY): tport against its reference model, scheduler,
     channels, host SPI, pin sharing.
   - 6.3 Per-instruction RTL vs ISA (riscv-formal style) **[dep: planned]**.
   - 6.4 Compiler: differential ISA check of lowered vs final code; per-
     program translation validation **[dep: planned]**.
   - 6.5 End-to-end: compiled image on the RTL chip over SPI against the
     interpreter's trace (`make rev`) **[dep: decoder for ISA A]**.
   - 6.6 Spec monitors with an adversarial line model (drift, glitches,
     collision) **[dep: planned]**.
   - 6.7 Gates vs RTL: gate-level sim, eqy **[dep: PnR]**.
   - 6.8 Independent oracles: sigrok decoders, cocotb bus models
     **[dep: planned]**.
   - 6.9 Bugs found, by layer (table).

7. **Protocols shown and top speeds.** Table per protocol: standard,
   speed asked/reached, slots, words, e2e status (fig 5). Combos.
   **[dep: e2e]**

8. **Held-out methodology and results.** Sealed sets; protocols written
   from the standard alone; gaps classified by layer and fixed only by
   general mechanisms (M1-M10, council); results reported as found
   (fig 6). Set 1 (13), set 2 (16), set 3 **[dep: planned, after freeze]**.

9. **Area, timing, layout.** Block areas, utilisation, longest paths per
   issue variant; floorplan with macros; PnR results **[dep: PnR]**.

10. **Related work.** Programmable I/O (XMOS, PIO, Propeller 2, PRU,
    FlexPRET/PTARM, Ubicom IP3K, FlexIO, eTPU/N2HET, CDC 6600 PPUs);
    languages (XC/XTA, Esterel/Lustre, Copilot/Ivory, Protocol Compiler);
    verification lineage (CLI stack, CompCert TV, riscv-formal, Narcissus/
    EverParse, UPPAAL protocol models). What is ours, worded modestly.

11. **Limitations.** Out of reach by design; known soundness holes;
    unmodelled hardware limits; what was not verified.

12. **How it was built.** Hardcaml as source of truth, the flow (`make
    rev`), the tools, use of AI agents (required by the rules)
    **[dep: owner to write the AI-use statement]**.

Appendices: A ISA A table; B port contract; C per-instance numbers;
D reproducing every number (commands).
