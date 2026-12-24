# Figures to produce

Each figure has a source of truth, so it can be regenerated when the numbers
change. Prefer generated figures (a script over `_build/rev/` or a tool's
output) to hand-drawn ones. TT datasheet images must be under 512 kB each and
1 MB in all.

| # | figure | section | kind | data it needs | source | status |
|---|---|---|---|---|---|---|
| F1 | Chip block diagram: host SPI, reg bus, both SRAMs, barrel F/D/X/W, slot table, channels, 20 tports by class, pad synchronisers and nets, condition unit (dashed until built) | 3.1 | diagram (SVG from Mermaid or draw.io) | block list and widths; per-block areas as labels | hw/src/bchip.ml, docs/barrel-rtl.md "Files", "Area and timing" | draft ASCII in draft.md |
| F2 | Slot table timing: a table (e.g. T0 at slots 0 and 4) unrolled over 12 cycles across F/D/X/W, with rule A's 4-cycle spacing and rule B/C's separations for a dependent pair shaded | 3.3 | waveform/grid (WaveDrom or a script) | one real table and program; issue cycles per op | a run of the hw/test/test_barrel.ml "issue timing follows the slot rule" case, dumped as VCD | draft ASCII in draft.md |
| F3 | Port block diagram plus one timing strip: item write at w, E_change at w+2, pin at w+3, successor due at c−2, an @T delay segment, a readback/arbitration loss | 3.4 | block + WaveDrom | tport.ml §2-3 contract; a VCD of "UART transmit at T" and an arbitration test | hw/src/tport.ml, hw/test/test_tport.ml, test_barrel.ml | to do |
| F4 | Verification chain: every layer (standard, DSL, IR, ISA program, RTL, gates) with each link labelled by its method and coloured proven / tested / planned | 6 | Mermaid | claims.md status column | claims.md | draft Mermaid in draft.md; recolour at submission |
| F5 | Protocols and speeds: one bar per protocol, speed reached over speed asked (log axis, bit/s), coloured by slots; markers for "our clock pauses" and "fails"; e2e-verified ones solid, model-only ones hatched | 7 | chart (script) | per board: asked speed, reached speed (checker and e2e), slots, words, e2e pass | `xcheck -table`, `jsc -target barrel-a`, `_build/rev/summary.md` | needs e2e |
| F6 | Held-out results: sets 1-3, per protocol a cell for expressible / checker pass / standard speed / e2e, with the layer of each gap; a stacked bar of gaps by layer (language, checker, compiler, ISA, port, chip) | 8 | table-figure + bar chart | heldout-2.md table and gap list; set-1 per-protocol results (not in the repo yet); set 3 | docs/studies/heldout-2.md, .hub/tmp/heldout/results_*.md, set 1 and 3 reports | set 1 data missing |
| F7 | Floorplan / GDS render: the macros placed, port cells along the pin edge, utilisation | 9 | image (KLayout render) | the GDS from `make pnr` | tt-gds-action artifacts | needs PnR |
| F8 | Area breakdown: barrel, 20 ports, channels, host/pins, two SRAMs, headroom to 65% (stacked bar or treemap); the A/B/C issue variants side by side with their longest paths | 9 | chart | barrel-rtl.md "Area and timing" table; post-PnR numbers when available | hw/barrel_area.sh, `_build/rev/area.txt` | pre-layout data exists |
| F9 | Design history: area per process, old microcode engine against barrel thread (≈357k against ≈39k µm²), and the die fraction of each attempt | 3.7 | small bar chart | the area-gap measurements; barrel-study §5 marginal thread | docs/studies/barrel-study.md §5; area-gap measurements (job reports) | data exists |
| F10 | `make rev` pipeline: DSL → IR → checker / compiler / interpreter → image → RTL e2e → traces → compare; formal, synth and LibreLane branches | 12 | diagram | docs/flow.md §1 | docs/flow.md | ASCII exists in flow.md |
| F11 | Worked example: one DSL file (UART or SPI target) beside its checker summary, compiled words and the pin waveform from e2e | 4 | listing + waveform | the source, `jsc -v`, an e2e VCD | dsl/examples/uart.ml, `E2E_TRACES` | needs e2e |
| F12 | Decision-too-fast case: spi_target's command bit, the room R against m·k+4 before and after the receive split | 5.1 | timing strip | barrel-isa-ab §3 numbers (R = 2 → 70 at P = 10) | docs/studies/barrel-isa-ab.md | data exists |
