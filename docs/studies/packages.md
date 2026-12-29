# Chip packages: the area study's packages as real RTL

The area study (docs/studies/area-levers.md, branch area-study) sized the
packages below with generator flags. They are now one record,
`hw/pkg/pkg.ml` (library `chip_pkg`), chosen per process by `CHIP_PKG`.
The RTL generator, checker, compiler, image builder, props, e2e and `make
rev` / `make pnr` / `make formal-pkg` all read it. All numbers here use
issue variant C (`BARREL_VARIANT=C`), the owner's choice.

| package | threads | ports | pin mux | ~on | cond stamps / filters | data SRAM |
|---|---|---|---|---|---|---|
| default | 8 | 20 | no (port p on pin p) | 4 | 4 / 4 | 2P_1024x16 |
| A | 8 | 10 | any pin | 2 | 0 / 0 | 1P_1024x16 |
| A8 | 8 | 8 | any pin | 2 | 0 / 0 | 1P |
| B | 6 | 6 | any pin | 2 | 0 / 0 | 1P |
| B8 | 6 | 8 | any pin | 2 | 0 / 0 | 1P |
| C | 4 | 6 | any pin | 2 | 0 / 0 | 1P |

The mux packages share the port classes of the study's flags: port 0 is
the lead (lanes, hunt), port 1 is a uio port (hunt), and the rest are uo
ports with od and stamp added. None of them has the line-code table.

`default` is today's chip. Its bchip.v, its images and its jsc output are
byte-identical to dsl-v4 @13bd8af. The checks compare `gen --top barrel`,
`jsc -target barrel-a -emit` and the images against a saved baseline.

## 1. Results (variant C)

Area and path come from `hw/pkg_area.sh PKG DIR`: yosys synth of the whole
bchip, using hw/barrel_area.sh's method and liberty, with the macros as
blackboxes. "Images fit" counts `jsc -target barrel-a -emit` fit lines that
end in ok, out of 42 (29 boards and 13 combos).

| package | chip um2 | vs default | flops | latches | path ns | images fit (of 42) |
|---|---|---|---|---|---|---|
| default | 577,883 | | 3652 | 4330 | 9.05 | 20 |
| A | 435,370 | -24.7% | 2696 | 2915 | 9.41 | 19 |
| A8 | 411,736 | -28.8% | 2516 | 2777 | 9.20 | 19 |
| B | 356,234 | -38.4% | 2269 | 2199 | 8.85 | 19 |
| B8 | 384,079 | -33.5% | 2464 | 2337 | 8.86 | 19 |
| C | 330,654 | -42.8% | 2217 | 1759 | 8.68 | 19 |

The study measured B at 339.5k and C at 315.3k. Real RTL adds the 1P
arbiter, the host read buffer, the mux readback and the per-pin hold
level. That costs 15-17k. The study's numbers may also come from
another issue variant.

Images: under C, the default chip fits 20 images. Every package fits 19.
Each package loses `combo_8_uart_tx`. It needs 8 threads (A and A8 have
8), but it also needs 8 slot entries, and a 1P package keeps one entry
empty (see section 2). The other fits are the same as the default's:
every single board that fits on the default chip also fits on C. `lin`
does not fit on any chip: on the packages it needs 3 ~on entries (only 2
exist), and on every chip it has 7 condition entries with a counter or a
net (only 4 exist).

e2e results come from `make rev` steps check, image and e2e on GCE, with
`BARREL_VARIANT=C`. Of 128 cases:

| chip | pass | fail | skip |
|---|---|---|---|
| default | 32 | 64 | 32 |
| B | 32 | 60 | 36 |

The dsl-v4 baseline, 34 / 58 / 36, was measured under another variant.
B differs from the default in three ways:

- can and can_arbitration (4 cases) go from FAIL to SKIP: they need 8
  slot entries, and a package allows 7.
- One onewire_pullup case goes from FAIL to PASS.
- stuffing/stx goes from PASS to FAIL. Its thread gets 4 slot entries
  instead of 8 (the spares stop at 7), and its first bit is 123 cycles
  late. This is not a package problem: the default chip fails the same
  way with `JS_BARREL_SPARE=0` (1 entry, 473 cycles late). The compiler's
  ready cycle does not bound the bit-stuffing work before the first OUT.

Every other case matches the default, including the host results: reads
and writes work through the arbiter and the 16-cycle host wait.

## 2. What is functional

All of it is RTL, with no stubs:

- **Threads** (barrel.ml). Thread ids stay 3 bits and the slot table keeps
  8 entries. A thread id at or above `threads` is never a candidate. Its
  registers read 0, and its page readback is out of range. The barrel
  props prove that only in-package threads issue (`in_pkg`).
- **Ports and classes** (bchip.ml `params`). Each port starts from its
  class's feature set, then the package's `+f` / `-f` tokens apply.
  `Bchip.port_feat` gives a port's features and `Bchip.pin_feat` gives a
  pin's features. With the mux, a pin's features are the union over all
  ports, which is what the compiler checks.
- **Any-pin mux** (bchip.ml, "Pin mux"). Port p's input select is at host
  0x3240 + p (5 bits; pin numbers use the default chip's port numbers).
  It feeds the port's pin_s, RDP, pin events and the AT hold level. Pin q
  (q < 15) has an output select at 0x3260 + q (1 + port; 0 = none,
  released). Both read back at the same addresses. The lead's lanes stay
  on uio 1..3. The cond unit, clock-net pins and pin drivers stay per pin.
- **1P data SRAM** (data1p.ml, proved by data1p_props.ml):
  - Thread requests always win, so thread timing matches the 2P chip
    cycle for cycle.
  - A host word write waits in a 1-deep register for a free cycle. A
    channel push reaches bchan in the cycle its word is written.
  - Host reads go through a one-word buffer. It fetches in free cycles and
    snoops every write.
  - To guarantee free cycles, the image builder keeps one slot entry empty
    (at most 7), so a free cycle comes at least every 8 cycles.
  - The host waits `Bhost.host_gap` = 16 chip cycles after each SPI byte.
    The e2e harness does this.
- **~on entries, cond stamps / filters**: set by package parameters (the
  generator already had them).
- **Bhost v7** (non-default packages only; default stays v6). The image
  carries `pkg <name>`, and the loader refuses an image built for another
  package. It also carries `pinmux <port> <pin>` records, which load_ops
  turns into host writes of both selects.
- **Compiler / image builder**. The compiler works in "pin space", using
  the default chip's port numbers and `pin_feat`. barrel_image.ml then
  allocates ports to pins with a bipartite matching. The lead goes to
  pin 0 if pin 0 is used, lanes go only to port 0, and the least capable
  ports are tried first. It then renumbers the ops, sources, ports, co
  and boot. It refuses images that don't fit, with messages like "pin
  mux: the threads use 8 pins as ports (...); package C has 6 ports",
  "pin mux: pin X uses hs; package C's ports with it (0 1) are taken by
  other pins", "threads 7 > 4", "N ~on entries; package C has 2" and
  "slot entries 8 > 7 (a 1P package keeps one empty: ...)". The checker
  (`Proto.Barrel`) uses the package's threads, slots, ports and ~on.

## 3. Verification

- `hw/test_pkg` covers every package. Threads beyond the package never
  run. Ports appear on their pins, through the mux or fixed. With 7 slot
  entries over 12000 cycles, host data SRAM traffic never delays a thread
  (traces with and without the host compared). Channels round-trip, and
  the host reads a thread's word. Run as `CHIP_PKG=<p> BARREL_VARIANT=C
  dune build @hw/test_pkg/runtest --force`; it passes for default, A,
  A8, B, B8 and C.
- Formal: `make formal` (default) and `make formal-pkg PKG=B` (and C).
  These prove the props at the package's parameters: barrel with its
  threads, cond with its stamps and filters (each capped at 2 in the
  props), one tport prop per port class (`tport_lead`, `tport_uio`,
  `tport_uo`, from `Tport_props.Make` with the class's features), and
  data1p. All 13 default proofs pass, data1p included. All 16 of B's pass:
the 13 plus tport_lead, tport_uio and tport_uo. All 16 of C's pass too.
- The existing suites (verify_fp.sh: build, hw/test, xcheck, compile/test,
  dsl) all pass at the default package under variant C. xcheck ("49
  instances: the checker's barrel estimates bound the compiler's") also
  passes at `CHIP_PKG=B`.

  Other suites at B fail only where they test the default chip's sizes:
  - hw/test writes no pin mux, so ports beyond the pin plan read pin 0.
    It also assumes cond stamps and thread 6/7.
  - compile/test expects the default's clock-net and port numbers and 8
    slot entries.
  - dsl/neg's "barrel: 8 threads", "24 ports" and "4 threads of 2 slots"
    are now refused, with the package's messages.

  hw/test's SPI driver now waits host_gap (0 at default), which fixed its
  data reads at B.

## 4. LibreLane inputs

`tools/pnr_pkg.py PKG` writes `src/config_<PKG>.json`. It starts from the
PnR study's best config (docs/studies/pnr/config_merged.json, with
`src/pnr.sdc`). It swaps in the 1P data macro at [933.6, 359.1] and puts
the program SRAM at [1294.56, 359.1], at density 40. config_C.json is the
area study's config_pkgC_1p.json. `make pnr PKG=C` puts the package's
chip and config into src/ for the GDS workflow. Nothing has been run
through PnR here: the study's GRT probe of C stands.

## 5. Open decisions

- **The reserved slot entry** costs every 1P package `combo_8_uart_tx`,
  and any image that needs 8 slot entries. Alternatives: let the host
  steal a cycle from a thread's slot (which breaks cycle-exact timing), or
  add a 2-entry host write FIFO and use the window of an idle thread.
- **~on 2**: lin needs 3. It doesn't fit anyway, because it needs 7
  counter/net condition entries and the chip has 4.
- **Hunt (hs) on 2 ports only** (lead and uio). An image with more than
  two hunting receives is refused, with the pin named.
- **host_gap 16** halves the host's SPI byte rate on 1P packages. The
  minimum is 8 plus the buffer fill (2), so 10 would also work.
