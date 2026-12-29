# Tape-out readiness: TTIHP27a (IHP SG13CMOS5L, 8x4), Jane Street deadline 2027-01-18

Reviewed 2026-12-29 against origin/dsl-v4 @ 81a5132. Sources:
- Jane Street rules: https://blog.janestreet.com/protocol-emulator-asic-competition/
- TT shuttle list: https://tinytapeout.com/chips/ (TTIHP27a / IHP-2703 closes 2027-03-08)
- ttihp-verilog-template @ 3b87b05 (2026-12-03, "update CI and tooling for ttihp27a")
- tt-gds-action @ ttihp27a (LibreLane 3.1.0; precheck, gl_test, custom_gds)
- tt-support-tools main/ihp-sg13cmos5l: precheck/precheck.py, pin_check.py, librelane_utils.py
- TinyTapeout/ttihp-cmos5l-sram-example (TT's CMOS5L SRAM reference; its GDS+precheck pass, 2026-11-05)
- r4-gds work in progress: branch r4-gds @ c09dddd (burst/gds, tools/gds/stage.py), its uncommitted
  src/pdn_cfg.tcl pin trim, and its run `rl/rpB` (finished 2026-12-29 00:04 UTC). docs/studies/pnr/gds.md
  does not exist yet. Numbers from rpB below are not on any branch: r4-gds owns them.

Status: **met** / **missing** / **at risk** / **n/a**.

## 0. Summary

No GDS of the chip we would submit has ever gone through the TT flow and precheck. The only `gds`
workflow run (49365879532, 2026-12-14) passed, but it was on the scaffold placeholder (57c13c8: an
adder with no macro). `src/` on dsl-v4 still holds the old single-engine top (RM_IHPSG13_1P_256x64),
not the barrel chip. The default barrel package (577k µm²) does not route. r4-gds's run of a 1P
package (2 SRAMs, density 40) completed LibreLane: DRT 0, LVS clean, antenna 0, power grid 0. It has
setup -7.7 ns in the slow corner (1,103 endpoints) and 95 hold violations. No precheck result yet.

Blocking items, in order:
1. Owner picks the package (B or C).
2. Get a precheck-passing GDS of that package. This needs the power-pin trim or ExtendPowerStripes.
3. Fix hold violations.
4. Write a barrel cocotb test (RTL and gate level).
5. Fill in info.yaml and docs/info.md.
6. Run the TT gds workflow on GitHub (or the custom_gds action).
7. CI is red, and the Actions queue is jammed.

## 1. Requirements

### 1.1 Competition rules (Jane Street)

| # | Requirement | Status | Evidence | Owner action |
|---|---|---|---|---|
| J1 | Public open-source repo, link submitted by 2027-01-18 23:59 AoE | met (repo) / **missing** (submission) | `gh repo view`: public; LICENSE present. Submission form is emailed to the sign-up list. | Confirm you are signed up and have the form. Decide which branch is the submission: TT actions run on the default branch `main`, which is at fe27df3 (2026-12-14). |
| J2 | Process CMOS5L, TT IHP template, `tiles: 8x4` | met | info.yaml `tiles: "8x4"`. gds.yaml `pdk: ihp-sg13cmos5l`, actions `@ttihp27a`, the same as the template. | none |
| J3 | RTL + tests | at risk | RTL: hw/src (Hardcaml) -> src/*.v. Tests: dune tests, e2e, cocotb. But test/ only covers the old engine (§1.4). | Barrel cocotb test (T2). |
| J4 | Passing GDS **and precheck** from the TT flow | **missing** | No barrel GDS on GitHub. rpB: LibreLane completes, precheck not run (§1.3). | Critical path, §2. |
| J5 | Architecture + ISA docs | met (content) | docs/barrel-rtl.md, docs/flow.md, bisa.ml/bisa_sem.ml. | Make sure the write-up describes the **taped-out package** (B/C), not `default`: thread/port counts, any-pin mux, 1P data SRAM, 2 ~on entries, no cond stamps/filters. |
| J6 | Toolchain + example programs per protocol | met | dsl/, compile/ (jsc), dsl/examples, `make rev` images. | State which images fit the chosen package. packages.md: 19 of 42 for B/C under variant C. lin fits nowhere. combo_8_uart_tx is lost. |
| J7 | Verification write-up | at risk | docs/verification.md, docs/verification-oracles.md, docs/writeup/draft.md. claims.md L4 ("routes, meets 60 MHz, passes precheck") is **planned**. | Close L4 with the real GDS run. Report e2e honestly for the taped-out package: 41/128 pass under variant C (dsl-v4 log), B 32/60/36 (packages.md). |
| J8 | Gate-level sim (strongly recommended) | **missing** for barrel | gl_test job runs test/ against the GL netlist. test/ targets the engine top. | T2. |
| J9 | AI use described | met | draft.md:718. | none |
| J10 | Design uses rst_n. Program reloads after deselect | met | bchip.ml:98 has a 2-flop rst_n synchroniser. The host loads over SPI. | Document the reload sequence in docs/info.md. |
| J11 | SRAM macros OK if precheck passes. Power them with ExtendPowerStripes; do not hand-edit the LEF. LVS must match, and IR drop must show all VPWR/VGND shapes connected. | at risk | We use our own src/pdn_cfg.tcl (Metal3 bars + Metal4 stubs in the macro halo), not TT's `Project.ExtendPowerStripes`. rpB: LVS 0 diffs, power-grid violations 0, IR worst 0.63 mV. The JS FAQ names ExtendPowerStripes, and so does TT's README. Ours is a different scheme that is not proven in silicon (theirs isn't either). | Owner decision: keep the custom PDN, which rpB shows clean, and justify it in the write-up. Or port to ExtendPowerStripes (copy librelane_plugin_sram_pdn.py + odb_stripes.py, FP_PDN_VPITCH 44.96 etc.). That changes the strap pitch, so rerun. Either way, attach the irdrop.rpt "all connected" line as evidence. |
| J12 | Custom SDC defines all clocks + I/O | met | src/pnr.sdc: full LibreLane base SDC plus `set_clock_uncertainty -hold 0.05`. config_B.json and config_C.json both set PNR_SDC_FILE and SIGNOFF_SDC_FILE. | none |
| J13 | Flow > 6 h on Actions -> local flow + TT custom_gds action (ttihp27a), still precheck | at risk | rpB took ~1 h 53 min on a GCE c2d-16 (lint 22:11 -> manufacturability 00:04). A 4-vCPU GitHub runner is likely 3-6 h. | Plan for both. Run the hosted gds workflow early, once. If it is over ~5 h, switch gds.yaml to `TinyTapeout/tt-gds-action/custom_gds@ttihp27a` with r4-gds's GDS/LEF/netlist committed. |
| J14 | Clock: 60 MHz confirmed on the demo board | at risk | `clock_hz: 60000000`, CLOCK_PERIOD 16.667. rpB setup: typ -3.6e-6 ns (1 endpoint), **slow -7.74 ns (1,103 endpoints)**, fast 0. | Owner decision: 60 MHz typ-only signoff, or a lower clock_hz. Report the slow-corner slack in the write-up either way. |

### 1.2 TT info.yaml / docs (yaml_version 6)

| # | Requirement | Status | Evidence | Owner action |
|---|---|---|---|---|
| Y1 | title, author, description, language, clock_hz, tiles, top_module `tt_um_*` | met (form) / **at risk** (content) | top_module `tt_um_generic_account_js_asic`. description is still "one microcoded engine with its SRAM program store", which is the old top. | Rewrite description for the barrel package. |
| Y2 | source_files lists each file in src/ | at risk | Lists only the top .v. The macro blackboxes come in through `MACROS.vh` (LibreLane). TT's SRAM example also lists sram_bb.v in source_files and test/Makefile. rpB lint passed with vh, so it works. | None if the GitHub run lints clean. Otherwise add the .bb.v files. |
| Y3 | pinout: all 24 pins described | **missing** | info.yaml pinout is the engine's (IN0-4, SPI on ui5-7/uo7). gen.ml writes `src/pinout_barrel.yaml`, and flow.md §6 says to copy it in by hand. The packages use an any-pin mux, so per-protocol pin use belongs in info.md. | Copy the generated pinout at `make pnr PKG=X` time. Add a pin table per demo protocol to info.md. |
| Y4 | docs/info.md: How it works / How to test / External hardware | **missing** | It is still the placeholder ("`uo_out` is a register loaded with `ui_in + uio_in`"). This is the datasheet page the judges will see. | Write it from barrel-rtl.md + the host protocol (bhost.ml v6/v7): SPI framing, load, go, a worked UART example, Pmod / pull-up needs (I2C, 1-Wire). Images < 512 kB each, < 1 MB total. |
| Y5 | `discord` (optional) | n/a | empty | optional |
| Y6 | docs workflow builds the datasheet | met | docs.yaml `@ttihp27a` succeeds (85 runs). | none |

### 1.3 GDS flow and precheck (tt-support-tools precheck.py, ihp-sg13cmos5l)

| # | Check | Status | Evidence | Owner action |
|---|---|---|---|---|
| P1 | src/config.json is TT's, with documented deviations | at risk | src/config.json = engine config (density 75, 1 macro). config_B/C.json come from tools/pnr_pkg.py (density 40, 2 × 1P macros top-right, hold margins 0.05/0, CTS buf_4, GRT layer adj). They also carry DESIGN_NAME/VERILOG_FILES/DIE_AREA/FP_DEF_TEMPLATE, which tt_tool's user_config overrides (harmless). | `make pnr PKG=X` replaces src/config.json. Commit that result. |
| P2 | Routing: DRT 0, antenna 0 | met (rpB, unpublished) | route__drc_errors 0 (iter 7), antenna violations 0, 31 diodes. Default package: does not route (docs/studies/pnr/notes.md). | Commit rpB's metrics to r4-gds's gds.md. |
| P3 | LVS (netgen) | met (rpB) | all lvs counts 0 | none |
| P4 | KLayout SG13CMOS5L DRC (full deck on the final GDS) | **unknown** | Not run on any barrel GDS. Magic DRC 385,810 (inside the macros, deferred; the JS FAQ says that is fine). TT's SRAM example passes precheck with the same macro family (1P_256x16), but not with our 1P_1024x32/1024x16 or our bars. | Run precheck (r4-gds task.sh already does) on the chosen package. |
| P5 | Pin check: VPWR/VGND ports on Metal4, ≥ 2.1 µm wide, each spanning within 10 µm of the bottom **and** top edges | at risk | Our PDN cuts the core straps at the macros, so the cut straps become short power pins and fail pin_check.py:340-348. r4-gds has an uncommitted fix (src/pdn_cfg.tcl wraps write_views and deletes power BPins that are not full height). Not yet shown to pass precheck. | r4-gds: commit it and show precheck passing. (ExtendPowerStripes avoids this by construction.) |
| P6 | Pin check: signal pins match tt_block_8x4_pgvdd.def | met (expected) | Template DEF applied (FP_DEF_TEMPLATE, step 27). | Confirm in precheck. |
| P7 | Boundary, layer, cell name, zero-area, pin-label checks | unknown | The SRAM/DigiBnd layers were allowed in tt-support-tools #187 (2026-09-17). | Precheck. |
| P8 | Timing: setup/hold clean in the signoff corners | **at risk** | rpB: hold ws -0.33 ns fast / -0.30 typ / -0.24 slow, 95 violators (58/27/10). Setup: see J14. Max slew 214 (slow), max cap 41, max fanout 19. LibreLane did not stop, but hold violations at typ are real silicon failures. | Raise GRT_RESIZER_HOLD_SLACK_MARGIN (it is 0 in config_C) or PL to 0.1/0.05, as in the template. The notes say ~100 of the violators are SRAM input pins (lib hold 0.51 ns), so use delay cells there. Rerun and gate on hold ws ≥ 0 in all corners. |
| P9 | GitHub `gds` job (tt-gds-action) produces tt_submission | **missing** | gds.yaml is `workflow_dispatch` only (template: on push). Fine, but the workflow must be dispatched on the submission branch. Actions on this repo: 67 ci + 65 docs runs **queued**, 20 in progress (concurrency cap), from per-push runs on ~50 branches. A 70-min to 6-h gds job will wait behind them. | Cancel the queued runs now. Limit ci/docs `on:` to main + dsl-v4 (or `paths:`). Add `concurrency: cancel-in-progress`. Do this before the first GDS dispatch. |
| P10 | gl_test job passes | **missing** | test/Makefile builds the PDK model of RM_IHPSG13_1P_256x64 only. test.py writes engine address 0x95F (pin_share). With the barrel top both are wrong, so gl_test fails or tests nothing. | T2. |
| P11 | viewer job (GDS render) | met (expected) | template job unchanged | none |

### 1.4 Tests and CI (test/, .github/workflows/ci.yaml)

| # | Requirement | Status | Evidence | Owner action |
|---|---|---|---|---|
| T1 | cocotb RTL test runs in CI and checks results.xml | at risk | ci.yaml: `make test` = `dune test` + cocotb + check_results. **dsl-v4 CI is red**: last 3 completed runs failed. 13bd8af's `make test` ran 5 h 19 min and failed. No ci success since 2026-12-23. | Split ci.yaml. Put the cocotb smoke test in its own short job, as the template's test.yaml does. Move the slow dune tests to burst/GCE or to a nightly job. |
| T2 | cocotb test of the **taped-out top** (RTL + GATES=yes) | **missing** | test/test.py targets the engine top. test/Makefile has the SRAM models for 256x64 only. | New test/test.py for bchip under the chosen package: reset -> uio_oe 0 -> SPI write/readback of a host register -> load a small image (e.g. uart_tx from `make rev` images) -> go -> check a few bits on the pin. Makefile: PDK models for RM_IHPSG13_1P_1024x32 + 1P_1024x16 (+ core_behavioral), `-DFUNCTIONAL`. Keep the GL run short (iverilog on ~400k µm² of cells). |
| T3 | `make gen` output committed (`src/` not stale) | at risk | The ci "Generated Verilog is up to date" step fails on r4-usbfs. On dsl-v4 it passes but src/ = engine. | After `make pnr PKG=X`, `make gen` would revert src/. The CI check compares against `make gen` (engine), so it fails on the submission commit. Make the check honor the package (`make pnr PKG=X` instead of `make gen` on the tapeout branch). |
| T4 | formal in CI | at risk | `make formal` runs after `make test`, so it is skipped when tests fail. | As T1. |

### 1.5 Physical fit (8x4, die 1724.16 x 710.64 µm)

| # | Item | Status | Evidence | Owner action |
|---|---|---|---|---|
| F1 | Design fits and routes | met for 1P packages / **fails** for default | default 577k synth: not routable (pnr notes, GRT 7.5k overflow, DRT plateau 9.6k). B 356k / C 331k: GRT 0 (area-levers pkgB-c/pkgC-c). rpB completed DRT 0. | **Owner: choose B or C now.** B: 6 threads, 6 ports, routes. C: 4 threads, more margin. Both fit the same 19 images. |
| F2 | Macro placement | met | prog 1P_1024x32 at (1294.56, 359.1) N, data 1P_1024x16 at (933.6, 359.1) N, 124 µm PDN gap (pdn_cfg checks the spacing). | none |
| F3 | Utilization / density | met | rpB std 392k, util 50.7% (std 39.7%), density 40 | none |
| F4 | SRAM BIST tied off, A_DLY high | met | bchip.ml:285-294, sram.ml:56 | none |

## 2. Critical path to 2027-01-18 (AoE)

Today is 2026-12-29: 20 days left. GDS runs take ~2 h on GCE and 3-6 h on Actions, so plan on 1-2
full iterations a day at most. This path assumes the chosen package's RTL freezes before the last
two GDS runs.

| Date | Milestone | Depends on | Exit criterion |
|---|---|---|---|
| 12-29 | **Owner: package B or C.** **Owner: custom PDN vs ExtendPowerStripes** (J11). Cancel queued Actions runs. Restrict ci/docs triggers (P9). | none | decision recorded. Actions queue empty. |
| 12-30 | r4-gds: commit the pdn_cfg pin trim, burst/gds, and rpB metrics in docs/studies/pnr/gds.md. Run the chosen package through flow + precheck on GCE. | 12-29 | precheck report for package X (pass/fail per check) |
| 12-31 | Hold fix (P8): margins / delay cells on SRAM inputs. Decide the clock (J14). Rerun. | precheck result | hold ws ≥ 0 in all corners. Setup typ ≥ 0. Slow-corner number recorded. |
| 01-02 | T2: barrel cocotb test (RTL) + test/Makefile SRAM models. ci.yaml split (T1/T3). | package | `make -C test` passes locally. CI green on dsl-v4. |
| 01-03 | `make pnr PKG=X` on a tapeout branch. Fill in info.yaml description/pinout and docs/info.md. Merge to `main` (TT actions + judges read the default branch). | 01-02 | src/ = barrel top. docs workflow renders the datasheet. |
| 01-04 | **First GitHub `gds` dispatch** on main: gds + precheck + gl_test + viewer. | 01-03, empty queue | all 4 jobs green, or a measured runtime. If > 5 h: switch to custom_gds (J13) the same day. |
| 01-05 – 01-09 | Fix whatever GitHub precheck/gl_test finds (KLayout DRC on the macros or bars, pin check). One GDS run a day. Write-up in parallel (J5, J7: package-accurate numbers, L4 closed). | 01-04 | green gds run on main |
| **01-10** | **RTL freeze.** After this date, only changes that do not touch the netlist. | none | tag `tapeout-rc1` |
| 01-11 | Final GDS run on the frozen commit. Archive `make rev` summary + images (flow.md §6). | freeze | green run. Tag. |
| 01-12 – 01-15 | Write-up and info.md final. Optional demo video. Second final run only if docs touch src/ (they shouldn't). | 01-11 | write-up claims each point to evidence |
| 01-16 – 01-17 | Buffer: Actions outage, a last precheck surprise | none | none |
| **01-18** | Submit the repo link through the JS form (before 23:59 AoE) | J1 | submitted |

Fallback: if no barrel package passes precheck by 01-09, submit with the minimum: the smallest
package (C) at a relaxed clock_hz, with the PDN converted to ExtendPowerStripes, which TT's SRAM
example has proven to pass precheck. After the deadline JS allows only "small non-functional fixes".

## 3. Owner decisions needed

1. Package for tape-out: B (6 thr / 6 ports) or C (4 thr / 6 ports). The default does not route.
2. SRAM power: our pdn_cfg.tcl (rpB LVS/IR clean, needs the pin trim) or TT's ExtendPowerStripes (the JS FAQ names it).
3. Clock: 60 MHz with typ-only closure (slow -7.7 ns in rpB), or a lower `clock_hz`.
4. Submission branch: TT actions + datasheet on `main` (2 weeks stale) vs dsl-v4. Merge plan.
5. CI policy: stop per-push ci/docs on every agent branch. The Actions queue (132 queued) blocks the GDS run.
