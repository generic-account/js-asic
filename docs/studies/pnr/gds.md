# Full TT flow to GDS on GCE (LibreLane 3.1, ihp-sg13cmos5l, 8x4)

Branch r4-gds. This study follows docs/studies/pnr/notes.md (the 572k chip never
routed) and docs/studies/area-levers.md (packages B/C reach 0 GRT overflow with
the 1P data SRAM floorplan). Here every package runs the whole Classic flow
through signoff, followed by the TT precheck.

## How runs are made

- `burst/gds/` is a separate burst project. Its files are burst.toml,
  setup.sh, env.sh, task.sh and summary.py. The env setup installs:
  - nix-portable v012 (bwrap) with the `github:librelane/librelane/3.1.0`
    closure from nix-cache.fossi-foundation.org: OpenROAD 26.4, Yosys 0.72,
    Magic 8.3.706, KLayout 0.30.14, Netgen 1.5.336;
  - the IHP PDK at LibreLane's pin (ihp-sg13 e73adb40), via ciel;
  - tt-support-tools @18d8371 (tile DEFs, precheck) and the precheck venv.

  These are the same versions as the local `~/.local/opt/ll/ll`. The env is
  2.8 GB cached and takes 88 s to set up the first time, 1 s when restored.
- `tools/gds/stage.py STAGE --design NAME=netlist.v,config.json[,overrides.json] ...`
  builds a staging git repo with one `designs/NAME` per run. Then run
  `cd STAGE && burst sweep grid.toml --backend gce --workers N --parallel 1 --max-hours H`.
  That gives one VM per run.
- task.sh does five things:
  1. runs the full flow (`librelane --pdk ihp-sg13cmos5l`, run tag wokwi, as tt_tool does);
  2. lays out tt_submission/ the way `tt_tool --create-tt-submission` does (gds, lef, nl.v);
  3. runs the TT precheck (`precheck.py --tech ihp-sg13cmos5l`: KLayout DRC deck, pin/power-pin
     check against tt_block_8x4_pgvdd.def, boundary, layers, Verilog);
  4. from s4 on, runs an Fmax sweep: the signoff STA is rerun with `--only OpenROAD.STAPostPNR`
     on the RCX state at periods 16.667/20/22.5/25/30 ns;
  5. writes `metrics.json` (summary.py), the logs and the GDS.
- Smoke test: a 1x1 counter (burst/gds/test). The flow took 1 min, magic/LVS/antenna were 0
  and every precheck check passed.

## Runs

The netlist is the RTL of each package. "rp" is the r4-param RTL (now on dsl-v4 @973311f,
identical hw/src), `CHIP_PKG=<p> BARREL_VARIANT=C gen.exe --top barrel`. The config is
src/config_<p>.json (tools/pnr_pkg.py: pnr-best config + pnr.sdc, 1P data SRAM at x=933.6,
prog at x=1294.56, density 40). Time and cost are per VM. Setup and hold WS are in ns.

| run | synth | std after PnR | GRT ovf | DRT violations per iteration | magic DRC | LVS | antenna | precheck | setup WS typ / slow / fast | hold WS typ / slow / fast (vios) | time | cost |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| rpB (s2, c3-std-8) | 344.7k | 392.1k | 248 | 20638, 9569, 8630, 472, 2, 1, 1, **0** | 385,810, all inside the SRAMs | 0 | 0 | KLayout DRC pass; **pin check fail** (31 power-pin shapes cut by the macros) | -0.00 (latch borrow) / **-7.74** / 0 | **-0.30 / -0.24 / -0.33** (95) | 113 min flow + precheck | $0.31 |
| rpC (s2, c3-std-8) | 321.7k | 365.3k | 0 | 16059, 7406, 6896, 424, 8, 3, 3, **0** | 385,804, all inside the SRAMs | 0 | 0 | same: pin check fail only | 0 / **-6.05** / 0 | **-0.20 / -0.27 / -0.20** (176) | 100 min + precheck | $0.31 |

Area-study netlists (s1: A, B, B8, C, B-d50, B-adjhi, BP_DATA1P stand-in) and the fix runs
(s3, s4) are below as they finish.

## Findings

1. **Both packages route.** DRT converges to 0 in 8 iterations, in 17 min on 8 vCPU. The
   M4-over-SRAM short plateau of pnr6/pnr7 (notes.md) is gone with the compact top-right
   floorplan, and B routes even with a GRT overflow of 248.
2. **Magic DRC counts the SRAM macros' internals.** Every one of the 385.8k errors lies inside
   the two macro boxes: "Can't overlap those layers" 196k, M2.d min area 184k, LU.d 3.3k,
   SRAM exceptions. Outside the macros there are 0. The TT precheck's full KLayout
   SG13CMOS5L deck passes on the whole GDS. Fix: `MAGIC_DRC_USE_GDS: false`, so Magic checks
   the DEF and LEF abstract of the macros. Otherwise the TT GDS action fails on
   ERROR_ON_MAGIC_DRC, as the run's rc 2 shows. TT's SRAM example turns Magic DRC off
   altogether. Magic DRC was also 79 of the 113 min.
3. **Precheck power-pin rule.** pin_check.py requires every VPWR/VGND pin rectangle to run
   within 10 um of both the bottom and the top edge. pdngen cuts the straps at the macros,
   leaving 31 short segments (below the macros: 356 um short of the top; above them: 700 um
   short of the bottom). The fix, in src/pdn_cfg.tcl ("TT power pins"), wraps write_views,
   which LibreLane's pdn.tcl calls right after pdngen. The wrapper deletes the bpins of
   straps that do not span the die. The straps stay in the grid, tied by the Metal1 rails.
   This fix is under test in s3. A/B (s4): TT's ttihp-cmos5l-sram-example `Project.ExtendPowerStripes`
   (odb_stripes.py) runs the straps over the macros on their Metal4 power columns. It needs
   a 44.96 um pitch, and the macros go to x = 3.36 + n x 11.24 (data 936.28, prog 1284.72).
4. **Hold fails at every corner** (95 / 176 endpoints, flop to flop and latch to flop,
   -0.2..-0.33 ns). The config had no post-GRT repair: RUN_POST_GRT_RESIZER_TIMING is off
   by default, and repair after CTS uses estimated parasitics. s3 runs with:
   `RUN_POST_GRT_RESIZER_TIMING: true`, `RUN_POST_GRT_DESIGN_REPAIR: true`
   (214 / 276 max slew violations), PL hold margin 0.1, GRT hold margin 0.05.
5. **Slow corner (1.08 V / 125 C) misses 60 MHz by 7.7 ns (B) and 6.0 ns (C).** The worst
   path starts at an RF latch (dlhrq) and ends at a flop. At typ, latch endpoints borrow
   (WS 0). The period the slow corner implies is ~24.4 ns (~41 MHz) for B and ~22.7 ns
   (~44 MHz) for C. s4's Fmax sweep measures this directly. That is an RTL or clock decision
   (TT runs at the typical corner), not one PnR can make.

## Cost

js-asic GCE this month: about $0.1 before this study. The smoke tests cost $0.08. s2 cost
$0.62. s1 (6 x c2d-standard-16, $0.355/h) is still running.
