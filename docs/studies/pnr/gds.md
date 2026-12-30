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

The netlists are each package's RTL:
- "rp" runs use r4-param (hw/src identical to dsl-v4 @973311f), built with
  `CHIP_PKG=<p> BARREL_VARIANT=C gen.exe --top barrel`.
- "dv" runs use dsl-v4 @1b5f0b7, built with `make pnr PKG=<p>`. Variant C is now the only issue policy.

The base config is src/config_<p>.json from tools/pnr_pkg.py: the pnr-best config + pnr.sdc, the 1P
data SRAM at x=933.6, prog at x=1294.56, density 40. The overrides are in gds/o_*.json:
- fix: post-GRT timing and design repair, PL/GRT hold margins 0.1/0.05, MAGIC_DRC_USE_GDS off;
- fix2: fix plus RUN_MAGIC_DRC off;
- ck8: buf_8 in CTS_CLK_BUFFERS, GRT hold margin 0.15; ck8h: the same with 0.2;
- h3: hold margins 0.2/0.3;
- xps: TT's ExtendPowerStripes power scheme.

The power-pin trim in src/pdn_cfg.tcl is in every run from s5 on; s3 had a first version that did nothing.
Metrics per run are in gds/<run>.json. WS is in ns, Fmax in MHz, at typ / slow / fast. "time" is
the flow only, in minutes; the precheck adds ~20 min and the Fmax sweep ~10.

| run | std um2 | GRT ovf | DRT violations per iteration | LVS | antenna | magic DRC | precheck | setup WS | hold WS (vios) | Fmax | time |
|---|---|---|---|---|---|---|---|---|---|---|---|
| rpB (s2) | 392106 | 248 | 20638, 9569, 8630, 472, 2, 1, 1, 0 | 0 | 0 | 385810 (all in SRAMs) | pin check fail | -0.0 / -7.74 / 0 | -0.3 / -0.24 / -0.33 (95) | - | 113 |
| rpC (s2) | 365293 | 0 | 16059, 7406, 6896, 424, 8, 3, 3, 0 | 0 | 0 | 385804 (all in SRAMs) | pin check fail | 0 / -6.05 / 0 | -0.2 / -0.27 / -0.2 (176) | - | 100 |
| rpB-fix (s3) | 395410 | 273 | 20525, 9501, 8524, 389, 10, 1, 0 | 0 | 0 | 13 (DEF mode, at macro edges) | pin check fail | 0 / -4.87 / 0 | 0.07 / 0.0 / 0.02 (0) | - | 68 |
| rpC-fix (s3) | 368764 | 0 | 15892, 7175, 6776, 342, 11, 0 | 0 | 0 | 10 | pin check fail | 0 / -6.35 / 0 | -0.23 / -0.15 / -0.29 (100) | - | 47 |
| rpB8-fix (s3) | 426867 | 28 | 20639, 9669, 8978, 713, 38, 1, 0 | 0 | 0 | 8 | pin check fail | 0 / -4.18 / 0 | -0.12 / -0.1 / -0.12 (84) | - | 76 |
| rpB-xps (s4) | | | plateau at ~1282 by iter 15 (M4 shorts 1242) | | | | not reached | | | | >120 (max hours) |
| rpC-xps (s4) | 418138 | 0 | 16690, 7829, 7076, 343, 7, 4, 4, 0 | - | 1 | off | not reached: IR drop PSM-0069 (unconnected power) | 0 / -5.06 / 0 | 0.2 / 0.36 / 0.12 (0) | - | 50 |
| rpB-h3 (s5) | | 535 | plateau ~1450 at iter 25 (M4 shorts 1398; 973 hold buffers) | | | | not reached | | | | >120 (max hours) |
| rpC-h3 (s5) | 415104 | 0 | 16582, 7820, 7248, 369, 14, 2, 2, 0 | 0 | 0 | off | **all pass** | -0.28 / -10.6 / 0 | 0.31 / 0.51 / 0.2 (0) | 50 / 33.3 / 60 | 50 |
| rpC-ck8 (s5) | 383548 | 0 | 16102, 7246, 6985, 465, 15, 0 | 0 | 0 | off | **all pass** | 0 / -5.97 / 0 | -0.02 / 0.06 / -0.05 (13) | 60 / 40 / 60 | 37 |
| **rpB-fix2 (s6)** | 395416 | 273 | 20537, 9420, 8480, 434, 69, 0 | 0 | 0 | off | **all pass** | 0 / -4.86 / 0 | 0.08 / 0.02 / 0.01 (0) | **60 / 44.4 / 60** | 52 |
| rpB-ck8 (s6) | 398934 | 300 | 19520, 9295, 8310, 342, 8, 0 | 0 | 0 | off | **all pass** | 0 / -4.75 / 0 | -0.11 / 0.18 / -0.27 (2) | 60 / 44.4 / 60 | 51 |
| **rpC-ck8h (s6)** | 401777 | 0 | 16325, 7529, 7255, 396, 13, 10, 9, 9, 0 | 0 | 0 | off | **all pass** | 0 / -6.71 / 0 | 0.19 / 0.37 / 0.1 (0) | **60 / 40 / 60** | 46 |
| **dvC (s7, dsl-v4 @1b5f0b7, src/config_C.json as kept)** | 403434 | 0 | 16703, 7790, 7007, 350, 54, 0 | 0 | 0 | off | **all pass**, librelane rc 0 | 0 / -4.51 / 0 | 0.20 / 0.37 / 0.03 (0) | **60 / 44.4 / 60** | 44 |
| **dvB-d48 (s8, dsl-v4 @1b5f0b7, density 48 = src/config_B.json as kept)** | 396152 | 0 | 18278, 8348, 7962, 450, 43, 12, 12, 0 (then 3 short post-antenna-repair passes to 0) | 0 | 0 | off | **all pass**, librelane rc 0 | 0 / -5.05 / 0 | 0.06 / 0.05 / 0.01 (0) | **60 / 44.4 / 60** | 41 |
| dvB-d35 (s8) | = dvB: GPL clamps 0.35 and 0.40 to its floor 0.41 (GPL-0302), so the placement is identical | 1411 | plateau | | | | | | | | >120 |
| dvB (s7, dsl-v4 @1b5f0b7, density 40) | (synth 345.8k) | **1411** (M3 1394) | 25382, 12668, 10449, 2376, 1728, ... plateau ~1330-1600 for 60+ iterations (M4 shorts 1260) | | | | not reached | | | | >120 (max hours) |

The Fmax sweep reruns signoff STA at 16.667/20/22.5/25/30 ns. A corner passes a period at
WS >= -0.01 ns, because latch endpoints that borrow report -0.000004. Fmax is the fastest period
that passes, so it is coarse: slow 44.4 MHz means 22.5 ns passes and 20 ns fails.

The s1 sweep (area-study stand-in netlists: A, B, B8, C, B-d50, B-adjhi, 6 x c2d-standard-16) was
cancelled after 5.6 h once the real RTL was available. Its outputs were lost, and it cost $4.26.

## Findings

1. **B, C and B8 route.** With the compact top-right 1P floorplan, DRT reaches 0 in 6-9 iterations
   (17 min on 8 vCPU), and B routes even at GRT overflow 250-300. The pnr6/pnr7 plateau of M4 shorts
   over the SRAMs (notes.md) comes back only when the floorplan is crowded. That happens with B plus
   973 hold buffers (rpB-h3), and with B under the ExtendPowerStripes straps over the macros (rpB-xps).
   B has little margin left; C has a lot (GRT 0).
2. **Magic DRC reports errors inside the SRAM macros.** In GDS mode all 385.8k errors lie inside the
   two macro boxes ("Can't overlap those layers" 196k, M2.d 184k, LU.d, SRAM exceptions), and there are
   0 outside them. In DEF mode 8-13 remain: M2.f/M3.f wide-metal spacing against the macros' abstract
   OBS at their edges. The TT precheck's full KLayout SG13CMOS5L deck passes on the whole GDS in every
   run. So the configs set `RUN_MAGIC_DRC: false`, as TT's SRAM example does. With Magic on, the TT
   GDS action fails on ERROR_ON_MAGIC_DRC, and GDS-mode Magic DRC also took 79 of the 113 minutes.
3. **Precheck power-pin rule.** pin_check.py requires every VPWR/VGND pin rectangle to run to within
   10 um of both the bottom and the top edge. pdngen cuts the straps at the macros, which left 31 short
   pieces. src/pdn_cfg.tcl ("TT power pins") wraps write_views, which pdn.tcl calls right after
   pdngen. The wrapper rebuilds each power bterm's bpins with only the full-height boxes, one bpin
   each (pdngen puts all of a net's straps into one bpin). The short straps stay in the grid, tied by
   the Metal1 rails, and LVS, the IR-drop connectivity check and precheck all pass.
4. **Power scheme A/B.** TT's ttihp-cmos5l-sram-example `Project.ExtendPowerStripes` puts straps over
   the macros on their Metal4 power columns, at a 44.96 um pitch, with the macros at x = 3.36 + n x 11.24
   (936.28, 1284.72). It failed on both packages:
   - B: DRT plateaued at 1282, almost all M4 shorts. The full-height straps take M4 tracks over
     ~650 um of the core width, and B needs them.
   - C: routed, but IR drop check connectivity failed (PSM-0069), probably from the 1024x32 macro
     or the pin-face margin.
   We keep our pdn_cfg.tcl hookup (bars in the halo, stubs on the columns) plus the trim.
   ExtendPowerStripes would deliver power to the macro better, but it would need debugging
   for two large macros.
5. **Hold.** In s2, hold failed at every corner: 95/176 endpoints, -0.2..-0.33 ns. The config ran
   no post-GRT repair, and LibreLane 3.1 has RUN_POST_GRT_RESIZER_TIMING off by default.
   - With post-GRT timing and design repair and margins 0.1/0.05, B is clean at every corner.
   - C still failed: its routed clock wires (buf_4 driving 0.28 pF, 0.45 ns slew) add ~0.25 ns of
     skew that the GRT estimate does not show.
   - Fix for C: put buf_8 in CTS_CLK_BUFFERS and raise the GRT hold margin to 0.2 (rpC-ck8h).
     Hold margins 0.2/0.3 alone (h3) also fix it, but the extra hold buffers cost typ setup
     (50 MHz) and B's routability.
6. **Fmax.** Typ and fast meet 60 MHz in B and C, and latch endpoints borrow. The slow corner
   (1.08 V, 125 C) reaches 44.4 MHz for B and 40 MHz for C. The worst slow path starts at an RF latch
   (dlhrq) and ends at a flop. TT clocks the chip at the typical corner. The configs therefore set
   `TIMING_VIOLATION_CORNERS: ["*typ*"]`; without it, slow-corner setup is the flow's only remaining
   error (rc 2). Meeting 60 MHz at slow is an RTL or clock-rate decision for the owner.

## Kept configs

tools/pnr_pkg.py now emits the signoff settings: post-GRT timing and design repair, hold margins
0.1/0.05, RUN_MAGIC_DRC off, setup checked at typ. Packages other than B also get buf_8 CTS and a
GRT hold margin of 0.2, which is rpC-ck8h's setting. src/config_{A,A8,B,B8,C}.json are regenerated.
- config_B.json = rpB-fix2's settings at density 48 (dvB-d48). At 40, GPL sits at its floor
  (0.41) and current RTL overflows at GRT. Placement noise alone moves B between GRT 273 and 1411,
  so B has little routing margin.
- config_C.json = rpC-ck8h.
- B8 and A have no passing run with these settings. rpB8-fix routed but missed hold, before the
  trim fix existed.

The GDS action still needs `make pnr PKG=<p>` (src/config.json) and the GitHub GDS workflow.

## Package R5 (r5 INT1, one run)

The RTL is r5-int1 @b8991d7 (W3's coder bank, tport 5, Bisa 7, merged with W5b and W8b). It is the
same RTL that dsl-v4 0820f3f has. The config is `make pnr PKG=R5`, i.e. src/config_R5.json as
tools/pnr_pkg.py emits it: density 40, buf_8 CTS, GRT hold margin 0.2, the 1P floorplan. The run was
a single c2d-standard-16 VM with --max-hours 3, $1.03. Metrics are in gds/r5.json.

| run | synth | std um2 at DRT | GRT ovf (M3) | DRT violations | antenna | precheck | hold buffers | time |
|---|---|---|---|---|---|---|---|---|
| r5 | 335.2k | 422.6k (util 53.2%) | 110, then **670** after post-GRT repair | 20744, 9890, 8675, 1819, ... plateau 1150-1300 ... 1074 at iter 64 (M4 shorts 1028); after the antenna repair, 2585 ... 979 at iter 60 (M4 shorts 966) | 62 at GRT, 78 diodes | not reached | 334 post-CTS, **2244 post-GRT** (1683 endpoints) | >167 min (max hours) |

**R5 does not route at these settings.** The failure follows the rpB-h3 pattern: post-GRT hold
repair finds 1683 endpoints and inserts 2244 hold buffers. Utilisation goes from 50.0% to 53.2%,
M3 GRT overflow from 110 to 670, and DRT then plateaus at ~1000 violations. Almost all of these
are Metal4 shorts (966 of 979), the M4-over-SRAM plateau that notes.md describes. That puts R5 at
about the same distance from routing as dvB at density 40 (plateau ~1300-1600) and rpB-h3 (~1450).
It is not a near miss. Timing at 60 MHz was not recorded: the per-step STA logs were lost when
max-hours stopped the run, and post-GRT repair saw 182 setup endpoints.

The levers that worked before are the next candidates. This was not swept, by the brief.
- Density 48, as in dvB-d48.
- A lower GRT hold margin: 0.1, which is B's setting, instead of 0.2. Most of the hold buffers come
  from the 0.2 margin.
- Fewer Metal4 straps over the macros.

## Package R5: density 48 routes (sweep r5-pnr1)

### Why C routed and R5 did not

R5's config at c2de373 is C's config, key for key: density 40, buf_8 CTS, GRT hold margin 0.2,
the same floorplan, PDN (with the pin trim) and SDC. The difference is the netlist. These numbers are
from the dvC log (burst 530047de) and the R5 log (d10378b5):

| | dvC (routed) | R5 d40 (not routed) |
|---|---|---|
| synth | 321.9k | 335.2k (+4.1%) |
| GPL final HPWL | 1.034 m | 1.105 m (+6.8%) |
| post-CTS setup endpoints | 42 | 595 |
| first GRT: M2 / M3 / M4 usage, M3 overflow | 58.4 / 62.5 / 13.9 %, 0 | 63.0 / 65.0 / 18.6 %, 156 |
| post-GRT hold repair (margin 0.2) | 1559 endpoints, 2002 buffers (+5.5%) | 1683 endpoints, 2244 buffers (+6.0%) |
| GRT after that repair, M3 overflow | 0 | 670 |
| DRT | 0 at iteration 5 | plateau ~1000, M4 shorts |

C also took ~2000 hold buffers, but it started at GRT 0. R5 already overflowed M3 before hold
repair, and the buffers took it to 670. The DRT plateau is the M4-over-SRAM pattern of notes.md
(pnr9's located report: every M4 short lay over the macros, against their M4 power columns). It shows
up whenever M3 is full around the macros. d10378b5 kept no DRC report or DEF (it was stopped at max
hours), so the shorts of that run cannot be located. All four runs below route, so no located report
was needed.

rpB / dvB-d48 against R5: CTS buf_4/buf_2 (R5: buf_8 first), GRT hold margin 0.05 (R5: 0.2),
density 48 (R5: 40). Hold margins PL 0.1, macro placement, halo, PDN, layer adjustments and SDC are
the same. dvB (345.8k synth) went from GRT 1285 at density 40 to 0 at 48, and its GPL HPWL fell
from 1.099 to 1.021 m. Density is the lever. At 40, GPL's routability mode raises R5's target to
about 0.48 by itself.

### Sweep

R5 netlist of d10378b5 (RTL unchanged to dsl-v4 2041223). Overrides gds/o_r5*.json on
src/config_R5.json at c2de373. All four use density 48 and DRT_OPT_ITERS 20 (early stop: routed runs
need at most 9). Burst d33a306d, 4 tasks on c2d-standard-16 (3 VMs: C2D quota), $1.69. Metrics are in
gds/<run>.json and the precheck in gds/r5d48g10.precheck.md. task.sh now copies every step's small
reports into $BURST_OUT/live while the flow runs, so per-step STA survives a max-hours stop.

| run | CTS / GRT hold margin | GRT ovf (M2/M3/M4), every GRT | DRT per iteration (first pass) | antenna | hold buffers (post-CTS / post-GRT) | std um2 | util | setup WS typ / slow / fast | hold WS typ / slow / fast (vios) | Fmax typ/slow/fast | precheck | time |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| r5d48 | buf_8 / 0.2 | 0/0/0 | 17347, 7807, 7522, 359, 27, 22, 15, 0 | 0 | 396 / 1953 | 419567 | 52.9% | 0 / -6.66 / 0 | 0.092 / 0.295 / **-0.027 (4)** | 60 / 40 / 60 | all pass | 65 |
| **r5d48g10** | buf_8 / 0.1 | 0/0/0 | 17153, 7731, 7296, 352, 6, 0 | 0 | 396 / 113 | 389690 | 50.5% | 0 / -6.13 / 0 | 0.027 / 0.111 / **-0.034 (6)** | 60 / 40 / 60 | **all pass** | 52 |
| r5d48g05 | buf_8 / 0.05 | 0/0/0 | 16918, 7852, 7231, 237, 23, 17, 0 | 0 | 396 / 29 | 388242 | 50.3% | 0 / -6.30 / 0 | -0.188 / -0.118 / -0.210 (30) | 60 / 40 / 60 | all pass | 51 |
| r5B (B's config) | buf_4 / 0.05 | 0/0/0 (M3 3 once) | 17227, 7756, 6921, 224, 5, 5, 0 | 0 | 343 / 56 | 386418 | 50.2% | 0 / -6.44 / 0 | -0.043 / -0.014 / -0.037 (4) | 60 / 40 / 60 | all pass | 53 |

Each run passed DRT 0 and LVS 0, then 2-3 short DRT passes after the post-DRT antenna repair, each
back to 0. Post-GRT typ STA (GRT parasitics) gave setup 0 in every run, with hold +0.151 / +0.061 /
-0.042 / +0.063. Time is the flow only, in minutes.

1. **R5 routes at density 48 with every hold setting.** GRT is 0 before and after hold repair, DRT
   reaches 0 in 6-8 iterations, and the TT precheck passes every check, the pin check (P5) included.
2. **No run meets hold at every corner, so librelane rc is 2 (deferred hold check).**
   - At margins 0.1 and 0.2, 4-6 fast-corner endpoints are 7-34 ps short. Doubling the margin
     buys 7 ps and costs 1840 buffers, 30k um2 and 2.4 points of utilisation.
   - About half of those endpoints also fail setup at the slow corner, e.g. the data_sram/A_DIN[8,9]
     endpoints at -2.7 ns slow. The resizer repairs hold on all three corners without
     -allow_setup_violations, so it does not add delay there. The rest are GRT-vs-routed estimate
     error on latch->flop and flop->flop paths.
   - Margin 0.05 fails at every corner. B's buf_4 clock fails typ hold (-0.043): C's clock-wire
     skew, as in rpC-fix.
3. **Fmax at slow is 40 MHz** (25 ns passes, 22.5 fails), against 44.4 for dvC. Typ and fast meet 60.
   Slow-corner setup WS is -6.1 to -6.7 ns at 60 MHz.

### Kept config and the next step

src/config_R5.json = r5d48g10: density 48, buf_8 CTS, GRT hold margin 0.1 (tools/pnr_pkg.py). It has
the most routing margin of the routed buf_8 runs, and its fast-hold miss is the same size as at 0.2.
It is not sign-off clean: 6 fast-corner hold endpoints, at most -34 ps. Next levers (one run, untested):
- `RSZ_CORNERS` = fast + typ, so slow-corner setup, which is not a sign-off corner here, no longer
  blocks hold buffers;
- or `PL_RESIZER_HOLD_SLACK_MARGIN` 0.2, which fixes these endpoints before GRT, where the buffers
  cost no routing.

Colab fallback: the same staged directory runs with `burst sweep grid.toml --backend colab --high-mem`.
It is untested. nix-portable needs bwrap user namespaces there (env.sh sets NP_RUNTIME=bwrap).
The flow took 51-65 min on 16 vCPU, so on 8 vCPU expect roughly 1.5-2 h per config.

## Cost

These are GCE estimates from burst status per sweep (vm_hours):

| sweep | runs | machine | $ |
|---|---|---|---|
| smoke tests | 3 | c2d-std-16 | 0.08 |
| s1 | 6, cancelled | c2d-std-16 | 4.26 |
| s2 | 2 | c3-std-8 | 0.62 |
| s3 | 3 | c3-std-8 | 0.59 |
| s4 | 2 + 2 | n2-std-8 | 0.95 |
| s5 | 3 | c3-std-8 | 0.75 |
| s6 | 3 | c3-std-8 | ~0.6 |
| s7 | 2 | c3-std-8 | 0.53 |
| s8 | 2 | c3-std-8 | 0.43 |
| r5-pnr1 (d332e8ef: setup failed, nothing ran; d33a306d) | 4 | c2d-std-16 | 0.04 + 1.69 |
| **total, this study** | | | **~9.4** |

burst spend shows js-asic at ~$30.7 this month; that figure includes other agents' runs.

## Best passing GDS

Both runs below are on dsl-v4 @1b5f0b7's RTL with the kept src/config_<p>.json. Each has
librelane rc 0, DRT, LVS and antenna at 0, every TT precheck check passing, hold met at all three
corners, and Fmax 60 MHz at typ and fast, 44.4 MHz at slow.
- **C** (dvC): std 403k. It has margin: GRT 0 at density 40.
- **B** (dvB-d48): std 396k at density 48. The margin is thin.

The GDS files are in the burst outputs (~/logs/burst/530047deaac942e3b73a28370c632d50 and
2fc93bd42e8b422caeb2ddc94f34589c, tasks/*/out/tt_um_generic_account_js_asic.gds.gz), not in the repo.

Netlists (r4-hwproof): task.sh now also writes `$TOP.nl.v.gz` and `$TOP.pnl.v.gz` (final/nl,
final/pnl). dvC and dvB-d48 were rerun from their staged designs as nlC / nlB (burst
cbaf34c9101c4427b3956a5322e35123, Fmax sweep off; 40 / 34 min): the GDS are identical to dvC's
and dvB-d48's record for record, bar the BGNLIB / BGNSTR dates, and the metrics are the same.
`make eqy PKG=C|B NETLIST=` proves those netlists equal to the RTL (verif/eqy/README.md).
