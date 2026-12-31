# Held-out protocol method

Purpose: measure flexibility on protocols the design was not tuned on.

1. **Selection.** Each set is chosen to probe features the design does not model (listed per protocol with the feature it probes), plus a few ordinary protocols as controls.
2. **Sealing.** The list is kept outside the repository (not in any design job's prompt or files) until it is probed. Its SHA-256 at sealing time is recorded below, so the list can be shown unchanged.
3. **Probe.** A fresh agent writes each protocol in the DSL from its standard alone, builds it under the default and barrel targets, benches it in the interpreter, and reports: expressible as-is / with workaround / no; checker result; slots; words; speed vs the standard; the missing construct, classified by layer (language/compiler vs ISA vs port). It may not change the language, compiler or hardware.
4. **After a probe.** The set is spent: its results and sources go into the repository (docs/studies/heldout-N*). Gaps are fixed by general mechanisms only; anything fixed after a probe is reported as fixed-after-seeing. The next claim uses a fresh sealed set.
5. **Stopping rule.** A fresh set that needs no ISA or port change, only small language tweaks.

Owner decision (2026-12-24): mild contamination (the orchestrator chose the lists) is accepted.

| set | protocols | sealed | probed | list SHA-256 (at sealing) |
|---|---|---|---|---|
| 1 | 13 | 2026-12-24 | 2026-12-24 at 647c526 | (not recorded at sealing) |
| 2 | 16 | 2026-12-24 | 2026-12-24 at 167d9e8 | (not recorded at sealing) |
| 3 | 16 | 2026-12-24 | probed 2026-12-28 at 13bd8af (+ lang-ext-merged d0f0650); heldout-3.md | 8949da98a3383e941b85db42e6397cd58ad4b7491d4d0d90d7e2f2557cd72df9 (matched at the probe) |
| 4 | 16 | 2026-12-28 (owner-approved 2026-12-29) | probed 2026-12-29 at d640727, package C ([heldout-4.md](heldout-4.md)) | a69c5f356bb66abf384bead05f930111fe8277417244cb73b546f013a948cbe6 |

Rerun on the core (W9, 2026-12-31, package R5): sets 1-4's 61 protocols as core boards on the old benches, the spent sets (fixed-after-seeing): [heldout-5.md](heldout-5.md).
