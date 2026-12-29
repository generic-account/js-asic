# Held-out set 4: sources, benches and results

Each protocol NAME has NAME.ml (the language of dsl-v4), NAME_test.ml (the bench: `open Dut`, `module I = Interp`, as dsl/interp/test/t_*.ml) and results_NAME.md. Summary: ../heldout-4.md.

Build (not part of the repo's dune build): from a worktree root, `bash docs/studies/heldout-4-src/probe/mk.sh NAME`, then `dune build ./h3build/NAME/i/main.exe ./h3build/NAME/e/main.exe`. i/main.exe runs the bench on the interpreter (`-jsc`: the barrel-a report and, last, the image build for the process's package: run it with `CHIP_PKG=C`); c/main.exe is the same bench under the barrel checker (build ./h3build/NAME/c/main.exe too); e/main.exe runs the same bench against the RTL (`CHIP_PKG=C E2E_OUT=/dev/stdout [E2E_MAX_CYCLES=n]`).
