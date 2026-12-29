# Held-out set 3: sources, benches and results

Each protocol NAME has NAME.ml (today's language, dsl-v4), NAME_test.ml (interpreter bench), optionally NAME_ext.ml / NAME_ext_test.ml (the lang-ext-merged language) and results_NAME.md. Summary: ../heldout-3.md.

Build (not part of the repo's dune build): from a worktree root, `bash docs/studies/heldout-3-src/probe/mk.sh NAME`, then `dune build ./h3build/NAME/i/main.exe ./h3build/NAME/c/main.exe ./h3build/NAME/e/main.exe`. i/main.exe runs the bench (`-jsc`: the barrel-a report; c/main.exe: the same with the barrel checker); e/main.exe runs the same bench against the RTL (`E2E_OUT=/dev/stdout`). For an _ext variant run mk.sh from a lang-ext-merged worktree with `NOE2E=1` and SRC set to this directory's absolute path.
