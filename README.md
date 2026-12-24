# js-asic

Tiny Tapeout (IHP SG13CMOS5L, 8x4 tiles) entry. Hardcaml in `hw/` is the source of truth; `src/*.v` is generated and committed.

- `make gen`: regenerate `src/` from `hw/`
- `make test`: Hardcaml expect tests + cocotb (`test/`)
- `make formal`: SymbiYosys proof (`formal/`)
- `make check`: gen, fail if `src/` differs from git, test, formal
- `make rev`: every board through checker, compiler, image, RTL e2e, formal and synth, then `_build/rev/summary.md` (docs/flow.md)

Needs the opam switch `js-asic` (`opam install ./hw --deps-only --with-test`), uv, and OSS CAD Suite on PATH.
