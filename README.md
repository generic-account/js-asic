# js-asic

Tiny Tapeout (IHP SG13CMOS5L, 8x4 tiles) entry. Hardcaml in `hw/` is the source of truth; `src/*.v` is generated and committed.

- `make gen`: regenerate `src/` (the barrel chip, `hw/src/bchip.ml`, default package), `info.yaml`'s description and pinout, `docs/info.md`'s generated sections and `test/tt.txt` from the code
- `make tt PKG=B|C`: the same for a chip package (the TT submission), then the cocotb test at RTL; `make tt-gl`: at gate level on a yosys netlist
- `make test`: the dune tests + the cocotb test (`test/`: loads a demo image over the host SPI, checks UART tx/rx and an SPI transfer on the pins; needs `PDK_ROOT` for the SRAM and cell models); `make test-quick`: the fast suites (CI)
- `make formal`: SymbiYosys proof (`formal/`)
- `make check`: regen (gen, or tt-gen at the package `test/tt.txt` names), fail if what it writes differs from git, test, formal
- `make rev`: every board through checker, compiler, image, RTL e2e, formal and synth, then `_build/rev/summary.md` (docs/flow.md)

Needs the opam switch `js-asic` (`opam install ./hw --deps-only --with-test`), uv, and OSS CAD Suite on PATH.
