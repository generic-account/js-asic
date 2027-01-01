VENV := test/.venv
# OSS CAD Suite goes last: its vvp wrapper forces its own Python, which breaks the cocotb venv
export PATH := $(CURDIR)/$(VENV)/bin:$(PATH):$(HOME)/.local/opt/oss-cad-suite/bin

.PHONY: gen test formal check hand rev pnr oracles fuzz-isa

# the TT deliverable: the barrel chip (hw/src/bchip.ml, package R5:
# hw/pkg/pkg.ml, the only one) as src/<top>.v (with src/config.json, from
# tools/pnr_pkg.py, and the macro blackboxes: the LibreLane inputs that
# .github/workflows/gds.yaml builds), info.yaml's pinout, the formal props
# (formal/: the blocks' and a tport proof per port class) and the TT
# cocotb test's script (test/tt.txt). Commit what changes. PKG: R5, or R5
# without chip tokens (e.g. R5-yield: Pkg.find).
PKG ?= R5
GENERATED := src info.yaml docs/info.md test/tt.txt
gen:
	dune build
	CHIP_PKG=$(PKG) _build/default/hw/bin/gen.exe --info info.yaml --doc docs/info.md src formal
	CHIP_PKG=$(PKG) _build/default/e2e/tt/tt_script.exe test/tt.txt

# tt: make gen, then the cocotb test (RTL; GATES=yes with
# test/gate_level_netlist.v); tt-gen is make gen (its name in the gates)
.PHONY: tt tt-gen regen tt-test
tt-gen: gen
tt: tt-gen tt-test

# regen: the generated files as committed (what CI compares)
regen: gen

# tt-gl: the cocotb test at gate level on a yosys netlist of src/<top>.v
# (tools/tt/gl_netlist.sh; the GDS action's gl_test runs LibreLane's)
.PHONY: tt-gl
tt-gl:
	tools/tt/gl_netlist.sh src/tt_um_generic_account_js_asic.v test/gate_level_netlist.v
	$(MAKE) tt-test GATES=yes

# the cocotb test alone (test/; GATES=yes for gate level)
tt-test: $(VENV)
	cd test && $(MAKE) clean && $(MAKE) $(if $(GATES),GATES=$(GATES))
	python -m cocotb_tools.check_results test/results.xml

$(VENV): test/requirements.txt
	uv venv -q --allow-existing $(VENV)
	uv pip install -q -p $(VENV) -r test/requirements.txt
	touch $(VENV)

test: $(VENV)
	dune test
	$(MAKE) tt-test

# the block proofs read formal/<block>_props.v and harness_<block>.sv, and
# the port classes' formal/tport_<class>.sby (all written by make gen: run
# it first)
formal:
	cd formal && for f in *.sby; do sby -f $$f || exit 1; done

check: regen
	@test -z "$$(git status --porcelain -- $(GENERATED))" || { git status --short -- $(GENERATED); echo "$(GENERATED) are stale: run make regen and commit"; exit 1; }
	$(MAKE) test formal

# ---- the revision pipeline (docs/flow.md)
# hand: the whole tree with ocamlfind alone (tools/obuild.sh), where dune
# cannot run; make rev builds this way everywhere, so one build serves all.
HAND := _build/hand
REV := _build/rev

hand:
	tools/obuild.sh $(HAND)

# rev: build, checker (barrel) per board, compile + image per board and
# combo, e2e of every board test against the RTL chip, make formal, synth
# area / timing of bchip, the LibreLane inputs; then $(REV)/summary.md.
# STEPS="check image ..." runs a subset; E2E_JOBS=n the e2e parallelism.
rev: hand
	tools/rev/rev.sh $(HAND) $(REV)

# pnr (not part of rev): src/ as the TT GDS action builds it (make gen's
# src/<top>.v and src/config.json); commit and push, and
# .github/workflows/gds.yaml runs LibreLane (~70 Actions minutes).
pnr: gen
	@echo "src/ holds the barrel top and its config: commit and push to run the gds workflow"

# certify: the gate of the core compiler (verif/cert/cc.ml, W6): every
# core instance of every ported board compiled with its certificate
# (corec -cert) and validated against the core semantics, functional +
# timing, unbounded. CERTIFY_BOARDS: some boards only (default: all).
# cc runs per image under CERTIFY_TIMEOUT seconds (default 1800), each
# result printed as it lands (verif/cert/certify.sh; also in cc.txt).
CERTIFY_DIR := _build/certify
CERTIFY_TIMEOUT ?= 1800
.PHONY: certify
certify:
	dune build compile/core/bin/corec.exe verif/cert/cc.exe
	rm -rf $(CERTIFY_DIR) && mkdir -p $(CERTIFY_DIR)
	_build/default/compile/core/bin/corec.exe -cert $(CERTIFY_DIR) $(CERTIFY_BOARDS) > $(CERTIFY_DIR)/corec.txt
	bash verif/cert/certify.sh _build/default/verif/cert/cc.exe $(CERTIFY_DIR) $(CERTIFY_TIMEOUT)

# prove: layer 3 of docs/verification.md: the core programs against the
# frame monitors of their standards (verif/spec/core_frames.ml) and the
# line-timing lemmas (verif/spec/lines.ml); exits 1 on a refuted or
# unknown obligation. The compiler's gate is make certify.
.PHONY: prove
prove:
	dune build verif/spec/spec_main.exe
	_build/default/verif/spec/spec_main.exe

# ---- hardware layers of the proof chain (docs/verification.md layer 1, composition)
# formal-isa: the barrel RTL refines ISA A per instruction
# (hw/src/barrel_isa_props.ml, verif/hw/barrel_isa.sby): one k-induction task
# per instruction class, and a cover task c_<class> each (reached from reset:
# not vacuous); results in $(ISA_DIR)/results.md. ISA_TASKS picks
# classes (default: all), ISA_JOBS the tasks at once, ISA_DEPTH the depth.
# At the package's threads, ports and ~on entries (hw/pkg/pkg.ml).
ISA_DIR := _build/formal-isa
ISA_JOBS ?= 2
ISA_TASKS ?=
.PHONY: formal-isa
formal-isa:
	dune build hw/bin/gen.exe
	mkdir -p $(ISA_DIR)/src
	CHIP_PKG=$(PKG) _build/default/hw/bin/gen.exe $(ISA_DIR)/src $(ISA_DIR) > /dev/null
	verif/hw/isa.sh $(ISA_DIR) $(ISA_JOBS) $(ISA_TASKS)
	@! grep -q "FAILED\|ERROR\|UNKNOWN\|TIMEOUT\|UNREACHED" $(ISA_DIR)/results.md

# gates vs RTL (verif/eqy/README.md): eqy per block (hw/bin/barrel_blocks)
# and for the chip top, each against its LibreLane-style synthesis
# (verif/eqy/synth.sh), plus the pad synchroniser check. NETLIST=<a
# LibreLane runs/*/final/nl/*.nl.v or final/pnl/*.pnl.v>: the top only,
# against that netlist. MUTANT=1: also the one-gate mutant (must fail).
# EQY_BLOCKS picks blocks (none: top only), e.g. make eqy NETLIST=<the
# GDS run's final/pnl/*.pnl.v>.
# Results: $(EQY_OUT)/results.txt.
EQY_OUT ?= _eqy
.PHONY: eqy
eqy:
	dune build hw/bin/gen.exe hw/bin/barrel_blocks.exe
	CHIP_PKG=$(PKG) BLOCKS="$(EQY_BLOCKS)" MUTANT=$(MUTANT) verif/eqy/all.sh $(EQY_OUT) $(NETLIST)

# Independent protocol oracles (docs/verification-oracles.md): sigrok's
# decoders and cocotbext models against the interpreter and the barrel
# chip's RTL; mutants; receiver tolerance sweeps. Needs the verifvenv and
# ~/build-cache/libsigrokdecode. ORACLE_ARGS e.g. "--n 10 --only uart".
ORACLE_PY ?= $(HOME)/build-cache/verifvenv/bin/python
ORACLE_TARGETS ?= interp,rtl
oracles:
	dune build ./verif/oracle/bin/oracle_main.exe ./verif/oracle/bin_rtl/oracle_main.exe
	$(ORACLE_PY) verif/oracle/test_shim.py
	$(ORACLE_PY) verif/oracle/run.py --target $(ORACLE_TARGETS) $(ORACLE_ARGS)
	$(ORACLE_PY) verif/oracle/test_mutants.py --target interp
	$(ORACLE_PY) verif/oracle/sweep.py --target interp

# Chip-level formal (verif/e2e_hw/README.md): every scenario's miter (the
# barrel chip running a board's corec image against a protocol monitor and
# an adversary) and its mutant; FORMAL_CHIP_TO seconds per engine run
# (default 3600), FORMAL_CHIP_PAR scenarios at once (default 1: each runs
# 3 solver jobs), results in runs/formal-chip/results.txt.
FORMAL_CHIP_TO ?= 3600
FORMAL_CHIP_PAR ?= 1
.PHONY: formal-chip
formal-chip:
	dune build ./verif/e2e_hw/gen.exe
	bash verif/e2e_hw/all.sh runs/formal-chip $(FORMAL_CHIP_TO) $(FORMAL_CHIP_PAR)
	@echo; cat runs/formal-chip/results.txt

# The ISA-level differential fuzzer (tools/fuzz/isa/fuzz_isa.ml): N random
# multi-thread ISA A programs from SEED on the barrel chip's RTL against the
# ISA reference executor; -cases the directed repros. REPRO=s shrinks seed s.
SEED ?= 1
N ?= 200
fuzz-isa:
	dune build ./tools/fuzz/isa/fuzz_isa.exe
	_build/default/tools/fuzz/isa/fuzz_isa.exe -seed $(SEED) -n $(N) $(if $(REPRO),-repro $(REPRO),-cases)
