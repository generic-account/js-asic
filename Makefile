VENV := test/.venv
# OSS CAD Suite goes last: its vvp wrapper forces its own Python, which breaks the cocotb venv
export PATH := $(CURDIR)/$(VENV)/bin:$(PATH):$(HOME)/.local/opt/oss-cad-suite/bin

.PHONY: gen gen-barrel test formal formal-pkg check area hand rev pnr oracles fuzz-dsl fuzz-isa

gen:
	dune build
	_build/default/hw/bin/gen.exe src formal

# the barrel chip (hw/src/bchip.ml) as the TT top instead of the engine;
# its LibreLane config is src/config_barrel.json
gen-barrel:
	dune build
	_build/default/hw/bin/gen.exe --top barrel src formal

$(VENV): test/requirements.txt
	uv venv -q --allow-existing $(VENV)
	uv pip install -q -p $(VENV) -r test/requirements.txt
	touch $(VENV)

test: $(VENV)
	dune test
	cd test && $(MAKE) clean && $(MAKE)
	python -m cocotb_tools.check_results test/results.xml

# the block proofs read formal/<block>_props.v and harness_<block>.sv: run make gen first
formal:
	cd formal && for f in *.sby; do sby -f $$f || exit 1; done

# the proofs of a chip package (hw/pkg/pkg.ml): PKG=B make formal-pkg.
# The props at the package's parameters (barrel: its threads; cond: its
# stamps / filters; tport per port class; data1p) in _build/formal_$(PKG)
formal-pkg:
	dune build hw/bin/gen.exe
	rm -rf _build/formal_$(PKG) && mkdir -p _build/formal_$(PKG)/src _build/formal_$(PKG)/f
	CHIP_PKG=$(PKG) _build/default/hw/bin/gen.exe --top barrel _build/formal_$(PKG)/src _build/formal_$(PKG)/f
	cp formal/*.sby _build/formal_$(PKG)/f/
	cd _build/formal_$(PKG)/f && for f in *.sby; do sby -f $$f || exit 1; done

check: gen
	@test -z "$$(git status --porcelain -- src)" || { git status --short -- src; echo "src/ is stale: run make gen and commit"; exit 1; }
	$(MAKE) test formal

area:
	dune build
	hw/area.sh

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

# pnr (not part of rev): the barrel top into src/ as the TT GDS action
# builds it (src/<top>.v, src/config.json from config_barrel.json); commit
# and push, and .github/workflows/gds.yaml runs LibreLane (~70 Actions
# minutes). Overwrites the engine top in src/: see docs/flow.md.
# PKG=<package> (hw/pkg/pkg.ml): that package's chip and src/config_<PKG>.json
# (tools/pnr_pkg.py: the PnR study's config, the 1P floorplan)
pnr: gen-barrel
ifeq ($(PKG),)
	cp src/config_barrel.json src/config.json
else
	CHIP_PKG=$(PKG) _build/default/hw/bin/gen.exe --top barrel src formal
	cp src/config_$(PKG).json src/config.json
endif
	@echo "src/ holds the barrel top and its config: commit and push to run the gds workflow"

# docs/verification.md: translation validation of the barrel ISA A programs
# (certificates from jsc -cert) and the spec layer (frame monitors, line
# lemmas). PROVE_BOARDS: the jsc boards checked; JS_SMT picks the solver.
# prove-hand: the same without dune (verif/handbuild.py, e.g. in a sandbox).
PROVE_BOARDS ?= uart spi_pair i2c_pair
# refutations of known compiler bugs (docs/verification.md, Bugs): shown,
# not failing; tv prints XPASS once one proves (then drop it here)
export TV_XFAIL ?=
CERTS := _build/prove-certs
define prove_run
	rm -rf $(CERTS) && mkdir -p $(CERTS)
	$(1)/jsc.exe -target barrel-a -cert $(CERTS) $(PROVE_BOARDS) > /dev/null
	$(2) -gen $(CERTS) spi_ctrl
	$(2) $(CERTS); a=$$?; $(3); b=$$?; test $$a = 0 -a $$b = 0
endef
.PHONY: prove prove-hand
prove:
	dune build compile/bin/jsc.exe verif/tv/tv_main.exe verif/spec/spec_main.exe
	$(call prove_run,_build/default/compile/bin,_build/default/verif/tv/tv_main.exe,_build/default/verif/spec/spec_main.exe)
prove-hand:
	python3 verif/handbuild.py jsc tv spec
	$(call prove_run,_build/hand,_build/hand/tv.exe,_build/hand/spec.exe)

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

# The DSL-level differential fuzzer (tools/fuzz/dsl): N random programs of
# seed SEED through the checker, the compiler and both the interpreter and
# the barrel chip's RTL; each mismatch shrunk. Deterministic per (SEED,
# program). Results in FUZZ_OUT (summary.txt, per mismatch .orig.ml,
# .min.ml, .div and the traces). FUZZ_AVOID: known bugs kept out of the
# programs (tools/fuzz/dsl/lib/gen.ml); FUZZ_SHRINK: runs per shrink.
SEED ?= 1
N ?= 200
FUZZ_OUT ?= _build/fuzz-dsl
fuzz-dsl:
	dune build ./tools/fuzz/dsl/fuzz_dsl.exe
	BARREL_VARIANT=C FUZZ_OUT=$(FUZZ_OUT) _build/default/tools/fuzz/dsl/fuzz_dsl.exe $(SEED) $(N)

# The ISA-level differential fuzzer (tools/fuzz/isa/fuzz_isa.ml): N random
# multi-thread ISA A programs from SEED on the barrel chip's RTL against the
# ISA reference executor; -cases the directed repros. REPRO=s shrinks seed s.
fuzz-isa:
	dune build ./tools/fuzz/isa/fuzz_isa.exe
	BARREL_VARIANT=C _build/default/tools/fuzz/isa/fuzz_isa.exe -seed $(SEED) -n $(N) $(if $(REPRO),-repro $(REPRO),-cases)
