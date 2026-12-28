VENV := test/.venv
# OSS CAD Suite goes last: its vvp wrapper forces its own Python, which breaks the cocotb venv
export PATH := $(CURDIR)/$(VENV)/bin:$(PATH):$(HOME)/.local/opt/oss-cad-suite/bin

.PHONY: gen gen-barrel test formal check area hand rev pnr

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
pnr: gen-barrel
	cp src/config_barrel.json src/config.json
	@echo "src/ holds the barrel top and its config: commit and push to run the gds workflow"

# docs/verification.md: translation validation of the barrel ISA A programs
# (certificates from jsc -cert) and the spec layer (frame monitors, line
# lemmas). PROVE_BOARDS: the jsc boards checked; JS_SMT picks the solver.
# prove-hand: the same without dune (verif/handbuild.py, e.g. in a sandbox).
PROVE_BOARDS ?= uart spi_pair i2c_pair
# refutations of known compiler bugs (docs/verification.md, Bugs): shown,
# not failing; tv prints XPASS once one proves (then drop it here)
export TV_XFAIL ?= i2c_pair/i2c_node\#1 i2c_pair/i2c_node\#2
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

# Chip-level formal (verif/e2e_hw/README.md): every scenario's miter (the
# barrel chip running a board's jsc image against a protocol monitor and
# an adversary) and its mutant; FORMAL_CHIP_TO seconds per engine run
# (default 3600), FORMAL_CHIP_PAR scenarios at once (default 1: each runs
# 3 solver jobs), results in runs/formal-chip/results.txt.
FORMAL_CHIP_TO ?= 3600
FORMAL_CHIP_PAR ?= 1
.PHONY: formal-chip
formal-chip:
	BARREL_VARIANT=C dune build ./verif/e2e_hw/gen.exe
	BARREL_VARIANT=C bash verif/e2e_hw/all.sh runs/formal-chip $(FORMAL_CHIP_TO) $(FORMAL_CHIP_PAR)
	@echo; cat runs/formal-chip/results.txt
