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

# ---- hardware layers of the proof chain (docs/verification.md layer 1, composition)
# formal-isa: the barrel RTL (issue variant C) refines ISA A per instruction
# (hw/src/barrel_isa_props.ml, verif/hw/barrel_isa.sby): one k-induction task
# per instruction class, and a cover task c_<class> each (reached from reset:
# not vacuous); results in $(ISA_DIR)/results.md. ISA_TASKS picks
# classes (default: all), ISA_JOBS the tasks at once, ISA_DEPTH the depth.
ISA_DIR := _build/formal-isa
ISA_JOBS ?= 2
ISA_TASKS ?=
.PHONY: formal-isa
formal-isa:
	dune build hw/bin/gen.exe
	mkdir -p $(ISA_DIR)/src
	BARREL_VARIANT=C _build/default/hw/bin/gen.exe $(ISA_DIR)/src $(ISA_DIR) > /dev/null
	verif/hw/isa.sh $(ISA_DIR) $(ISA_JOBS) $(ISA_TASKS)
	@! grep -q "FAILED\|ERROR\|UNKNOWN\|TIMEOUT\|UNREACHED" $(ISA_DIR)/results.md

# gates vs RTL (verif/eqy/README.md): eqy per block (hw/bin/barrel_blocks)
# and for the chip top, each against its LibreLane-style synthesis
# (verif/eqy/synth.sh), plus the pad synchroniser check. NETLIST=<a
# LibreLane runs/*/final/nl/*.nl.v or final/pnl/*.pnl.v>: the top only,
# against that netlist. MUTANT=1: also the one-gate mutant (must fail).
# EQY_BLOCKS picks blocks (none: top only). Results: $(EQY_OUT)/results.txt.
EQY_OUT ?= _eqy
.PHONY: eqy
eqy:
	dune build hw/bin/gen.exe hw/bin/barrel_blocks.exe
	BLOCKS="$(EQY_BLOCKS)" MUTANT=$(MUTANT) verif/eqy/all.sh $(EQY_OUT) $(NETLIST)
