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
