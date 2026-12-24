VENV := test/.venv
# OSS CAD Suite goes last: its vvp wrapper forces its own Python, which breaks the cocotb venv
export PATH := $(CURDIR)/$(VENV)/bin:$(PATH):$(HOME)/.local/opt/oss-cad-suite/bin

.PHONY: gen gen-barrel test formal check area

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
