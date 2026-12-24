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

# docs/verification.md: translation validation of the barrel ISA A programs
# (certificates from jsc -cert) and the spec layer (frame monitors, line
# lemmas). PROVE_BOARDS: the jsc boards checked; JS_SMT picks the solver.
# prove-hand: the same without dune (verif/handbuild.py, e.g. in a sandbox).
PROVE_BOARDS ?= uart spi_pair i2c_pair
CERTS := _build/certs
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
