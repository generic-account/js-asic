VENV := test/.venv
# OSS CAD Suite goes last: its vvp wrapper forces its own Python, which breaks the cocotb venv
export PATH := $(CURDIR)/$(VENV)/bin:$(PATH):$(HOME)/.local/opt/oss-cad-suite/bin

.PHONY: gen test formal check

gen:
	dune build --root hw
	hw/_build/default/bin/gen.exe src

$(VENV): test/requirements.txt
	uv venv -q --allow-existing $(VENV)
	uv pip install -q -p $(VENV) -r test/requirements.txt
	touch $(VENV)

test: $(VENV)
	dune test --root hw
	cd test && $(MAKE) clean && $(MAKE)
	python -m cocotb_tools.check_results test/results.xml

formal: gen
	cd formal && sby -f js_asic.sby
	cd formal && sby -f host_spi.sby

check: gen
	@test -z "$$(git status --porcelain -- src)" || { git status --short -- src; echo "src/ is stale: run make gen and commit"; exit 1; }
	$(MAKE) test formal
