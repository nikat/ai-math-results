PYTHON ?= python3
.PHONY: quick check replay

quick:
	$(PYTHON) scripts/check_slopes.py

check: quick
	lake build

replay:
	@set -eu; work=$$(mktemp -d ./replay.XXXXXX); trap 'rm -rf "$$work"' EXIT; \
	mkdir -p "$$work/scripts" "$$work/lean/OnlineTRP"; \
	cp scripts/generate.py "$$work/scripts/"; \
	$(PYTHON) "$$work/scripts/generate.py"; \
	cmp "$$work/lean/OnlineTRP/Numerical.lean" lean/OnlineTRP/Numerical.lean; \
	echo "Reproduced the Lean certificate byte for byte."
