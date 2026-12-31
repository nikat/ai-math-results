PYTHON ?= python3
LAKE ?= lake
.PHONY: quick check replay compare audit

quick:
	$(PYTHON) scripts/check_polynomial.py

compare: quick
	@echo "Checking the eight slopes in the first edition."
	$(PYTHON) scripts/check_slopes.py

check: quick
	$(LAKE) build
	$(LAKE) env lean scripts/check_route.lean

replay:
	@set -eu; work=$$(mktemp -d ./replay.XXXXXX); trap 'rm -rf "$$work"' EXIT; \
	mkdir -p "$$work/scripts" "$$work/lean/OnlineTRP"; \
	cp scripts/generate.py "$$work/scripts/"; \
	$(PYTHON) "$$work/scripts/generate.py"; \
	cmp "$$work/lean/OnlineTRP/Numerical.lean" lean/OnlineTRP/Numerical.lean; \
	echo "Reproduced the Lean certificate byte for byte."

audit: check
	@set -eu; proof=$$(mktemp ./.lake/build/proof.XXXXXX); trap 'rm -f "$$proof"' EXIT; \
	$(LAKE) env leanexport OnlineTRP -- OnlineTRP.online_competitive OnlineTRP.Certificate.hasCutLaws > "$$proof"; \
	$(LAKE) env leanchecker --from-export "$$proof"; \
	$(LAKE) env lean4lean --import "$$proof"
