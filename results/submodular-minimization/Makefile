PYTHON ?= python3
LAKE ?= lake
.DEFAULT_GOAL := quick
.PHONY: quick check replay audit

THEOREMS := ChainRecovery.quarter ChainRecovery.upper_blocks_known \
            ChainRecovery.upper_blocks_explicit ChainRecovery.Hard.finite_lower \
            ChainRecovery.lower_blocks_explicit ChainRecovery.expected_lower_blocks \
            ChainRecovery.expected_upper_blocks

quick:
	$(PYTHON) scripts/check.py

check: quick
	$(LAKE) build
	$(LAKE) env lean scripts/Statements.lean

replay:
	$(PYTHON) scripts/check.py --full

audit:
	$(LAKE) build
	@set -eu; proof=$$(mktemp ./.lake/build/chain.XXXXXX); trap 'rm -f "$$proof"' EXIT; \
	$(LAKE) env leanexport ChainRecovery -- $(THEOREMS) > "$$proof"; \
	$(LAKE) env leanchecker --from-export "$$proof"; \
	$(LAKE) env lean4lean --import "$$proof"
