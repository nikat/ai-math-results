PYTHON ?= python3

.PHONY: quick check replay verify
quick:
	$(PYTHON) scripts/check_mixed.py

check: quick
	$(PYTHON) scripts/check_rates.py
	$(PYTHON) scripts/check_constants.py
	$(PYTHON) scripts/check_power_decomposition.py

replay:
	lake build
	lake env lean lean/Audit.lean
	lake env lean lean/Smoke.lean
	lake env lean lean/ProjectAudit.lean

verify: replay check
