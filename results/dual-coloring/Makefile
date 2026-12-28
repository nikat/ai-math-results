PYTHON ?= python3

.PHONY: quick core lean examples check lifted replay

quick:
	$(PYTHON) -c 'import sys; sys.path.insert(0, "scripts"); from test_local_bases import thresholds; thresholds()'
	$(PYTHON) scripts/check_cost.py

core:
	$(PYTHON) scripts/test_symbolic.py
	$(PYTHON) scripts/test_formal_substitution.py
	$(PYTHON) scripts/test_basis_changes.py
	$(PYTHON) scripts/test_minimal.py

lean:
	lake build
	lake env lean -DwarningAsError=true Audit.lean

examples: lean
	lake env lean -DwarningAsError=true Examples.lean

check: quick core examples
	$(PYTHON) scripts/test_local_bases.py
	$(PYTHON) scripts/test_roots.py

lifted:
	$(PYTHON) scripts/test_lifted_bases.py

replay: check lifted
