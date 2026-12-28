PYTHON ?= python3
REPLAY_THREADS ?= 2

.PHONY: quick check replay paper single-paper

quick:
	$(PYTHON) scripts/check_single.py

check:
	lake build HartBasis SingleLaw
	lake env lean lean/Audit.lean
	$(MAKE) quick

replay:
	LEAN_NUM_THREADS=$(REPLAY_THREADS) lake env leanchecker --verbose HartBasis SingleLaw

paper single-paper:
	tectonic papers/single-law/v1/main.tex
