PYTHON ?= python3
REPLAY_THREADS ?= 2

.PHONY: quick check replay search paper

quick:
	$(PYTHON) scripts/quotient.py lean/Guard25.tm lean/Guard26.tm

check:
	lake build Guard
	lake env lean lean/Audit.lean
	$(PYTHON) scripts/quotient.py lean/Guard25.tm lean/Guard26.tm
# The proof revision precedes the manuscript. Check the edition once present.
ifneq ($(wildcard papers),)
	$(PYTHON) scripts/check_edition.py
endif

replay:
	LEAN_NUM_THREADS=$(REPLAY_THREADS) lake env leanchecker --fresh --verbose Guard

# Optional finite test of one-pair contractions; needs a C++17 compiler.
search:
	mkdir -p .lake/build/bin
	$(CXX) -O3 -std=c++17 scripts/orbit.cpp -o .lake/build/bin/orbit
	.lake/build/bin/orbit lean/Guard25.tm

paper:
	tectonic papers/guard/v1/main.tex
