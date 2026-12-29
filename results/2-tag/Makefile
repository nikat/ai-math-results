PYTHON ?= python3
REPLAY_THREADS ?= 2

.PHONY: quick check replay

quick:
	$(PYTHON) scripts/check_tag7.py

check:
	lake build
	$(PYTHON) scripts/check_tag7.py --lean

replay:
	LEAN_NUM_THREADS=$(REPLAY_THREADS) lake env leanchecker --verbose Tag7 Examples Shared Tag9 SerialTag32
	LEAN_NUM_THREADS=$(REPLAY_THREADS) lake env leanchecker --verbose ClockSpectra
