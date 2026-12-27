PYTHON ?= python3
REPLAY_THREADS ?= 2
TAGS = results/2-tag

.PHONY: quick check replay indexes collection

quick:
	cd $(TAGS) && $(PYTHON) scripts/check_tag7.py

check:
	cd $(TAGS) && lake build
	cd $(TAGS) && $(PYTHON) scripts/check_tag7.py --lean

replay:
	cd $(TAGS) && LEAN_NUM_THREADS=$(REPLAY_THREADS) lake env leanchecker --verbose Tag7 Examples Shared Tag9

indexes:
	$(PYTHON) .github/scripts/indexes.py

collection:
	$(PYTHON) .github/scripts/check_collection.py
