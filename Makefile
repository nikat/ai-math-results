PYTHON ?= python3
TOPICS := $(patsubst %/Makefile,%,$(wildcard results/*/Makefile))

.PHONY: quick check replay indexes collection

# Run the same target in every topic.
quick check replay:
	@set -e; for topic in $(TOPICS); do echo "== $$topic"; $(MAKE) -C $$topic $@; done

indexes:
	$(PYTHON) .github/scripts/indexes.py

collection:
	$(PYTHON) .github/scripts/check_collection.py
