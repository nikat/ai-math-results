.PHONY: quick check replay

quick:
	python3 scripts/count.py

check:
	lake build
	lake env lean Example.lean
	lake env lean Regression.lean
	python3 scripts/count.py

replay:
	lake env lean --run Replay.lean
