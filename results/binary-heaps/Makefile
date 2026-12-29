DIR := experiments/average-case
PYTHON ?= python3
.DEFAULT_GOAL := quick
.PHONY: prefixes radix payload quick check replay recompute audit lean charges deficits sparse kernel

lean:
	lake build


quick:
	cd $(DIR) && $(PYTHON) check_shape.py && $(PYTHON) check_early.py && $(PYTHON) target.py && $(PYTHON) analytic.py && $(PYTHON) refine.py sum

check: quick lean
	$(PYTHON) checks/lower_projection.py
	$(PYTHON) checks/pending_cutoff.py
	lake env lean --run checks/GridReplay.lean
	lake env lean --run checks/FifteenReplay.lean
	cd $(DIR) && $(PYTHON) audit_numbers.py . sum

replay: quick
	cd $(DIR) && $(PYTHON) complete.py
	cd $(DIR) && $(PYTHON) audit_local.py > local.tmp && cmp local.tmp audit_local.log && rm local.tmp
	cd $(DIR) && $(PYTHON) builder.py && $(PYTHON) check.py && $(PYTHON) check_rotation.py && $(PYTHON) check_paths.py && $(PYTHON) check_laws.py && $(PYTHON) check_first.py

recompute: replay
	cd $(DIR) && $(PYTHON) bound.py --base > base.tmp && cmp base.tmp base.log && rm base.tmp
	cd $(DIR) && $(PYTHON) bound.py > bound.tmp && cmp bound.tmp bound.log && rm bound.tmp
	cd $(DIR) && $(PYTHON) adaptive_exact.py > adaptive.tmp && cmp adaptive.tmp adaptive.log && rm adaptive.tmp
	cd $(DIR) && $(PYTHON) upper.py --control > control.tmp && cmp control.tmp control.log && rm control.tmp
	cd $(DIR) && $(PYTHON) first.py > first.tmp && cmp first.tmp first.log && rm first.tmp
	cd $(DIR) && $(PYTHON) upper.py > upper.tmp && cmp upper.tmp upper.log && rm upper.tmp
	cd $(DIR) && set -e && for part in base adaptive merges first; do \
		$(PYTHON) refine.py $$part > refined-$$part.tmp && cmp refined-$$part.tmp refined-$$part.log && rm refined-$$part.tmp || exit 1; \
	done
	cd $(DIR) && $(PYTHON) refine.py sum > refined.tmp && cmp refined.tmp refined.log && rm refined.tmp
	cd $(DIR) && $(PYTHON) analytic.py > analytic.tmp && cmp analytic.tmp analytic.log && rm analytic.tmp

audit:
	cd $(DIR) && $(PYTHON) audit_caps.py . > caps.tmp && cmp caps.tmp audit_caps.log && rm caps.tmp
	cd $(DIR) && set -e && for part in base adaptive merges first sum; do \
		$(PYTHON) audit_numbers.py . $$part; \
	done

charges:
	@set -e; work=$$(mktemp -d ./terms.XXXXXX); trap 'rm -rf "$$work"' EXIT; \
	for part in Base Adaptive Merges First; do \
		tag=$$(printf '%s' "$$part" | tr '[:upper:]' '[:lower:]'); \
		(cd $(DIR) && $(PYTHON) export_charges.py "$$tag") > "$$work/log"; \
		$(PYTHON) $(DIR)/render_charges.py < "$$work/log" > "$$work/row"; \
		cmp "$$work/row" "HeapBounds/Cells$$part.lean"; \
		echo "Matched $$tag"; \
	done

deficits: lean
	lake env lean -s 65536 --run checks/Deficits.lean

sparse: lean
	lake env $(PYTHON) checks/check_sparse.py

kernel: lean
	lake env $(PYTHON) checks/replay_kernel.py

radix:
	@set -e; work=$$(mktemp -d ./radix.XXXXXX); trap 'rm -rf "$$work"' EXIT; \
		$(PYTHON) checks/render_radix.py "$$work"; \
		for file in "$$work"/Grid*.lean; do cmp "$$file" "HeapBounds/$${file##*/}"; done; \
		echo "Matched all routing checkpoints"

payload:
	@set -e; work=$$(mktemp -d ./payload.XXXXXX); trap 'rm -rf "$$work"' EXIT; \
		for part in Grid Base Adaptive Merges First; do \
			tag=$$(printf '%s' "$$part" | tr '[:upper:]' '[:lower:]'); \
			(cd $(DIR) && $(PYTHON) render_payload.py "$$tag") > "$$work/file"; \
			cmp "$$work/file" "HeapBounds/Charge$$part.lean"; \
			echo "Matched $$tag"; \
		done

prefixes:
	@set -e; work=$$(mktemp -d ./prefix.XXXXXX); trap 'rm -rf "$$work"' EXIT; \
		$(PYTHON) $(DIR)/render_prefix.py "$$work"; \
		for file in "$$work"/Prefix*.lean; do cmp "$$file" "HeapBounds/$${file##*/}"; done; \
		echo "Matched all prefix schedules"
