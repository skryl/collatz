PYTHON ?= python3
LEAN ?= lean
CXX ?= c++

.PHONY: check check-lean

check:
	$(PYTHON) checks/verify_four_levels.py
	$(PYTHON) checks/verify_fusion_bounds.py
	$(PYTHON) checks/verify_fast_count.py
	$(PYTHON) checks/verify_threshold_projection.py
	$(PYTHON) checks/verify_fast_window_barrier.py
	$(PYTHON) checks/verify_extended_odd_gaps.py 10 20 30 40 50 --seed-cap 32768
	@set -eu; binary=$$(mktemp); trap 'rm -f "$$binary"' EXIT; \
	  $(CXX) -std=c++17 -O2 checks/verify_capacity_lower.cpp -o "$$binary"; \
	  "$$binary"

check-lean:
	$(LEAN) --trust=0 -DwarningAsError=true formal/CollatzClockLift.lean
	$(LEAN) --trust=0 -DwarningAsError=true formal/CollatzParityInterceptMean.lean
	$(LEAN) --trust=0 -DwarningAsError=true formal/CollatzThresholdProjection.lean
	$(LEAN) --trust=0 -DwarningAsError=true formal/WeightedBlock.lean
