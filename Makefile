PYTHON ?= python3
LEAN ?= lean
LAKE ?= lake
CXX ?= c++

.PHONY: check check-lean check-std replay-lean status check-status

check: check-status
	$(PYTHON) checks/verify_coverage.py
	$(PYTHON) checks/verify_fair.py
	$(PYTHON) checks/verify_trace.py
	$(PYTHON) checks/verify_compressed.py
	$(PYTHON) checks/verify_images.py
	$(PYTHON) checks/verify_bias.py
	$(PYTHON) checks/verify_short_bias.py
	$(PYTHON) checks/verify_phases.py
	$(PYTHON) checks/verify_intersections.py
	$(PYTHON) checks/verify_timed_pairs.py
	$(PYTHON) checks/verify_single_clock.py
	$(PYTHON) checks/verify_cuts.py
	$(PYTHON) checks/verify_clock_grid.py
	$(PYTHON) checks/verify_moving_cuts.py
	$(PYTHON) checks/verify_residual_bounds.py
	$(PYTHON) checks/verify_drop.py
	$(PYTHON) checks/verify_cut_tail_strong.py
	$(PYTHON) checks/verify_residual_walk.py
	$(PYTHON) checks/verify_source_launch.py
	$(PYTHON) checks/verify_inverse_correction.py
	@set -eu; binary=$$(mktemp); trap 'unlink "$$binary"' EXIT; \
	  $(CXX) -std=c++17 -O3 checks/verify_inverse_descent.cpp -o "$$binary"; \
	  "$$binary"
	CXX="$(CXX)" $(PYTHON) checks/verify_harmonic.py
	$(PYTHON) checks/verify_quadratic.py
	@set -eu; binary=$$(mktemp); trap 'rm -f "$$binary"' EXIT; \
	  $(CXX) -std=c++17 -O3 checks/verify_cubic.cpp -o "$$binary"; \
	  "$$binary"
	$(PYTHON) checks/verify_descent.py
	$(PYTHON) checks/verify_adaptive.py
	$(PYTHON) checks/verify_elementary_barrier.py
	$(PYTHON) checks/verify_four_sharp.py
	$(PYTHON) checks/verify_translated_barrier.py
	$(PYTHON) checks/verify_trit_table.py
	$(PYTHON) checks/verify_additive.py
	$(PYTHON) checks/verify_clock_pairs.py
	$(PYTHON) checks/verify_records.py
	$(PYTHON) checks/factorial_slide.py
	$(PYTHON) checks/euclidean_slide.py
	$(PYTHON) checks/verify_carries.py
	@set -eu; binary=$$(mktemp); trap 'rm -f "$$binary"' EXIT; \
	  $(CXX) -std=c++17 -O2 checks/verify_inverse_error.cpp -o "$$binary"; \
	  "$$binary" 12
	@set -eu; report=$$(mktemp); trap 'rm -f "$$report"' EXIT; \
	  $(PYTHON) checks/verify_power_list.py > "$$report"; \
	  diff -u checks/results/power_list.txt "$$report"; cat "$$report"
	@set -eu; report=$$(mktemp); trap 'rm -f "$$report"' EXIT; \
	  for name in inverse_gap three_bits sparse_samples; do \
	    $(PYTHON) checks/verify_$$name.py > "$$report"; \
	    diff -u checks/results/$$name.txt "$$report"; cat "$$report"; \
	  done
	$(PYTHON) checks/verify_finite_slope.py
	$(PYTHON) checks/verify_carry_return.py
	$(PYTHON) checks/verify_long_clocks.py
	$(PYTHON) checks/verify_digits.py
	$(PYTHON) checks/verify_means.py
	$(PYTHON) checks/verify_deadlines.py
	$(PYTHON) checks/verify_clocks.py
	$(PYTHON) checks/verify_clock_windows.py
	$(PYTHON) checks/verify_branches.py
	$(PYTHON) checks/verify_splits.py
	@set -eu; binary=$$(mktemp); trap 'rm -f "$$binary"' EXIT; \
	  $(CXX) -std=c++17 -O2 checks/verify_short.cpp -o "$$binary"; \
	  "$$binary"
	@set -eu; binary=$$(mktemp); report=$$(mktemp); trap 'rm -f "$$binary" "$$report"' EXIT; \
	  $(CXX) -std=c++17 -O3 -pedantic -Wall -Wextra -Werror checks/verify_biased_motion.cpp -o "$$binary"; \
	  "$$binary" > "$$report"; diff -u checks/results/biased_motion.txt "$$report"; cat "$$report"
	$(PYTHON) checks/verify_four_levels.py
	$(PYTHON) checks/verify_fusion_bounds.py
	$(PYTHON) checks/verify_fast_count.py
	$(PYTHON) checks/verify_threshold_projection.py
	$(PYTHON) checks/verify_fast_window_barrier.py
	$(PYTHON) checks/verify_extended_odd_gaps.py 10 20 30 40 50 --seed-cap 32768
	@set -eu; binary=$$(mktemp); trap 'rm -f "$$binary"' EXIT; \
	  $(CXX) -std=c++17 -O2 checks/verify_capacity_lower.cpp -o "$$binary"; \
	  "$$binary"

.PHONY: check-clock-excursions
check-clock-excursions:
	@set -eu; report=$$(mktemp); trap 'rm -f "$$report"' EXIT; \
	  $(PYTHON) -u checks/verify_clock_excursions.py > "$$report"; \
	  diff -u checks/results/clock_excursions.txt "$$report"; cat "$$report"

.PHONY: check-power-cubic
check-power-cubic:
	@set -eu; binary=$$(mktemp); report=$$(mktemp); trap 'rm -f "$$binary" "$$report"' EXIT; \
	  $(CXX) -std=c++17 -O3 checks/verify_power_cubic.cpp -o "$$binary"; \
	  "$$binary" > "$$report"; \
	  diff -u checks/results/power_cubic.txt "$$report"; cat "$$report"

.PHONY: check-inverse-error
check-inverse-error:
	@set -eu; binary=$$(mktemp); report=$$(mktemp); trap 'rm -f "$$binary" "$$report"' EXIT; \
	  $(CXX) -std=c++17 -O3 checks/verify_inverse_error.cpp -o "$$binary"; \
	  "$$binary" 18 > "$$report"; \
	  diff -u checks/results/inverse_error.txt "$$report"; cat "$$report"

.PHONY: check-passage
check-passage:
	$(PYTHON) checks/verify_binary_barrier.py
	$(PYTHON) checks/verify_ternary_fourth.py
	$(PYTHON) checks/verify_barrier_shifts.py
	$(PYTHON) checks/verify_modulation.py
	$(PYTHON) checks/verify_barrier_rates.py
	$(PYTHON) checks/verify_compression.py
	$(PYTHON) checks/verify_mixed.py
	$(PYTHON) checks/verify_projection.py
	$(PYTHON) checks/verify_midpoint.py
	$(PYTHON) checks/verify_conditional_barrier.py
	$(PYTHON) checks/verify_conditional_compression.py
	$(PYTHON) checks/verify_balanced_stopping.py
	$(PYTHON) checks/verify_sorted_fragments.py
	$(PYTHON) checks/verify_fractional_barrier.py
	$(PYTHON) checks/verify_endpoint.py
	$(PYTHON) checks/verify_weighted_budget.py
	@set -eu; binary=$$(mktemp); trap 'rm -f "$$binary"' EXIT; \
	  $(CXX) -std=c++17 -O3 checks/verify_trit_cubic.cpp -o "$$binary"; \
	  "$$binary"
	$(PYTHON) checks/verify_trit_rates.py
	$(PYTHON) checks/verify_excursions.py

.PHONY: check-profile
check-profile:
	$(PYTHON) checks/verify_angular.py
	$(PYTHON) checks/verify_pair_constant.py
	$(PYTHON) checks/verify_inverse_gain.py
	@set -eu; binary=$$(mktemp); trap 'rm -f "$$binary"' EXIT; \
	  $(CXX) -std=c++17 -O3 -fopenmp checks/verify_inverse_window.cpp -o "$$binary"; \
	  export OMP_NUM_THREADS=$${OMP_NUM_THREADS:-2}; \
	  "$$binary" 16 5612600; "$$binary" 18 5645830

check-std:
	$(LEAN) --trust=0 -DwarningAsError=true formal/CollatzClockLift.lean
	$(LEAN) --trust=0 -DwarningAsError=true formal/CollatzParityInterceptMean.lean
	$(LEAN) --trust=0 -DwarningAsError=true formal/CollatzThresholdProjection.lean
	$(LEAN) --trust=0 -DwarningAsError=true formal/WeightedBlock.lean

check-lean: check-std
	$(LAKE) build Collatz
	$(LAKE) env $(LEAN) --trust=0 -DwarningAsError=true formal/Audit.lean

replay-lean: check-lean
	$(LAKE) env leanchecker --fresh Collatz

status:
	$(PYTHON) tools/build_status.py

check-status:
	$(PYTHON) tools/build_status.py --check
