# 025 · Coverage and effective passage estimates

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Adaptive descent](012-adaptive-descent-and-finite-window-law.md) · [Quadratic coverage](013-quadratic-coverage-and-sparse-tests.md)

## 1. Bound the chance of missing an entire window

Follow the critical-width profile from [the overview](../notes/CollatzOverview.md) into the range where the normalized logarithmic width $A_X=\log_2 D/\sqrt{\log_2 X}$ is unbounded. First seek finite bounds on the profile by controlling the dependence between gaps in coalescing motions. Then obtain quantitative angular concentration and control the cost of simultaneously sampling many paths. Keep estimates for a fixed width separate from estimates along a growing schedule. Test whether the resulting bounds can force the critical miss probability to vanish, or contradict the [quadratic lower bound](../notes/CollatzQuadratic.md) at wider scales.

Independently characterize the possible local partitions of surviving paths in short windows. Investigate whether one partition of positive probability forces others by following a finite sequence of charge changes and mergers. Check every prescribed transition against the integer rules, and the use of large-gap limits against the possibility of early collisions.

## 2. Push the power saving beyond its current range

Combine estimates for shifted correlations and use the actual shifts of the geometric gaps in [the ternary moment](../notes/CollatzTernaryFourth.md). Verify the integer inequalities, transfer the improved exponent to [passage and landing probabilities](../notes/CollatzDeadline.md), and bound the number of possible endpoints of all starts in a short interval. Apply this to finite tests of the conjecture. Identify precisely where the Subspace Theorem is used.

Seek an elementary proof of a strict power gain over the binary entropy threshold $1-H_2(\log_3 2)$. Test whether variable cuts, estimates at several scales, or counting exceptional approximations can supply the separation required by the [barrier argument](../notes/CollatzStrongBarrier.md). Independently sharpen the formal descent theorem and the formal criteria for sparse exceptional sets. Use only proven inputs in each unconditional statement.

## 3. Evaluate progress against the full target

Pursue the independent inverse, phase, survival, coding and trajectory approaches in the full program. Bring checked results into the proof collection, including the outstanding work on first visits and separate tests for cycles and escape. Record which improvements concern an enlarged target, a growing window or a finite computation. An upper bound at a fixed critical width that excludes every positive miss rate, or another proof of the [ordinary theorem](001-full-collatz-conjecture.md), is still required. Audit Lean declarations, rerun numerical checks, verify sources and publish reviewed milestones with their limitations.
