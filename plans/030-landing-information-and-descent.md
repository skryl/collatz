# 030 · Landing information and descent

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Translation patterns](029-translation-patterns-at-all-powers.md)

## 1. Can a critical window avoid every successful landing?

The [critical law](../notes/CollatzOverview.md) predicts a positive fraction of missed windows at each fixed width coefficient if $0<h<1$. The [sharp comparison](../notes/CollatzLandingVariation.md) controls distributions of exact first landings in neighboring windows. Identical distributions may both omit every success. Concentrate on the probability of avoiding a particular set of sites, especially the basin of 1, and look for a point where its arithmetic structure forces a different law.

1. Use the full records $(y,t,q)$, including a separate failure symbol. Compare fixed shifts, shifts chosen after sampling the interval, and shifts sampled inside a larger interval. Check whether the ranked record masses are tight or instead split into many small parts. Relate these to actual coverage by one prescribed family of sites. Account for the possible failure of independence of two windows.
2. At $RH/X$ bounded above and below, study the inverse fiber of a record from its affine formula. Seek a limit for the overlap between neighboring empirical laws. Condition on elapsed counts, real location and low ternary digits. Separate the average over a prefix from a result for each prescribed prefix.
3. Seek a contradiction from a positive density of missing windows. Test whether simultaneous contour counts, arithmetic progressions, or Fourier mass forced by the failure label can exceed an upper bound. Track the width coefficients as the number of observations grows. Losing a fixed fraction of the logarithmic scale can change the answer.
4. Continue the independent inverse, harmonic, spectral, clock and formal approaches. Review and publish any new proof that rules out a proposed inference as well as positive results.

## 2. Sharpen the quantitative inputs

The [paper exponent](../notes/CollatzTritCubic.md) is $0.08027$ for descent to growing targets. It uses the Subspace Theorem and has ineffective constants. Explore the moment curve at other elapsed times. Replace numerical searches with rigorous inequalities for the entire allowed range of excess and depth. Propagate any new bound to the first-landing estimate, joint image counts and coding applications. Keep the estimates for short deadlines when a longer argument does not apply.

The [Lean exponent](../notes/CollatzTranslatedBarrier.md) is $0.0503155$ with an ordinary budget of $3968/19$ steps per bit. Seek a larger verified exponent or a shorter verified deadline, with all proof dependencies checked. Revisit the loss at each step of the argument.

* Separate the cost of a high pair of segments from the cost of matching the remaining residues. Test the two tilts, the fourth moment weights, a finer division of the possible differences, and the dependence of the entropy loss on the segment heights.
* Look for additional dates yielding separation and more choices of disjoint segments. Preserve the uniformity in the starting interval and note all losses from summing over records.
* Reoptimize the rank schedule across scales. Try to bound a descent failure directly from its first bad passage, without requiring all blocks to meet the same deterministic time budget. Check integer rounding, the finite set of small ranks and the final conversion from shortcut to ordinary time.
* Transfer the improvements to any earlier criterion whose hypotheses are still met, especially the tests for the least bad ceiling and critical coverage.

## 3. Acceptance

Prove the bounds in the claimed regime and distinguish pointwise, averaged and conditional statements. Seek two independent reviews for new paper arguments and include reproducible checks for finite inequalities. For formal milestones run the full local build, audit the statement and dependencies, rebuild a published commit from source and replay in a fresh kernel. Keep a short summary of what remains open. The final standard is an assumption-free Lean theorem for all positive ordinary starts, with only the standard foundational axioms.
