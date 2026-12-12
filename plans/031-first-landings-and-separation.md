# 031 · First landings, label patterns and separation

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Previous plan](030-landing-information-and-descent.md)

## 1. Lead with the missing coverage bound

The unresolved assertion is that a sliding window at some fixed multiple of the critical logarithmic width contains a convergent start for almost every anchor, at least along a subsequence. Keep the independent approaches active. A decay estimate that only holds when that multiple tends to infinity does not suffice. Use the [critical law](../notes/CollatzOverview.md) to identify exactly which additional arithmetic input a proof would have to use.

1. Determine the number and size of the classes of equal first-landing records. Compare the ranked masses, the mass carried by a sampled start, and the fraction of a window needed to see a given label. Include landings that never occur. Connect the law of two sampled subwindows to the probability that their label sets both miss one prescribed component.
2. At the critical scale and above it, minimize the number of probes needed to find a convergent start. Separate fixed choices from choices made after seeing the orbit data. Identify which assertions hold for every anchor, which require averaging over the anchor, and which would require a new bound on the exceptional set. Check that random probes never outperform the entire window.
3. Attack a failure label using several scales at once. Test the consequences of a label being constant on a long run under translations, progressions, dilations and inverse branches. Seek an inequality specific to one component or one periodic class. A comparison valid after exchanging the success and failure labels needs a separate argument to break that symmetry.
4. Continue spectral and inverse estimates independently. Seek strict savings against the counts forced by the window law. Record any obstruction to converting an average over records to control on every record.

## 2. Shorten the separation argument

The [stopped-block proof](../notes/CollatzStoppedBlocks.md) isolates three numerical losses. Change the ratio of the full rank to the width of a block. Improve the common factor available in the two Padé coefficients and keep track of the divisibility and the size of the remaining discrepancy at the same time. Validate every integer comparison. Aim for one parameterized Lean proof of the selection and summation steps, retaining the simpler independent bound.

1. Use carries in the two binomial sums to find a simultaneous divisor coprime to three. Account for repeated primes. Prove a sufficient lower bound using explicit factorial inequalities, including small ranges.
2. Keep separate budgets for the primitive pair at each end of a string of close multiples. Determine a finite set of coefficient choices covering the entire range. Check both signs of the discrepancy.
3. Feed the improved ratio into the [ternary fourth moment](../notes/CollatzFiniteTrit.md), the slope price and the schedule. Transfer a verified gain to first landings, the translated image, terminal components and inverse tests. Preserve earlier deadlines if they require a different calculation.
4. Independently pursue the stronger paper bound and determine which external separation estimates still prevent a formal transfer. Compare like quantifiers and track ineffective constants explicitly.

## 3. Acceptance and publication

Include an explanation of the main argument, a reproducible certificate for each finite search, and a statement of the remaining gap. Seek two independent readings of the new paper arguments. Build the Lean library, recheck the mathematical statement with the ordinary map expanded where appropriate, audit dependencies, rebuild the published source in a separate directory and run a fresh kernel replay. The final target stays an unconditional ordinary Collatz theorem on every positive input.
