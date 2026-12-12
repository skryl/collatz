# 003 · Fair binary digits and critical mergers in Lean

Working plan, 12 December 2026, implementing [Phase 2 of plan 001](001-full-collatz-conjecture.md). [Index](README.md)

## Goal

Remove the arithmetic transfer and merger hypotheses from [the conditional theorem](../formal/Collatz/Coverage.lean). Keep the remaining fixed-coefficient window estimate visible. This work can proceed independently of the research on proving that estimate.

## Finite probability and pair estimates

1. Work on complete finite binary trees. Average over the next fair bit and compose averages over disjoint groups of bits. Prove identities for sums, first visits, nonnegative drift bounds and truncation at a boundary. Connect this model with the [binary lifting lemmas](../formal/Collatz/Parity.lean).
2. Use the [pair process](../notes/CollatzFairPairProof.md) with odd-count difference $k$, signed offset $c$ and normalized offset $z=c/3^k$. Check the one-step transition table against integer trajectories. Prove contraction of the square-root moment and the one-step bound on the second moment of the gap.
3. Prove an upper bound on expected holding times using $v_2(3^k-1)$. Bound sums of these valuations on initial and translated intervals. Use a correction depending on the residual holding time so estimates for the embedded fair walk can be proved one binary step at a time.
4. Bound the expected visits to level zero before absorption. Use an exponentially weighted offset moment and a concave correction in $k$. For the remaining bounded set of offsets, exhibit words forcing fusion. A sum of survival probabilities over a fixed number of steps can pay for these visits by telescoping.
5. Stop at absorption or level $H$. Bound the probability of reaching $H$ and the time spent below it. Optimize with $H$ of order $\sqrt t$. For initial gap zero use the moment contraction during an initial segment to get the sharper logarithmic dependence on $|c|$.

## Uniform prefix transfer

Compare a progression of step $3^g$ with its nearby translates using the pair bound at gap zero. Sum over all translates to compare the progression with a long consecutive interval. Handle incomplete binary periods and the initial endpoint explicitly. In the definition of [UniformPrefixTransfer](../formal/Collatz/Reduction.lean), choose the fixed denominator $q$ large enough for the error to be smaller than a fixed fraction of the assumed lower density. This application only needs a constant positive fraction.

## Merger abundance

1. At the first time the affine slope drops below the reciprocal of the block length, count possible classes by time, odd count and integer endpoint. Control the number of late paths by a binomial tail.
2. Sort surviving classes by count, use the offset contraction on a fresh group of bits, and sum the pair estimate over adjacent classes. Repeat at the scales in the [block proof](../notes/CollatzFairPairProof.md) until the expected number of distinct classes is bounded in terms of the fixed width coefficient.
3. For a pair at gap at most $K\sqrt N$, divide the descent into a fixed number of stages. Stop each stage at a lower or upper level, bounding the expected time by the local valuation sum. With positive probability the pair reaches zero in the available time. Finish by the equal-count estimate. Track offsets at stage boundaries.
4. Reduce a bounded number of classes one pair at a time. At each step use concentration to retain bounded gaps and offsets on an event of positive probability. Transfer from the uniform binary model to positive anchors. Check the floors in the critical width and prefix length.

## Verification and scope

Check intermediate theorems against both the trajectory definitions and finite examples. Build with warnings as errors, audit dependencies and replay proofs. Record any remaining hypotheses by name. These estimates would link failure density to a positive missed fraction at every fixed coefficient. A proof of universal convergence still requires a contradictory upper bound or another independent argument. Continue the parallel research in plan 001, and keep mathematical manuscripts and formalized statements distinct.
