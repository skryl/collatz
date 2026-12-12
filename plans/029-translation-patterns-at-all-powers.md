# 029 · Translation patterns at all power widths

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Prior work on dilations and sums](028-dilations-sums-and-coverage.md)

## 1. Coverage target

Let $f$ be the indicator of reaching 1, or its complement, of mean $h$. For integers $H=X^{\lambda+o(1)}$ and $M$ uniform in $[X,2X)$ write
$$
        A(M)=H^{-1}\sum_{n<H} f(M+n),\qquad
        B(M)=H^{-1}\sum_{n<H}\prod_{i=1}^m f(M+n+D_i).
$$
Here $0\le n<H$ and the fixed number of integer offsets $D_i=O(H)$ may depend arbitrarily on $X$. They must be chosen before sampling the anchor. The [one-step proof](../notes/CollatzAllShifts.md) gives $\mathbb E(A^m-B)_+\to0$ for $0<\lambda\le d=1-(\log_2 3)/2$. Seek this estimate for **every** $0<\lambda<1$, and sharp constants for global agreement when the shifts have a common binary prefix.

Use both colors. Test arbitrary prescribed spacings, arithmetic progressions, and simultaneous missed windows. Distinguish the density of monochromatic patterns from the probability that a window contains no success. Fixed-order lower bounds do not directly yield the upper bound needed for [the critical coverage criterion](../notes/CollatzOverview.md).

## 2. Let the dependence change between stages

At each depth record the centered cumulative odd counts at the different starts. Two starts at the same centered position need not merge when the offset is still large. Avoid imposing either immediate absorption or permanent independence.

1. Estimate the conditional law of a finite list of counts on a short random translation using two copies. Try a martingale of conditional expectations of a Lipschitz function of the terminal positions. Show its value is determined up to vanishing error by the current time and counts, uniformly on the macroscopic scale. Control the cross terms even at singular covariance matrices.
2. Keep a deterministic transition law at each stage, allowed to depend on the shifts and on the height. Prove a lower bound when tested against a product of one common nonnegative function by the independent heat equation. Include unequal initial positions. Keep errors uniform over compact sets of positions.
3. Carry this transition through the descent of [smooth curves](../notes/CollatzCurves.md) and [digit conditions](../notes/CollatzPrefixPatterns.md). Test against the lower profile after freezing the shifts. Keep the full transition until the remaining offsets become small on average. Then use the heat inequality backwards from the common test.
4. Prove the corresponding comparison with the actual local average by using a one-coordinate identity and Jensen. Take the depth close to $\lambda$ only at the end. If the shifts have a common binary divisor, use a shared first stage. Prove sharpness by averaging permissible choices of offsets.

## 3. Look for an obstruction under a counterexample

Investigate which relative shifts force stronger agreement or asymptotic independence. Compare the result with the [ordinary](../notes/CollatzSpectrum.md) and [angular](../notes/CollatzDilation.md) Fourier laws, the [mixed pattern exclusions](../notes/CollatzPatterns.md) and the [critical window law](../notes/CollatzOverview.md). Seek a family whose density would violate a deterministic orbit constraint under $0<h<1$. Test conditioning on hidden or observed digits and possible biases from long parity prefixes.

Continue the independent passage, inverse, spectral and formal approaches of the full program in parallel. A secondary Lean target is a quantitative inequality for the average over two-summand tests, using the [verified Fourier estimate](../formal/Collatz/AdditiveFourier.lean). Keep this separate from the paper statement at every prescribed sum.

## 4. Verification and limits

Check the order of the height, mesh and tail limits, all period errors, dependence on the anchor, and any use of conditional independence. Seek independent review for each new paper argument. Run the Lean build, dependency audit and fresh replay for formal changes. Compare any finite counts against a separate direct enumeration. The goal remains a Lean proof that every positive start reaches 1, with all inputs checked.
