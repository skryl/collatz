# 010 · Sharp clocks and finite coverage in Lean

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Previous plan](009-short-windows-and-hitting-times.md)

## 1. Put a deadline on the original reduction

Complete the finite-time part of plan 009. For any fixed ordinary target, compare unlimited visits with visits by a linear multiple of the bit length of the sample. Start from the [uniform passage argument](../notes/CollatzUniformPassage.md), sharpen the conversion from shortcut time to ordinary time using the odd count, and allow a finite tail from bounded states. Transfer to subcritical windows and to an equivalence at critical widths. Distinguish the fixed deadline at a given sample size from an orbit-dependent deadline.

## 2. Seek the sharp transition for finite visits

The [paper argument](../notes/CollatzDensityClocks.md) suggests a much more precise limit. Work with the natural mean $h$ of a binary label invariant above a fixed threshold. On the labeled inputs let a clock increase by $a+b(n\bmod2)$ when prepending one shortcut step above that threshold. Include the shortcut, ordinary and odd clocks. Zero weight is assigned to unsuccessful inputs.

* Strengthen the Lean progression estimate to carry the count of odd inputs jointly with the endpoint. Recover the effect of the extra comparison steps on both sides. Prove a recurrence for bounded tests of the clock, including the short initial intervals, incomplete periods and exceptional parity words.
* With $x$ the sample bit length, $\alpha=\log_2 3$, $d=1-\alpha/2$, target a normal limit at center $c x$ with $c=(a+b/2)/d$ and variance $(b+\alpha c)^2x/(4d)$. Compare trigonometric averages with their Gaussian values. Track the covariance between the odd count and the size of the remaining sample.
* Sum the comparison errors over decreasing ranks. Handle the bounded final ranks by convergence of the densities and continuity at zero frequency. Prove the characteristic function limit in Lean and derive a distributional statement using the pinned Mathlib. Include the case of zero mass.
* Apply the result to the threshold for finite-time coverage. Record the ordinary and shortcut constants separately and check all quantifiers in the ordinary map. Keep the problem of proving $h=1$ explicit throughout.

## 3. Continue the coverage estimates in parallel

Review the proposed survival bounds for any fixed number of classes, the role of the order of their odd counts and the criteria for positive pattern frequencies. Test the proposed finite procedure for crossing or merging two selected classes. Investigate what the resulting patterns would force in an actual counterexample. Continue the independent work on first landings, inverse counts, modular routing and cycle constraints from plan 009.

## Verification

Publish milestones with exact finite checks, distinguish Lean results from paper arguments and rerun the axiom audit on the imported library. Rebuild the reports and include the new source and result links in the index.
