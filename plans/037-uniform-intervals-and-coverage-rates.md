# 037 · Every interval, average misses and formal dependencies

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Power lists](035-sparse-lists-and-the-cost-of-coverage.md)

## 1. Improve spatial coverage

The [current estimate](../notes/CollatzReplicas.md) saves a power of $\log X$ in the missed fraction $M_X(D)$ when $D=X^\lambda$ at any fixed positive $\lambda$. For small fixed $\lambda$ the [paper reduction](../notes/CollatzCoverageRate.md) asks for any power of $X$ on a subsequence. Lead with this gap.

1. Try to extend the simultaneous estimates below the current error level. Test tail, conditional and concentration arguments at the relevant failure probability. Keep track of the quantitative losses when the number of probes grows.
2. For the alternative route through **every** location, the [new result](../notes/CollatzAnyLog.md) gives one fast start at widths $X/(\log X)^B$ for any fixed $B$. Determine the visiting fraction and the first-visit laws for these intervals. Investigate growing $B$ and identify the obstruction to any fixed polynomial saving in the width.
3. Develop the [sparse approximations](../notes/CollatzSparseTail.md) for classes of tests that can detect an entire missed window. Test any proposed cancellation against the behavior of arbitrary invariant labels and distinguish locations, budgets and component assumptions.

## 2. Advance the formal proof

Keep the ordinary all-positive-integers statement as the target. Finish the [arithmetic part of plan 035](035-sparse-lists-and-the-cost-of-coverage.md). Seek formal proofs of the new finite spectral identities, analytic comparison rules and transfer of candidate upper estimates. Give shorter independent arguments priority where they remove the need to formalize a large external theorem.

Maintain parallel work on inverse errors, clock and descent bounds and terminal masses. For every claimed result specify the status of each nonformal input. Test finite identities independently of the prediction, including boundary cases. Run the Lean axiom audit and independent kernel replays for the integrated results.

## 3. Record results

Update the [research record](../notes/CollatzResearchRecord.md), [sources](../SOURCES.md), reports and [public proof tracker](https://skryl.github.io/collatz/). Preserve earlier results with their original hypotheses. Document which estimate remains out of reach and which quantitative improvements would change the implication for Collatz. Publish reviewed results to the main branch and refresh the GitHub Pages snapshot.
