# 035 · Sparse lists and the cost of coverage

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Previous plan](034-polynomial-coverage-and-inverse-budgets.md)

## 1. Pursue an unconditional upper estimate

The [stronger reduction](../notes/CollatzCoverageRate.md) asks for fewer than $2^{m^3-m}$ misses among $2^{m^3}$ anchors, for arbitrarily large $m$, using windows of length $2^{m^2}$ or only $1+m^2$ normalized powers of three. For small fixed polynomial widths any fixed power saving would suffice. Work on upper estimates by controlling the concentration of rotation averages, the distribution of parities in separated time intervals and rare binary samples.

* Separate estimates for approaching a slowly growing target from those for actually hitting one. Track dependence on the number of samples, the window length and the deadline.
* Compare the probability of steering all paths to one state with the cost of leaving several states. Seek a route to the small coefficient in the paper theorem that avoids an assumption of independence.
* Investigate whether the first-visit and inverse trace estimates can control rare exceptions, including possible cycles and divergent paths. Test proposed statements on large convergent excursions.

## 2. Make the arithmetic loss explicit in Lean

Write $r_j$ for the [uniform inverse bit budget](../notes/CollatzInverseError.md) and $p_j=\lfloor\log_2 3^j\rfloor$. For all normalized probes with $j\le J$, determine the least common extra time $w$ that satisfies $r_j\le w+p_j$ simultaneously. Prove its leading constant and state exactly which optimality claim this supports.

1. Use [the aligned transfer](../notes/CollatzPowerTest.md) with the improved budget. Extend the comparison to larger collections of nearby units wherever the same interval controls them.
2. Deduce finite power-list tests in the regime $L=m^3$, $J=m^2$ from the formal quadratic lower bound. Expose the constant in the exponent in terms of the input theorem. Identify the remaining difference from the fixed factor $2^m$ on paper.
3. Express the precise strengthening still needed for the two integer tests. Check if the argument works with smaller lists, shifts, or varying coefficients. Verify finite computations and audit the ordinary Collatz conclusion.

## 3. Independent work and verification

Continue the separate investigations of spectra, residue classes, inverse multiplicities, descent and component masses. Integrate reviewed arguments with their sources. Record failed approaches where they expose a real obstruction. Keep the distinction between a formal theorem, a paper proof and a computational observation throughout the repository. Rebuild from a clean archive and replay the integrated Lean proofs.
