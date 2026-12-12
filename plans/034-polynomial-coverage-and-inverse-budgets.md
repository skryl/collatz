# 034 · Polynomial coverage and inverse budgets

Working plan, 12 December 2026. [Plan index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Previous plan](033-inverse-errors-and-rotation-tests.md)

## 1. Change the open coverage estimate

Use $M_X(D)$ for the fraction of positive anchors through $X$ whose next $D$ starts, including the anchor, all fail to reach one. The existing [Lean theorem](../notes/CollatzQuadratic.md) asks for decay at a specified power of $X$ at small polynomial widths. Investigate whether **any** positive power saving along an unbounded sequence would suffice for one sufficiently small fixed $\lambda>0$ with $D=\lfloor X^\lambda\rfloor$.

1. Check the representation of all paths by a smaller list of states together with odd counts. Separate the price of arranging those states from the probability of the final joint failures. Keep the number of surviving classes fixed when taking the ambient limit.
2. Review the control of many charge gaps under one biased binary input. Check near collisions, order preservation, the degree restriction on covariance estimates, the change of probability and every quantifier needed to let the number of survivors tend to infinity.
3. Test the same argument on the [normalized powers of three](../notes/CollatzPowerTest.md) with longer lists and neighborhoods. Extend to specified odd residue classes only where the conditioning estimates are uniform.
4. Look for an unconditional upper bound contradicting the resulting lower estimate. Track the exact obstruction when a method gives decay too slowly. A lower estimate assuming a counterexample is a reduction, and the upper estimate remains a separate obligation.

## 2. Quantify the inverse error in Lean

Use the [least time and numerator budgets](../notes/CollatzInverseError.md) $w_j,r_j$. For the same number of odd moves as in the current budget, absorb surplus time by initial doublings on the inverse path. Investigate the resulting bound for twice the inverse numerator.

* Prove a better estimate on $w_{j+1}-w_j$ using pairs of ternary residues with compatible choices. Check the first depths with exact arithmetic.
* Bound the number of depths through $N$ requiring more than four extra bits. Retain the powers of two in the recurrence and check the finite growth inequalities in the kernel.
* For three or fewer bits, test which consecutive inequalities can be tight on the same path. Try to prove the resulting finite recurrence for every initial budget and verify the count of good depths.

## 3. Parallel approaches and publication

Pursue sparse descriptions of parity and landing records, rare prefix tests, sharper meeting times, multiplicities of inverse paths, local densities and the power spectrum of the list. Check whether the estimates control simultaneous failures. Publish independent reviews as corrected proofs, include test inputs and reproducible checks, and distinguish formal results from paper arguments. Audit Lean dependencies on each integration and replay the resulting proof collection from a clean checkout.
