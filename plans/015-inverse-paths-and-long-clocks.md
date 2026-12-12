# 015 · From the inverse threshold to long finite stopping times

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Previous plan](014-parity-and-translated-images.md)

## 1. Check the exact inverse threshold in the repository

Integrate the formal results of [plan 013](013-quadratic-coverage-and-sparse-tests.md) for the [finite inverse cost argument](../notes/CollatzFiniteSlope.md). Audit the definition of a legal path, including the terminal unit condition. Check the least uniform cost, the rational cut, strict finite lower bounds, existence and uniqueness of the root $\kappa>1$ of
$$
        \kappa\log\kappa-(\kappa-1)\log(\kappa-1)=\log3
$$
and the limiting ratio. Document the differences between the finite paper proof and the Lean proof. Seek a further Lean result for the proportion of residue classes with smaller-than-typical cost. Distinguish a bound on all roots from a statement for almost every root.

## 2. Construct a single inverse path

For a unit $x$, a label $e$ goes to $y$ when $2^e x=3y+1$, $e\ge1$ and $y$ is a unit. Use cheap finite words supplied by the threshold theorem and more expensive words when a larger total is needed. Target a path from any given positive unit whose average label tends to $\kappa$. Seek every prescribed mean $a\ge\kappa$ as well. The construction must preserve the given initial value and legality at every prefix.

## 3. Translate to first visits on both clocks

Start from 5. Formalize the [chain argument](../notes/CollatzCarryTransfer.md) for the resulting starts $x_n$ and the total label cost $S_n$. Prove that the first visits to 1 occur after $S_n+4$ shortcut steps and $S_n+n+5$ ordinary steps. Use distinctness to show the logarithmic discrepancy between $x_n$ and the linear multiplier is sublinear in $n$.

With $g=\kappa\log2-\log3>0$, aim for simultaneous limits of $\kappa/g$ and $(\kappa+1)/g$ when the two first-visit times are divided by $\log x_n$. Derive simultaneous lower bounds for every sufficiently large search ceiling $X$, allowing a vanishing relative error. This addresses the lower direction of the Lagarias–Weiss prediction. Keep the question of a matching upper bound separate from the existence of terminating examples.

## 4. Continue the coverage effort

The lead objective remains the open estimate for missed windows. Continue [plan 014](014-parity-and-translated-images.md) and the independent harmonic, inverse and barrier approaches. Test whether the extremal examples rule out proposed shortcuts to a full proof. Update the [sources](../SOURCES.md), statement audits and finite checks. Confirm all dependencies from source and replay the verified development. The final standard remains unconditional universal convergence in Lean.
