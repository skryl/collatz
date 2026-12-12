# 004 · Finite inverse counts for cycles and escape

Working plan, 12 December 2026. This develops [routes B and C in plan 001](001-full-collatz-conjecture.md) after the [verified coverage reduction](../notes/CollatzFormalReduction.md). [Index](README.md)

## Why investigate another criterion?

The window equivalence still requires a fixed positive multiplier. A separate test can use the counts of inverse paths to a specified odd target. This route should identify an exact finite inequality whose proof for all large targets would settle the conjecture. No such upper bound has been proved.

## Finite formulation

1. Define an odd step by $3x+1=2^a y$ with $a\ge1$ and $y$ odd. Prove that a counterexample yields an infinite path of positive odd integers prime to three, each of them failing. Relate the path to the ordinary map.
2. For each candidate maximum $M$, consider a family $W_t$ of nonnegative functions indexed by depths $0\le t\le M$. A positive number $c$ should bound the functions below on the odd units through $16M+5$. On each edge $x\to y$ between units at most $M$, require
   $$
      (3x+1) W_{t+1}(y)\ \ge\ y\,\big(3W_t(x)+(3/16)c\big).
   $$
   Normalize by dividing by the state. The resulting inequality is a convex lower bound involving the predecessor value and a fixed positive floor.
3. Show that a bounded path forces a large value of $W_M(M)$ at the maximum of its eventual cycle. On unbounded paths, apply the convex bound up to the first hit of each record. Use the shortest path, or the fact that a repeated state would force a bounded tail.
4. Derive a Lean implication from a verified finite base and a uniform upper bound $W_M(M)^2\le M c^2$ above that base, taking the base at least 455. Seek a weaker sufficient asymptotic condition using a fixed cutoff for cycles and vanishing ratios along a suitable sequence of intervals for escape.

## Explicit inverse laws

Specialize the implication to finite inverse sums. For target $y$, an exponent $a$ contributes the weight $3/2^a$ times the previous function at $(2^a y-1)/3$ when that number is a positive integer. Allow a finite cap on exponents large enough to contain every tested edge and two further candidates with exponents $a+2,a+4$. They give children $4x+1,16x+5$, at least one prime to three. Prove positivity of the finite lower comparator and the edge inequality. Connect the capped form with the full periodic ternary law where practical.

## Review and open estimate

Cross-check small finite laws and boundary cases with independent exact arithmetic. Verify the Lean statement and its axiom dependencies. Compare the tests with the earlier work of Valbuena and rStation paper 176. Keep the role of any external estimate explicit. Investigate whether known digit mixing, local limit laws or additional constraints from the orbit can prove the required pointwise upper estimate. Continue the coverage work in parallel.
