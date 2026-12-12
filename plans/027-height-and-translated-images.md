# 027 · Numerator heights and translated images in Lean

Working plan, 12 December 2026. [Index](README.md) · [Full goal](001-full-collatz-conjecture.md) · [Verified barrier](../notes/CollatzElementaryBarrier.md) · [Image problem](../notes/CollatzCompression.md)

## 1. Tighten the elementary power estimate

Try to raise the verified exponent from $0.0500699$ past $0.0502$ within the same $128x$ shortcut deadline. Preserve the existing theorem. Keep the independent work on [window coverage](025-coverage-and-effective-passage.md) in progress, including quantitative error estimates for the angular comparison, direct tests for a residual counterexample class and new bounds from higher moments. Report the difference between reaching a growing target and reaching 1.

Let $k$ be the initial rank. Try $m=\lfloor k/14000\rfloor$, $P=1000m$, $G$ about $m$, and impose $2^i\le3^{N_i}2^G$ up to $L=k+P$. Use two full length-$P$ blocks and a final one of length $P$. For a segment of length $u$ with $w$ odd inputs call $(\log_2 3)w-u$ its excess. Atypical words have two disjoint segments, each of length at most $P$ within the first $k$ steps, with summed excess above a threshold $D$ near $72m$. Prove a joint count by tilting their union. Allow an empty segment. Optimize parameters after testing the estimates together.

For each active block use the maximum suffix excess, including the empty suffix. Round upward to $d_1,d_2$. Then $d_1+d_2\le D+2$ in the regular case. Its respective numerators are bounded by $P2^{P+d_i}$. The first is also bounded by $P3^{N_P}2^G$ using the initial slope condition. At that block the number of possible four-copy differences should therefore be at most $P^{O(1)}2^{d_1+G}$.

To treat the middle block, keep the separation property of plan 026 at precision $P$. Partition the coefficient $V$ and numerator difference $E$ into cells of diameters $4\cdot2^{r-P}$ and $2^{P-12}$. Any two solutions within one cell have identical $E$ by subtraction, so give the same congruence on the source residues. This should give at most $P^{O(1)}2^{d_2}$ possibilities. Strengthen the integer obstruction for nearby powers using unequal exponents in the coefficient extraction. Aim to allow binary and ternary exponents at least $11P'$ and $7P'$ with $P'\approx1.08P$.

Combine the two lists in the fourth-moment calculation. Also seek a sharper one-bit estimate by retaining a bounded number of low residues between steps and checking a finite family of weighted inequalities in Lean. Rebalance the short descent, reserve and first-landing arguments. Transfer the gain to component counts, mass estimates and terminal labels.

## 2. Work on every interval

Extend the homogeneous slope estimate to every interval of $2^k$ consecutive nonnegative integers. The two tilts require distinct residues modulo $2^k$. In the reconstruction the high part $\lfloor n/2^k\rfloor\bmod 2^P$ takes at most two values. Include it in the shape and check the carry and injectivity arguments, including an interval crossing a period boundary.

At the first date $i\le L$ where the slope falls below $2^{-G}$, fix $i$ and $N_i$ and cover the current states by an interval of length $2^{k-G+O(1)}$, uniformly in the initial translate. Use the joint endpoint and odd count for continuation to a common time. Bound the remaining starts by the new slope estimate. Use [the existing entropy bound](../formal/Collatz/TraceTranslated.lean) at a smaller rank or iterate the new bound. Seek a uniform exponent strictly below $H_2(\log_3 2)$ with time linear in $k$. Apply it to simple trajectories, finite inverse traces and the number of labels supporting positive mass.

## 3. Verification

Compare the new constants with the old ones using rational arithmetic. Independently test collisions, suffix heights and interval boundaries at small ranks. Run the project build, theorem audit, clean build and independent replay. Keep stronger paper-only estimates and their external inputs explicitly identified in the research record. A strict gain over binary entropy does not itself settle the fixed critical-width question.
