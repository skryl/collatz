# 014 · Parity tests and translated images

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Previous plan](013-quadratic-coverage-and-sparse-tests.md)

## 1. Seek a finite parity test for the missing density

The [quadratic window bound](../notes/CollatzQuadratic.md) gives a necessary lower bound on misses in the presence of a counterexample. The missing upper bound is equivalent to proving that the density $h$ of integers reaching 1 equals one. Look for an observable on a single finite binary prefix with limiting density exactly $1-h$.

For the shortcut map $T$, write $Q_j(n)$ for the number of odd inputs among the first $j$ steps. With $k=1+\lfloor\log_2 X\rfloor$ and $d=1-\tfrac12\log_2 3$, take a horizon $j=k/d+s$. Try to use $2Q_j(n)-j$ to distinguish failure from an orbit that has joined the cycle. Seek a quantitative separation for all $s\gg\sqrt k$ with $s/\sqrt k\to\infty$, along with a test with small integer constants. Keep the probability over $1\le n\le X$. The full parity period $2^j$ has a different distribution at these horizons.

* On failing trajectories first use the affine slope for large states. After the first small state, use the uniform expansion bound for odd inputs that can occur on a failing path. Find a threshold beyond which the excess odd count has a fixed sign and size.
* For converging trajectories use the [proved clocks](../notes/CollatzGaussianClocks.md) for both the number of steps and the number of odd inputs up to the first visit. The signs alternate after the first visit.
* Formalize the quantitative conclusions in Lean. Translate the test into a statement about selected residues of the parity permutation, and look for cancellation on those residues. Compare the information needed with that in the harmonic single-digit and gap criteria. Check the claims against finite changes to the dynamics. A diagnostic that counts a positive mass in every hypothetical failure basin still needs an upper bound to prove convergence.

## 2. Reach the binomial exponent for translated images

Continue the shortcut image work in [plan 013](013-quadratic-coverage-and-sparse-tests.md). The goal here is the exact exponent $H_2(\log_3 2)$ of the elementary parity count, with an absolute constant. The [paper arguments](../notes/CollatzStrongBarrier.md) using additional arithmetic may do better.

For every interval of $2^k$ consecutive nonnegative starts, count distinct pairs of the endpoint and total odd count at a common time. At the first $k$ steps, bound paths with many odd inputs by tilting the binomial law at its entropy threshold. Sort the rest by the dyadic length needed to contain the possible endpoints. At most one odd count enters at each length. Try a decrease of a fixed number of bits per round, allowing quadratic time in $k$, so the induction closes at the limiting exponent. Apply the result to simple orbit segments, cycle restrictions and the [compressed trace test](../notes/CollatzFiniteTraces.md). Keep the linear time estimates from plan 013 for comparison.

## 3. Parallel work and verification

Continue formalizing the [finite inverse argument](../notes/CollatzFiniteSlope.md) and reviewing the paper results from plans 009–013. Focus the other approaches on upper bounds for missed windows, the parity bias, and the total mass of the components outside 1. Cross-check the finite parity and image examples with direct iteration. Run full statement and axiom audits, clean builds and replay. Archive reviewed results with their precise scope. The final standard remains a complete Lean proof for the ordinary map with all inputs checked.
