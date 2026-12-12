# 024 · Survival and the limiting rate of residuals

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Clean runs](../notes/CollatzCleanRuns.md)

## 1. Exploit the forward trajectory

The inverse offset alone has a sharp tail of order $z^{-2}$. To improve the resulting estimate, use that a start contributing after a long time must have stayed above the verified threshold $M$ for an initial segment of its path. For $t$ steps of survival bound $M/z$ by the minimum of $(3+1/M)^{Q_i(z)}2^{-i}$ over $0\le i\le t$. Variables in any one residue class modulo $2^t$ share this minimum. Bound the sum of inverse squares on each class with an explicit endpoint error. Use the parity bijection to sum over classes.

Seek a short Lean proof by bounding the logarithm of this minimum by a reflected walk on integers, evaluated by a finite recurrence. Try rational weights and an integer certificate for the resulting mean. Independently compute sharper paper bounds with exact moments, conditioning on further ternary digits in the inverse estimate. Keep the inputs from each verification separate.

## 2. Understand the limiting frequency

For the count of exceptional pairs through bit length $K$, seek an exact limit after division by $K$ as the cut depth grows. Separate equal pairs via meetings with aligned odd counts and keep track of possible time shifts. Investigate how far the depth range can be increased when the period of the inverse test exceeds the length sampled. Check the external estimates and the dependence of constants. Decide what information a positive limit or a certified approximation to it would carry about trajectories.

## 3. Seek a vanishing bound

Compare the new upper estimates with the [lower bounds](../notes/CollatzResidualBounds.md) forced by a hypothetical counterexample. Try to rule out positive limiting mass by combining survival, merging and the spacing of inverse words. Check any argument involving limits with fixed starts against the possibility that a single unknown orbit contributes forever. Record the exact step remaining to get runs of every length. Publish the strongest supported numerical results, proofs, reproducible checks and the Lean audit.
