# 022 · Counting exceptional residuals

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Residual endpoints](021-shared-endpoint-residuals.md)

## 1. Count the relative odd counts supporting a large residual

For a ternary cut of depth $a$, call $u$ exceptional if there is a label $(3^u+z,a+u)$ shared across the cut for **any** bit length $k$ and some $z>2$. A failure forces bounded gaps of exceptional $u$ at every sufficiently deep cut, with one gap bound. The new target is an unconditional upper bound on their density, uniform over fixed depths. Seek a bound on the union over $1\le a\le A$ too. Track all dependence on $A$ and on the verified initial segment.

## 2. Estimate a tail for the inverse correction

At the instant of the $a$th odd step along a left witness, the intermediate endpoint has the form $2^j+x$. The left-hand inequality forces a real inverse correction larger than $x$. Test this implication at the actual odd step, with any initial even steps separated off. Use inverse gaps from the endpoint, with the last child allowed to be divisible by three.

On residues modulo $3^a$ seek a tail bound of order $(x+3)^{-2}$ for this maximal correction. Try induction by summing the child tails at $(2^e x-1)/3$ and averaging over legal gaps $e\ge1$. Check the behavior at small thresholds and near infinity. Aim for a kernel-checked rational supersolution and an explicit constant. Test whether the tail order can be improved by accounting for overlaps.

## 3. Convert the tail to an upper bound

For a fixed $x$, the candidate values $2^j+x$ run through a translate of the ternary units in a period of length $2\cdot3^{A-1}$. Compare the number of such $j$ with the number of exceptional relative counts. Use convergence on a verified range to remove small $x$ after a finite transient. Control $j$ in terms of $u$ on the rest. Sum the tail estimate, giving finite bounds and an asymptotic coefficient. Keep any use of published computational verification separate from the Lean conclusions.

## 4. Compare the upper and lower bounds

Determine whether the result proves gaps of unbounded length. A fixed positive upper coefficient can still permit bounded gaps. Compare the constants with the lower bound from a hypothetical least failure, test possible improvements via larger verified ranges and multiple scales, and trace any loss that prevents the coefficient from tending to zero. Publish the exact remaining gap with independently checked certificates and a Lean audit.
