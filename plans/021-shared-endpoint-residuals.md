# 021 · Residual endpoints at a ternary cut

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Moving cuts](020-moving-ternary-cuts.md) · [Fixed cuts](../notes/CollatzTranslationCost.md)

## 1. Keep both coordinates of each label

Let $T$ be the shortcut, with $Q_k$ counting odd departures. At $r=\lceil 2^k/3^a\rceil$ consider pairs $(y,a+u)$ attained by $(T^k n,Q_k(n))$ both below $r$ and in $[r,2^k)$. Follow the first crossing until the initial segment has used $a$ odd steps. Test the exact identity
$$
 y=3^u+T^j z,\qquad u=Q_j(z),\qquad 0<2^a(z+1)<3^a
$$
for some $z>0$ and $j\le k$. If the fixed initial segment converges, the only surviving residuals $y-3^u$ for sufficiently large $u$ should be 1 and 2. Check zero and endpoints of the integer intervals carefully.

## 2. Cohesion across cuts and lengths

Track the output of the moving inverse construction, including the binary congruence and numerical offset. Seek a single residual and a single relative odd count $u$ that persist at **every** sufficiently fine cut $a$ and all $k$ satisfying the cost bound. Under failure, can these relative counts have bounded gaps while their residuals stay above 2? Under convergence, can we prove explicit unconditional families of residuals 1 or 2? Aim for statements proved in Lean using the exact same sets as the fixed-cut translation theorem.

## 3. Use the endpoint to lower the necessary odd count

Try to replace an odd count linear in the bit length by $a+u$ where $u$ grows arbitrarily slowly. Test one specified count at each length. Also consider a single fixed length with a bounded range of adjacent cuts. Identify when a common pair or the same residual is forced. Distinguish the quantifiers over the initial depth, gap length and bit length. Extract integer checks and keep the converse free of any uniform stopping-time assumption.

## 4. Seek an unconditional estimate

Try to bound the number of persistent residuals above 2 by studying how much information survives simultaneous translation at several scales. Explore the effect of congruences on the residuals, repeated lifts of small convergent starts and finite certificates for sparse target counts. Check any candidate upper bound against explicit shared families before using it in the coverage program. Publish negative tests and remaining obstructions along with any improved bounds. A new equivalent test does not resolve the conjecture.
