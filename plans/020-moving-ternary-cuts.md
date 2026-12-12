# 020 · Moving ternary cuts and a narrow range of odd counts

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Previous plan](019-timing-the-first-intersection.md) · [Translation problem](018-synchronous-collisions-and-sampling.md)

## 1. Move the cut with the bit length

In the [translation test](018-synchronous-collisions-and-sampling.md), use a block of $2^k$ starts beginning at zero and record the pairs $(T^k n,Q_k(n))$ of shortcut endpoint and number of odd departures. A shared pair occurs on both sides of $r_{k,a}=\lceil2^k/3^a\rceil$ within this block. For a fixed positive $a$, the high odd counts of shared labels reflect the orbits of a finite set of positive starts.

Seek a statement uniform in growing $a$. If there is a counterexample, can we find $a_0,P$ such that every sufficiently large $k$ and all integers $a_0\le a\le s\le 3k/5$ have some shared pair with odd count in $[s,s+P]$? Aim for every fixed slope less than the [inverse threshold](../notes/CollatzFiniteSlope.md) $1/\kappa$. Check whether the boundary of that range has a genuine obstruction.

## 2. Control the cost of the two preimages

The two preimages of an intermediate state need inverse words whose real offsets straddle a given positive rational. This rational may depend on one fixed counterexample. It must be independent of $a,k,s$. First prove a uniform bounded-offset construction in Lean. For $b>\kappa$, group inverse steps into a fixed block of length $m$ and apply the [uniform inverse theorem](../formal/Collatz/CarryUniform.lean). Raise the last gap by a multiple of six to bring the total into $[K,K+5]$ with $m\log_2 3<K$ and $K+5<bm$. The block contracts its contribution to all later offsets. Bound the incomplete last block and reserve a sufficiently large first gap on one of the two paths. Use a small first gap on the other path.

Combine that construction with the arithmetic progression of binary exponents in the fixed-cut proof. Bound all costs in terms of the requested odd count and the fixed counterexample. Avoid a choice of onset depending on $a$.

## 3. Test one count at a time

Doubling both starting points pads their paths with one even step. Use this to turn a bounded interval of admissible counts into a single specified count at a nearby bit length. Seek exact integer comparisons, including arbitrarily long gaps and sparse sample sizes. State clearly which quantifiers can be exchanged and whether a profile growing with $k$ still gives a necessary condition under convergence without an extra stopping-time hypothesis.

## 4. Seek an unconditional upper bound

Use the first-crossing restrictions, trit comparisons, concentrations and endpoint counts to try to exclude a positive density of these shared labels. Check objections from small heights and long terminating transients. Continue the direct coverage, harmonic parity, two-clock and first-landing approaches independently. Obtain independent reviews of new proofs, reproduce exact finite checks and audit all Lean dependencies. A reduction to an unproved upper bound leaves the original conjecture open.
