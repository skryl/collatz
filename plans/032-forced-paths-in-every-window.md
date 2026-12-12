# 032 · Forced paths in every window

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Previous plan](031-first-landings-and-separation.md)

## 1. Lower bounds at every location

The proof of the [critical probe estimate](../notes/CollatzCriticalProbes.md) places many starts with a prescribed iterate inside a given interval. Use this to study what is forced in *every* interval, even one chosen to merge unusually quickly.

1. Start from the [uniform inverse cost](../formal/Collatz/CarryUniform.lean). At depth $r$, choose an inverse path from any target coprime to three and pad by inverse doublings to the worst cost $s$. Check that this preserves the unit condition and gives exactly $r$ odd inputs.
2. Iterate in fixed blocks. Prove that the accumulated offset stays bounded independently of the target and the number of blocks, using $2^s>3^r$. Exhibit two distinct terminal states above the cycle with the same two costs from starts in any sufficiently wide translated interval. Keep a version with arbitrarily many prescribed targets.
3. Translate this construction into lower bounds for ordinary and shortcut meeting times, odd counts and first visits to 1. Include the factors converting logarithms, the dependence on the block length, and strict integer inequalities. Pass to the limiting cost $\kappa$ in Lean. Compare the conclusions with [the previous lower bound](../notes/CollatzStrideBound.md).
4. Independently search for a matching upper bound by biasing the paths at the two extremes of the odd counts. Verify stationarity before using it to count short mergers. Check rare events under the fair and biased distributions separately.

## 2. Use the bounds in the coverage problem

The goal remains a vanishing missed fraction at a single fixed critical multiplier. Determine precisely how much a forced family of preimages can say about a run of failures. Follow the failure label onto whole sets of units in smaller intervals, including at intermediate costs. A large number of preimages helps only if one can also control the labels of the available targets.

* Quantify the effect of selecting a rare binary prefix, even with additional restrictions modulo odd prime powers. Verify the uniformity that lets one condition on prefixes with vanishing probability. Record the strongest sufficient power-width estimate and any dependence on the Subspace Theorem.
* Use the Fourier, first-landing and inverse approaches independently to control the labels through several scales. Check claims about all frequency lists against explicit lower bounds. Keep the distinction between uniformity over labels, a fixed invariant label and a label chosen after observing the starts.
* Continue the independent arithmetic work on the [symmetric divisor](../notes/CollatzSymmetricDivisor.md). Test ratios of factorials as common divisors, checking every prime power. Transfer useful improvements to ordinary deadlines and estimates on first landings. In parallel evaluate the stronger estimates that can be proved on paper with external inputs.

## 3. Record and verify

Keep paper arguments and formal statements distinct. Publish finite certificates with the numerical bounds they support. Check each main Lean conclusion with its quantifiers visible, audit the full dependency graph, then rebuild from the published source and replay the kernel checks. A bound on first visits to a growing set or the minimum possible meeting time does not by itself prove convergence.
