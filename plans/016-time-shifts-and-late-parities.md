# 016 · Time shifts and late parities

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Previous plan](015-inverse-paths-and-long-clocks.md)

## 1. Aim for a shorter parity statistic

The [parity criterion](../notes/CollatzParityTest.md) reads the full prefix. Put $k=1+\lfloor\log_2 X\rfloor$ and $c=1/(1-\tfrac12\log_2 3)$. Take a block of $\Delta$ parities beginning at $\lfloor ck\rfloor$, with $\Delta/\sqrt k\to\infty$. Use the two first-visit clocks at a fixed target to bound the initial discrepancy. On the remaining block distinguish the alternating cycle from the surplus of odd entries forced by the affine inequality on any failing trajectory.

Seek a criterion for $h=1$ using only the mean excess of odd over even symbols in this short block, or the frequency of consecutive odd pairs. Look for versions uniform in $\Delta$ with an explicit lower coefficient in terms of $1-h$. Investigate what survives when the length becomes comparable with or smaller than $\sqrt k$. Formalize the estimates with all inputs in Lean.

## 2. Remove averaging over observation times

Prove first that a single late parity is asymptotically fair on the set of starts reaching 1. Extend this to phases of finite cycles. A direct approach is to give each starting value its eventual phase on a cycle, record how this changes under $T$, and use [mergers](../formal/Collatz/MeanPairs.lean) for neighboring inputs. Doubling changes the phase by one step while multiplication by three preserves it in the limit. Approximate powers of three by powers of two with a prescribed exponent modulo the period. Investigate the corresponding statement for a moving terminal label.

Independently test the stronger paper results for harmonic weights and for unweighted starts at the central time. Determine which estimates on the entrance clocks are essential when the suffix can belong to an escaping component. In particular, an argument assuming a finite collection of cycles does not establish the full conjecture.

## 3. Attack the upper bound

Seek arithmetic cancellation for the [selected word representatives](../formal/Collatz/BiasWords.lean) and for single parities. Explore ways to control the phase dependence by studying the distribution of images at adjacent times and by varying the sampling interval. Identify estimates that use the actual rule at small states. Test any proposed upper bound on the documented finite perturbations. Separate the problems of excluding a nontrivial cycle and of excluding escape.

## 4. Other branches and verification

Continue [the inverse-path work](015-inverse-paths-and-long-clocks.md), including prescribed means, common first visits in many residue classes and quantitative bounds on exceptional starting residues. Keep independent approaches to the window estimate active. Integrate the reviewed paper results on block coupling, survival, arithmetic barriers and terminal distributions, with sources and explicit dependencies. Check new Lean statements against the ordinary map, audit all declarations, run the computational examples and repeat clean builds and kernel replay.

The completion criterion is the unconditional Lean theorem for every positive ordinary start. These intermediate reductions require a separate upper bound to achieve it.
