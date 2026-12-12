# Collatz blocks and the coverage problem

*Research update, 12 December 2026*

**The minimum time to merge $D$ consecutive Collatz paths with equal odd counts is of order $\log D$.** The bounds obtained here for sufficiently large $D$ are
$$
    8.63768\log_2 D\le t_{\min}(D)\le\lceil62\log D\rceil .
$$
Unmarked logs are natural. [Jivatmanx’s tail estimate](https://github.com/Jivatmanx/open-math-agents/blob/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf) guaranteed an example within $O((\log D)^2)$ steps. For a typical starting block the quadratic scale still matters.

Here a shortcut halves an even number and takes an odd $n$ to $(3n+1)/2$. In ordinary time the latter takes two steps. A **balanced merger** means the paths reach the same integer at the same shortcut time with the same number of odd inputs. They have then also used the same ordinary time. All following steps are common. The shared path could in principle fail to reach 1.

## How the faster merger works

Reveal the low binary digits of the anchor one at a time. When a path first reaches multiplier $1/D$ or less at step $j$, its endpoint has only $O(j+1)$ possibilities across the block. Keep one representative for each distinct endpoint and count. When all counts differ, choose the bit that brings the two extremes closer whenever possible. Work in groups and insert enough fair bits to control the offsets between paths. When counts tie, a pause with fair bits gives those paths a good chance to merge.

The [directed construction](CollatzDirectedMerger.md) succeeds on at least a $D^{-3.66}$ fraction of binary residues at the stated upper time. It uses a [512-case calculation](CollatzFourLevels.md) for four consecutive decreases of the gap. A two-level estimate gives $63$ in place of $62$. Together with [the probability proof](CollatzFusionProbability.md) and its [elementary appendix](CollatzFairPairProof.md), for $u=(\log D)/\sqrt N$ and $2\le D\le\exp(N/62)$ we get
$$
             -\log\Pr(\text{balanced merger by }N)\asymp u+u^2 .
$$
These proofs include the needed pair estimates, building on Leen, Weaver and Jivatmanx. A [more precise conditional law](CollatzCriticalLaw.md) uses a further theorem of Leen on stationary measures.

## Two bounds on the same quantity

Let $D_{\max}(r)$ be the longest block that can merge with exactly $r$ odd steps on every path. The earlier [paper 287, Theorem 2](https://rstation.ai/problems/collatz/papers/287) gives a ceiling $2^{r+1}-1$. Applying Jivatmanx's later tail estimate gives a lower bound $\exp(c\sqrt r)$. The present arguments give, for all sufficiently large $r$,
$$
                   \lfloor e^{r/33}\rfloor
                      \le D_{\max}(r)\le 2^{(1-\frac12\log_2 3+o(1))r}.
$$
The upper exponent is $0.2075187496\ldots$. The same ceiling holds when each member reaches 1 within $r$ odd steps at its own time. The [proof](CollatzStrideBound.md) selects starts with a long odd prefix and counts parity words at successive decreases of the multiplier. An elementary version gives exponent $0.371974$. The stronger bound uses the classical $p$-adic Subspace Theorem to separate the possible residues. The precise growth rate remains open.



## Blocks that actually reach 1

There are constants $A,\gamma>0$ such that for every sufficiently large $X$ the interval
$$
                    \left(X,\ X+\frac{AX}{(\log X)^{0.296}}\right]
$$
contains at least $X^{0.178301915}$ pairwise disjoint runs, each of length $\lfloor X^\gamma\rfloor$. All members of all selected runs **first reach 1 at the same ordinary time**, by $1.1\log_2 X$. The preceding construction guaranteed lengths $\exp(b\sqrt{\log X})$ in a wider interval with exponent $0.24$. Here $\gamma$ is very small and depends on a routing constant. The stride bound limits the length at this deadline to $X^{0.008027922}$ for large $X$. No practical numerical onset is known.

The [run construction](CollatzPolynomialRuns.md) combines the merger theorem with inverse paths and a selection of small convergent starting points. It relies on the cited research preprints. Separately, a [finite certificate](CollatzFastCountRefinement.md) shows that the number of starts in $[X,2X)$ arriving by $1.1\log_2 X$ is at least $X^{0.178301915}$ on one common first-arrival time and at most $O(X^{0.1783019193})$ in total. The gap between those two certified exponents is $4.3\cdot10^{-9}$. The certificate uses integer and rational arithmetic. Garcia-Labiad's tilted-tree theorem already implies a slightly sharper upper exponent, as explained in [the original count proof](CollatzFastCount.md).

## What would settle the conjecture

Let $M_X(D)$ be the fraction of starts $1\le n\le X$ for which **no** member of $n,\ldots,n+D-1$ ever reaches 1. The original coverage criterion required a fixed bound on gaps between convergent starts. Either of the following estimates along an unbounded sequence of $X$ would suffice instead.

* At $D=\lfloor e^{A\sqrt{\log X}}\rfloor$ for one fixed $A>0$, show $M_X(D)\to0$.
* At $D=\lfloor X^\lambda\rfloor$ for one sufficiently small fixed $\lambda>0$, show $M_X(D)=O(X^{-\lambda/100})$. The allowed absolute range for $\lambda$ depends on an unevaluated constant in the routing theorem.

The [coverage proof](CollatzUniformCoverage.md) uses Mazur's positive lower density for the failure set if a counterexample exists. The second criterion also uses a modular inverse routing estimate. **Neither coverage estimate is proved.** Fast runs are too clustered to supply the missing step. At the deadline $1.1\log_2 n$, for every fixed $0\le\beta<0.9839441578\ldots$, almost every window of length $\lfloor X^\beta\rfloor$ in $[X,2X)$ misses every qualifying start. The [window analysis](CollatzWindowFront.md) leaves later arrivals unrestricted.

## Verification and scope

The exact fast-count checker passed 1,010,394 lifted residue comparisons and the accompanying rational inequalities. Separate checkers verified the merger and stride constants, all 512 four-level cases, and all binary residues through 16 shortcut steps. The earlier Lean and finite checks passed again. These checks cover the specified components. The asymptotic arguments are written mathematical proofs. The literature comparison is preliminary and priority has not been established.

## Formal milestones

The [Lean project](../formal/README.md) now checks both the positive predecessor-density input and its consequence for a counterexample. We built the pinned AxiomMath implementation from source using the Mathlib cache. The first full audit checked 13,855 declarations across 1,055 project and implementation modules and found only the three allowed foundations. The [window reduction](../formal/Collatz/Coverage.lean) remains conditional.

The exact gap identity, odd-budget recurrences, parity lifting, prefix-class counting and conditional moment inequality have Lean proofs. The [finite checker](../checks/verify_coverage.py) independently checks arbitrary hit sets and dyadic budget rows. Its [recorded output](../checks/results/coverage.txt) reports 395 budgeted misses for 262,144 anchors, width 16 and budget 54. These counts refer only to the specified budgets.

## Guide to the files

The [collected proofs](../reports/CollatzCollectedProofs.pdf) start with the faster construction, the four-level calculation and the stride bound. The next two chapters give the general probability argument and its elementary appendix. Later chapters on record depths and capacity document earlier, weaker estimates. The [earlier statements](CollatzCriticalCoverage.md) explain the transition to critical widths. The seed and phase arguments progress through [an initial power bound](CollatzPowerWindows.md), [an explicit gain](CollatzExplicitPowerWindows.md), [the mean-square refinement](CollatzPowerWindowRefinement.md) and [the two-denominator argument](CollatzAdjacentDenominator.md). Their strongest application is in [Polynomial-length runs](CollatzPolynomialRuns.md).

Run the current numerical checks from the repository root using Python 3.

~~~sh
python3 checks/verify_fusion_bounds.py
python3 checks/verify_four_levels.py
python3 checks/verify_fast_count.py
~~~

## Earlier benchmarks and checks

This section keeps the previous comparisons for reference. The updated results above supersede the earlier merger depth, fixed-count bounds, fast-run lengths and counts, and fast-window exclusion.

### Actual first arrivals

For every sufficiently large $X$, the interval $(X,X+AX/(\log X)^{0.24}]$ contains at least $X^c$ disjoint runs, each of length at least $\lfloor\exp(b\sqrt{\log X})\rfloor$. The runs may be selected so that every member of every selected run first reaches 1 at one common ordinary time by $1.1\log_2 X$. The constants $A,b,c>0$ are unspecified. Any fixed factor above 1 can replace 1.1 after adjusting constants. This is the specialization of the main theorem to $K=0.1\log_2 X$. The full theorem also allows sublinear time budgets and gives narrower windows at convergent-denominator scales. The argument uses recent Collatz preprint results. [Proof](CollatzFastRunBounds.md) · [Lean verification of the inverse path](../formal/CollatzClockLift.lean)

Using the fixed-total modular routing estimate from rStation paper 48, the same length and multiplicity of runs fit into the narrower interval of length $O(X/[q\exp(b_1\sqrt{\log q})])$, with the denominator $q$ defined in the main theorem. All share one ordinary clock. [Stronger routing theorem](CollatzRoutedFastRuns.md)

A separate construction trades run length for a narrower interval and uses the remaining halvings of the last inverse step to meet a prescribed congruence. The note gives its parameter range, including the dependence on $X$ as well as on the clock budget. [Alternative near-minimal-time construction](CollatzTimedRuns.md)

The earlier December 3 manuscript gives whole runs sharing a first-arrival time with unrestricted clock in every interval of relative length $(\log X)^{-1/10}$. Its logarithmic synchronization theorem is also prior. The multistage synchronization proof in this work is an alternative derivation. [Earlier primary manuscript](https://github.com/Jivatmanx/open-math-agents/blob/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf) · [Alternative proof](CollatzBlockFusion.md)

### Multiplicity with a fixed time allowance

For each sufficiently large fixed $K$ the lower bound on the number of disjoint runs sharing one clock now grows as a power of $\log X$. For every fixed $\epsilon>0$ sufficiently small, the power can be taken as $\lfloor(1-\epsilon)K/\log_2 6\rfloor$ after adjusting the run-width and interval constants. An elementary parity-record count bounds its leading coefficient by $1/\log_2 6$. The proof states the order of the limits and gives a single choice of parameters attaining the limiting coefficient. [Multiplicity proof](CollatzRunMultiplicity.md) · [Further upper bound for runs of length at least three](CollatzForcedOddPrefix.md)

There is also a direct obstruction to using only these fast arrivals in the open coverage criterion. For all but a vanishing fraction of anchors in $[X,2X)$, even a window of length $X^{0.82}$ contains no $n$ first reaching 1 by $1.1\log_2 n$. The proof counts inverse words with positive weights. It uses only integer arithmetic and elementary inequalities. [Short-window obstruction](CollatzFastWindowBarrier.md)

### An explicit improvement in the synchronization lower bound

Write $a=\lfloor\log_2 D\rfloor$. The normalized fixed-family late-fusion coefficient $(\sqrt\pi/2)\kappa_D$ is at least $a+1/8$ for $D\ge2$ and at least $a+8458903/4194304$ for $D\ge32$. The latter addition is approximately 2.01676. The earlier all-even/all-odd comparison gives $a$. The larger constant uses exact odd-count sums over finite binary periods. [Proof](CollatzCapacityLower.md) · [Integer verifier](../checks/verify_capacity_lower.cpp) · [Earlier comparison](https://rstation.ai/problems/collatz/papers/124)

### Other recorded results

* The exact target-1 certificate at a budget of 50 odd inputs gives largest multiplicative mantissa-gap ratio $3093552604665/3093450194944$. This is a finite-budget statement about the entire inverse tree, including unbounded numbers of halvings. [Certificate and definitions](../checks/verify_extended_odd_gaps.py) · [All-budget computability and prior sources](supplements/FixedBudgetAutomaton.md)
* The short-interval clock note derives the first-arrival distribution by a rotation comparison for bounded clock tests. Supplement C96 already gives the corresponding untimed exponent below $1/4$ under Chudnovsky's input. [Clock derivation](CollatzLocalClock.md) · [Prior untimed result](https://rstation.ai/problems/collatz/papers/265/v1)

### Reproducing the checks

The analytic estimates are written proofs. For the finite claims, run these commands from the repository root, using the pinned Lean toolchain, a C++17 compiler and Python 3.

~~~sh
lean --trust=0 -DwarningAsError=true formal/CollatzClockLift.lean
lean --trust=0 -DwarningAsError=true formal/CollatzParityInterceptMean.lean
lean --trust=0 -DwarningAsError=true formal/CollatzThresholdProjection.lean
lean --trust=0 -DwarningAsError=true formal/WeightedBlock.lean
c++ -std=c++17 -O2 checks/verify_capacity_lower.cpp -o /tmp/verify-capacity
/tmp/verify-capacity
python3 checks/verify_threshold_projection.py
python3 checks/verify_fast_window_barrier.py
python3 checks/verify_extended_odd_gaps.py 10 20 30 40 50 --seed-cap 32768
~~~
