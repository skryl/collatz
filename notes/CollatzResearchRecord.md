# Collatz blocks and the coverage problem

*Research update, 12 December 2026*

**The conjecture remains open.** A paper proof expresses the limiting chance that a window contains no start reaching 1 in terms of the unknown convergence density $h$.

## How wide must a window be?

For $1\le n\le X$, search $n,\ldots,n+D-1$ for an integer whose ordinary orbit reaches 1. Let $M_X(D)$ be the fraction of anchors where the search fails. The window may extend beyond $X$. There is no deadline. Write $x=\log_2X$ and $A_X=\log_2 D/\sqrt x$.

[Lean proves](CollatzNaturalDensity.md) that $h$ exists, is positive, and equals one if and only if Collatz holds. Under the hypothesis that there is a counterexample, $0<h<1$ and the [window law](CollatzOverview.md) gives
$$
 \lim M_X(D)=
 \begin{cases}
       1-h & A_X\to0,\\
       \Psi_h\big(A/(\kappa-\alpha)\big)& A_X\to A\in(0,\infty),\\
       0 & A_X\to\infty .
 \end{cases}
$$
The first line is verified in Lean. The other two have paper proofs. The last line holds unconditionally and covers every fixed positive power of $X$. Showing that the limit is zero for just one fixed $A>0$, even along a subsequence, is [equivalent to Collatz](CollatzFormalReduction.md).

## What happens at the critical width?

Write $\alpha=\log_2 3$, $d=1-\alpha/2$. The [early counts](CollatzEarlyRange.md) depend on the [limiting inverse cost](CollatzFiniteSlope.md) $\kappa=1.64179412\ldots$ per odd step. Lean verifies $\kappa\log\kappa-(\kappa-1)\log(\kappa-1)=\log3$. Put $B=A/(\kappa-\alpha)\approx17.59584 A$.

Start independent Brownian motions of variance rate $1/(4d^3)$ on a grid in $[0,B]$. They stay together after meeting. At time 1 mark each survivor independently with probability $h$. As the mesh tends to zero, the [chance of no marks](CollatzRotationProfile.md) tends to $\Psi_h(B)$, positive for finite $B$ if $h<1$.

Can we search fewer starts? With $A_X\to A>0$ finite and $h<1$, the [best choice of $D^{\eta+o(1)}$ offsets](CollatzCriticalProbes.md) has a strictly larger limiting miss probability than the full window for $0\le\eta<1$. The offsets must be chosen before seeing the anchor. At [larger widths](CollatzModerateProbes.md) with $\sqrt{x}=o(\log D)$ and $\log D=o(x)$, the optimum for $M$ probes tends to zero exactly when $\log M\log D/\log X\to\infty$.

## What remains to be shown?

Suppose Collatz fails. Then [on paper](CollatzCoverageRate.md), for all sufficiently small fixed $p>0$, $M_X(\lfloor X^p\rfloor)=X^{-o(1)}$. Thus **any** fixed power saving on a subsequence would suffice. [Lean](CollatzQuadratic.md) proves sufficiency for $X^{-p/100}$. The [paper upper bound](CollatzShorter.md) beats $(\log X)^{-C}$ for every fixed $C$, even at $A_X=(\ln x)^{20}$. For $A_X\to\infty$ with $A_X\le b_h\log x$, [the rate](CollatzReplicas.md) is $-\log M_X(D)\sim c_h A_X$ for some $b_h,c_h>0$.

## Eight ways to test the open step

A [counterexample](CollatzFormalReduction.md) forces a positive density of failures. For $X=2^L$, $D=2^{\lfloor\sqrt L\rfloor}$, [testing coverage](CollatzWindowClocks.md) with a budget of $3L$ odd inputs suffices. For $L=m^3$, [power lists](CollatzShorter.md) beat $m^{-A}$ for every fixed $A$ on paper. [Lean](CollatzPowerCost.md) gives tests with a target below $2^{-m}$.

The [visiting densities](CollatzTerminalBranches.md) $h_j$ of $(4^j-1)/3$ satisfy $h=\sum_{j\ge2} h_j$. Showing that finite sums approach one suffices. Just $O(1.9274438^R)$ branches carry all but $K_r r^R$ of $h$ for $r>0.9637219$ by the [tail bound](../formal/Collatz/SixMass.lean). [Lean](../formal/Collatz/StrongEmpiricalTerminal.lean) allows a distinct deadline and clock per branch.

With $k=1+\lfloor\log_2 X\rfloor$, the fraction through $X$ exceeding $5k$ odd inputs in $9k$ [shortcut steps](CollatzParityTest.md) tends to $1-h$. All others reach 1 within $9k+70$ steps. A [single parity](CollatzHarmonicParity.md) with harmonic weights also suffices.

With a verified base, two [recurrence bounds](CollatzFiniteTraces.md) at candidate odd maxima suffice. On $[2^k,2^{k+1})$, [Lean](CollatzFactorialClocks.md) bounds the [test](../formal/Collatz/FactorTightTrace.lean) count and depth by $O(1.928814^k)=o(2^{(H_2(\log_3 2)-1/447)k})$. A [convergent excursion](../formal/Collatz/TraceCounterexample.lean) refutes a square-root test even at base $2^{68}$.

[Pair agreement](CollatzPhases.md) with budgets $5k,5k+1$ detects failure. [Separate tests](CollatzPairTests.md) detect cycles and escape. At the [Gaussian centers](CollatzTimedPairs.md), a limiting intersection probability of $1/4$ is equivalent to Collatz.

At [ternary cuts](CollatzCleanRuns.md) of depth $1\le a\le A$ and odd count $a+u$, [Lean](CollatzResidualWalk.md) gives arbitrarily late runs of $28\,397\,374$ consecutive $u$ with shared endpoints confined to $3^u+1,3^u+2$ for all lengths. Arbitrary run lengths for each $A$ are equivalent to Collatz.

[Add three positive starts](CollatzAdditive.md) to a prescribed $N$. Put $x=1+\lfloor\log_2(N+1)\rfloor$ and $c=3/(2-\log_2 3)$. The fraction reaching 1 by $cx$ ordinary steps on the first two coordinates and missing by $7.23x$ on the third tends to $(h/2)^2(1-h)$. Vanishing along a subsequence is equivalent to Collatz.

[Two early starts](CollatzTwoTerms.md) suffice for almost every sum in Lean and [every large sum](CollatzClockPairs.md) on paper. Ultimate outcomes at $n,5n$ or $n,N-n$ disagree at rate $2h(1-h)$ even under [parity selection](CollatzPrefixPatterns.md). See also the [Fourier test](CollatzSpectrum.md).

## What a local search can detect

At $D=\lfloor X^\lambda\rfloor$ for fixed $0<\lambda<1$, almost every interval has [sharp agreement bounds](CollatzTranslationPowers.md) for all shifts up to $D$ at once. Neighboring windows have similar [first landing records](CollatzLandingVariation.md) at threshold $R$ exactly when $RD=o(X)$. The [variance](CollatzLocalFractions.md) of the success fraction tends to
$$
                h(1-h)\frac2\pi\arcsin\sqrt{1-\lambda}.
$$
If $1\ll a=\log_2D=o(\sqrt x)$ with $a\to\infty$ and $h<1$, [both outcomes](CollatzShortWindows.md) occur with probability of order $a/\sqrt x$, a [roughly even split](CollatzShortMoments.md) with order $\sqrt{a/x}$. For $B=\exp(.155\sqrt{\ln\ln\ln X})$, [every interval](CollatzTandem.md) $(X,X+X/(\ln X)^B]$ eventually contains a hit by $(1+\epsilon)\log_2 X$ ordinary steps for each $\epsilon>0$.

## First visits, descent and mergers

By [Lean's Gaussian law](CollatzGaussianClocks.md), the limiting fraction reaching 1 by $3x/(2d)+t\sqrt x$ ordinary steps is $h$ times the centered normal CDF at $t$ with variance $(1+\alpha)^2/(4d^3)$. At critical or shorter widths, misses vanish iff Collatz holds and $t\to+\infty$. See the [finite-time profile](CollatzWindowProfile.md) and [short-window gain](CollatzShortDeadlines.md), which persists even if $h=1$.

Put $x=1+\lfloor\log_2 X\rfloor$. For all $X,B\ge1$, [Lean](CollatzSixClocks.md) bounds the fraction through $X$ missing $[1,B]$ by $KB^{-.05304}$ within $\lfloor8220x/84\rfloor$ ordinary steps. At $\lfloor16303x/84\rfloor$ steps the exponent is $.05331$. The [paper estimate](CollatzAdaptiveExcursions.md) reaches $.08171$. For large $D$ the minimum shortcut time to merge $D$ consecutive starts with equal odd counts lies between [$41.677647\ln D$](CollatzForcedPaths.md) and [$\lceil51.68\ln D\rceil$](CollatzStationaryOffsets.md).

The [Lean audit](../formal/Audit.lean) checks formal statements and dependencies. The critical profile and rate remain paper results. [Research record](CollatzResearchRecord.md) · [Sources](../SOURCES.md)

## Formal milestones

The [Lean project](../formal/README.md) now checks both the positive predecessor-density input and its consequence for a counterexample. We built the pinned AxiomMath implementation from source using the Mathlib cache. The first full audit checked 13,855 declarations across 1,055 project and implementation modules and found only the three allowed foundations. The next audit checked 14,436 declarations in 1,087 modules, including the [full reduction](CollatzFormalReduction.md). It also verified the equivalence against an independently written formula for ordinary iterations and positive anchors. Both prefix transfer and critical merger abundance have proofs. The fixed-coefficient estimate remains open.

The exact gap identity, odd-budget recurrences, parity lifting, prefix-class counting and conditional moment inequality have Lean proofs. The [finite checker](../checks/verify_coverage.py) independently checks arbitrary hit sets and dyadic budget rows. Its [recorded output](../checks/results/coverage.txt) reports 395 budgeted misses for 262,144 anchors, width 16 and budget 54. These counts refer only to the specified budgets.

The [upper tail](../formal/Collatz/BlockTail.lean) and [matching lower bound](../formal/Collatz/BlockTailLower.lean) give order $\min(1,(\log D)/\sqrt N)$ for the chance of failing to merge at time $N$ when $D\ge2$. A separate exponential upper bound on merger holds above the critical scale. These results formalize arguments about the fair binary model. See [the probability bounds and credits](../formal/README.md).

The [quadratic estimate](CollatzQuadratic.md) in [plan 013](../plans/013-quadratic-coverage-and-sparse-tests.md) gives matching orders for the negative log of the binary merger probability from diffusive widths through sufficiently small powers. A uniform failure bound in every prefix gives a positive prefactor independent of the width. The resulting [gap criterion](../formal/Collatz/QuadraticGaps.lean) has no unspecified constants at $X=2^{m^3}$, $D=2^{m^2}$. The audit reached 16,787 declarations in 1,217 modules. The [finite tests](../checks/results/cubic.txt) check all 134,217,728 anchors at $m=3$. The missed fraction at that sample has no known implication for arbitrarily large $m$.

The [compressed test](../formal/Collatz/TraceCompressed.lean) in §13 works for any length schedule and needs no verified base. The audit reached 16,517 declarations in 1,203 modules. The [independent arithmetic checks](../checks/results/compressed.txt) compare forward and backward filters and confirm the rational recurrence at all 83 eligible units from 7 through 256 and three larger targets.

The [finite inverse test](CollatzFiniteTraces.md) gives an independent equivalence through an optimal recurrence. A [second version](../formal/Collatz/TraceCycles.lean) removes the finite base by detecting cycles with a depth comparison. The audit checked 14,935 declarations in 1,104 modules. The [finite checks](../checks/results/trace.txt) compare inverse sums and forward paths. At the peak 3,077 on the orbit of 31, the minimum ratio is $4445566500712539/108262312917336064$, larger than $1/\sqrt{3077}$ but less than $3/64$. An [excursion above $2^{68}$](../formal/Collatz/TraceCounterexample.lean) proves the square-root obstruction also occurs far above that cutoff. The constant comparison and the small-ratio intervals remain open.

The [finite descent proof](CollatzFiniteDescent.md) controls both the first crossing and any prescribed set of landings. Its decay factor is $0.969^R$ for the threshold $2^R$, with an explicit loss linear in the bit length of the sample. [Plan 006](../plans/006-binary-blocks-and-uniform-descent.md) addresses that loss. The audit reached 15,054 declarations in 1,113 modules. See [the independent enumeration](../checks/results/descent.txt).

The [uniform estimate](CollatzUniformPassage.md) removes the bit-length loss. In Lean, $K X B^{-\eta}$ bounds the number still above $B$ after checking all ordinary iterates through $256(\lfloor\log_2 X\rfloor+1)$ for every $\eta>0$ with $2^\eta(969/1000)<1$. The [first-landing estimate](../formal/Collatz/PassageUniform.lean) holds uniformly for all sets of exceptional landing sites. It uses a [finite ternary digit estimate](../formal/Collatz/DigitIteration.lean). The [independent checks](../checks/results/digits.txt) include 194,400 exact progression rows. The audit checked 15,422 declarations in 1,144 modules.

The [natural mean theorem](CollatzNaturalDensity.md) holds uniformly for bounded labels unchanged above a common threshold. For any fully invariant set its density is approximated by the density of first landings in its part below $2^R$, inclusive, within $K_r r^R$ for any $r>0.969$. The limiting miss fraction at subcritical widths is the natural density of failures. The [finite comparisons](../checks/results/means.txt) cover 150 distributions. The audit checked 15,600 declarations in 1,158 modules.

The [terminal branches](CollatzTerminalBranches.md) account for the entire density $h$. At most $2^R$ branches account for all but $K_r r^R$ of $h$ when $r>0.969$. The proof selects those seen by low orbits and gives no bound on their largest index. The component densities sum to one, with every nonempty positive component having positive density. Changing one odd transition above any fixed sample can preserve every orbit in the sample and create a cycle with arbitrarily small positive basin density. The audit checked 15,745 declarations across 1,165 modules. [Independent checks](../checks/results/branches.txt) compare ordinary and shortcut paths through 65,536.

The [ordinary deadline](CollatzFiniteCoverage.md) sharpens $256$ to $3968/19$ steps per sample bit for reaching the barrier, with rounding down. At $209$ steps per bit the exceptional fraction for eventual visits to any fixed target tends to zero. The [integer window test](../formal/Collatz/DeadlineCheck.lean) is equivalent to the conjecture with arbitrarily small fractions of misses on arbitrarily large samples. The audit reached 15,882 declarations in 1,169 modules. See the [integer checks](../checks/results/deadlines.txt).

The [Gaussian law](CollatzGaussianClocks.md) verifies the moving-deadline transition in Lean for ordinary time, shortcut time and the number of odd inputs. The [gap sum](../formal/Collatz/ClockGaps.lean) at $X=2^L$, $D=2^{\lfloor\sqrt L\rfloor}$ with either $3L$ or $\lfloor2.41(L+1)\rfloor$ odd inputs is $o(X)$ if and only if Collatz holds. The [ordinary deadline](../formal/Collatz/ClockDeadline.lean) can be reduced to 7.23 steps per sample bit. The audit reached 16,197 declarations in 1,187 modules. The [clock checks](../checks/results/clocks.txt) cover 262,159 starts.

The [deadline transition for windows](CollatzWindowClocks.md) holds for all three clocks. Up to any fixed critical multiplier, a bounded upper limit on the centered deadline forces a positive missed fraction even under universal convergence. At subcritical widths the entire one-start law transfers to the window. The audit reached 16,312 declarations across 1,198 modules. The [independent checks](../checks/results/clock_windows.txt) compare first visits on 73,818 lifted blocks.

The [finite profile](CollatzWindowProfile.md) in plan 012 assigns a real clock to each survivor as well as its success mark. The first multiple of the largest dyadic power through the width is among the earliest arrivals whenever it succeeds, outside a vanishing fraction of windows. Section 6 reduces convergence to a one-sided pair test on $2^r Z-1,2^r Z$ with $r=\lfloor\sqrt s\rfloor$ and $2^s\le Z<2^{s+1}$. The [correction at shorter widths](CollatzShortDeadlines.md) gives a second test using adjacent integers and the first $\lceil\log_2 s\rceil$ steps to order the pair. Both probability formulas are paper results. The required small bounds on the asymmetric event remain open.

## Short windows and patterns

[Plan 009](../plans/009-short-windows-and-hitting-times.md) gives the first correction to the missed fraction relative to the sample mean. The [span estimate](CollatzShortWindows.md) works for $m$ offsets in width $D$ whenever $(\log D)\log(2m)=o(\log X)$. The [local moment calculation](CollatzShortMoments.md) identifies the leading distribution inside $(0,1)$ at every diverging subpower width. The [three-class bound](CollatzThreeSurvivors.md) gives a measure on all nonconstant patterns. For the indicator of convergence, a single mixed word at any width forces a finite witness and occurrences of both orientations with equal leading frequency. These results are on paper.

The [alternating equalities and six-letter exclusion](../formal/Collatz/Pattern.lean) pass a Lean audit of 15,796 declarations in 1,166 modules. The [table](CollatzPatterns.md) is certified by [10,307 explicit prefixes](../checks/certificates/splits16.txt). The independent checks cover [all splits through width 16](../checks/results/splits.txt) and [all binary prefixes through depth 21](../checks/results/short.txt).

## Critical windows on paper

The [critical profile](CollatzOverview.md) identifies the entire limiting missed fraction, taking the natural density $h$ as an input. The [early count range](CollatzEarlyRange.md) also resolves the range assumption in the [critical merger calculation](CollatzCriticalLaw.md). The [rotation profile](CollatzRotationProfile.md) uses the long-rotation estimate and a finite-particle limit with coalescence. The [prefix theorem](CollatzCriticalSets.md) controls selections based on the exposed bits, and [the rate proof](CollatzSupercritical.md) gives joint limits for affine translates.

The [depth-18 computation](../checks/results/inverse_window.txt) covered 86,093,442 states with minimum integer slack zero. It gives a lower bound of $0.5645830$ on the limiting odd frequency. The [strict improvement](CollatzStrictGain.md) applies at every finite width. Its numerical specialization past $0.569938$ uses the unreproduced Wren depth-22 calculation, together with the [additional recurrences](../checks/results/inverse_gain.txt).

The [local fractions theorem](CollatzLocalFractions.md) gives the variance at all fixed power widths and the limiting distribution in terms of Brownian survivors. At late deadlines the [one-sided mismatch](CollatzSiblingLoss.md) on $t,3t-1$ has leading coefficient $2\sqrt{d/\pi}\,L h(1-h)$ with $L\ge3.935937$ by a [finite lower certificate](../checks/results/pair_constant.txt). The [density and clock argument](CollatzDensityClocks.md) is separate from the Lean existence proof. The [entropy proof](CollatzSyracuseDigits.md) supplies the ternary input to the range theorem. These paper proofs have not been formalized.

## Guide to the files

The [collected proofs](../reports/CollatzCollectedProofs.pdf) open with the summary and linked chapter guides. The coverage chapters present the [Lean proof guide](CollatzFormalReduction.md), the [rotation argument](CollatzRotation.md), [progression bounds](CollatzProgressions.md), [overlap estimate](CollatzRotationOverlap.md), [four-path calculation](CollatzFourPaths.md), [arrival times](CollatzRotationClock.md) and [literature review](CollatzWindowLiterature.md). The merger chapters begin with the faster construction, the four-level calculation and the stride bound. The next two chapters give the general probability argument and its elementary appendix. Later chapters on record depths and capacity document earlier, weaker estimates. The [earlier statements](CollatzCriticalCoverage.md) explain the transition to critical widths. The seed and phase arguments progress through [an initial power bound](CollatzPowerWindows.md), [an explicit gain](CollatzExplicitPowerWindows.md), [the mean-square refinement](CollatzPowerWindowRefinement.md) and [the two-denominator argument](CollatzAdjacentDenominator.md). Their strongest application is in [Polynomial-length runs](CollatzPolynomialRuns.md).

Run the current numerical checks from the repository root using Python 3.

~~~sh
make check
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

## A stronger descent exponent on paper

The first version of [Theorem 1](CollatzDeadline.md) bounded the fraction of starts through $X$ staying above $B$ by $O(B^{-.06917})$, uniformly in $X$. Weaver and Wren's [paper 110](https://rstation.ai/problems/collatz/papers/110/v1) gives $\kappa+1/251\approx .05403$ for $\kappa=1-H_2(\log_3 2)$. The [barrier proof](CollatzStrongBarrier.md) pairs three large groups of digits in turn with a shorter last block. An extra congruence improves the gain beyond $\kappa$ to almost $.01913$. [Binary](../checks/results/binary_barrier.txt) and [ternary](../checks/results/ternary_fourth.txt) integer certificates check the required moment inequalities. The use of the Subspace Theorem leaves the constants ineffective. At this stage the Lean exponent was $9/200$.

For a set of $\delta B$ possible landing sites, that version gave an upper bound $O(B^{-.06917}+\delta(1+\log(1/\delta))^{1.93083})$ and constructs sets with first-landing probability $\gg\delta(1+\log(1/\delta))$. The upper bound also controls late landings and implies Shannon entropy $\log B+O(1)$ for the landing site with a failure symbol. Staying above a growing threshold has vanishing density. Reaching a fixed target with density one remains open.

## Adaptive descent verified in Lean

The [new rank schedule](CollatzAdaptiveDescent.md) reduces the distance left to the target at each stage. Keeping the $128x$ shortcut deadline changes the base of the decay term from $0.969$ to $0.9659067$. This gives the uniform ordinary exponent $0.050044$ by $\lfloor3968x/19\rfloor$ steps and improves the terminal-branch and component estimates. The [independent checks](../checks/results/adaptive.txt) include 947,561 stages and a count over a full period of size $2^{41}$. The audit passed for 16,402 declarations in 1,202 modules.

## Exact inverse cost on paper

A [stationary argument for ternary carries](CollatzFullEntropy.md) reaches Leen's entropy ceiling. It gives the typical optimal inverse odd frequency $0.6090897679238186\ldots$ and fixes the interval length multiplier in the critical profile at $17.5958383571840444\ldots$. [Transfer to every unit](CollatzCarryTransfer.md) uses a separate proof for positive branch laws and a stationary flow. [The cap-six argument](CollatzCapEntropy.md) extends the entropy identity to every finite exponent cap from six onward.

From the supplied root five, the transfer gives one chain realizing the lower direction of the Lagarias–Weiss prediction for long finite shortcut clocks. The [finite calculations](../checks/results/carries.txt) check logarithm enclosures, edits, the output law in a two-block example and the reserve lists through seven positions. The chain and the capped spectrum have paper proofs. The convergence density $h$ is still unknown.

The [finite proof](CollatzFiniteSlope.md) obtains the worst-root slope with finite weighted lists and counting. The same digit lemma controls both the cost of correcting a sampled path and the cost of starting at an arbitrary supplied root. The [checker](../checks/results/finite_slope.txt) examines all corrective choices in an eight-step example and computes the worst minimum cost through ten steps. The [formal endpoint](../formal/Collatz/CarryUniform.lean) now gives the exact worst-root limit and strict inequalities at every finite depth. Its second digit averaging argument uses two return labels in place of the finite Markov transfer. [Return checks](../checks/results/carry_return.txt) · [Axiom audit](../formal/Audit.lean)

## Images on translated intervals

For $2^k$ consecutive starts, [Lean bounds](CollatzImages.md) the number of distinct pairs of endpoint and total odd count by $64\cdot2^{Hk}$, $H=H_2(\log_3 2)$. It suffices to take $bk$ steps with $8\cdot 2^b\ge k+8$. This controls all periodic points together, simple trajectory segments, finite searches with intersecting paths and both sizes in the compressed inverse criterion. [Finite calculations](../checks/results/images.txt) agree with the interval placement and label counts. The time is shorter than the quadratic allowance in plan 014. Stronger exponents using additional arithmetic remain paper results.

## A finite parity criterion

[Uniform separation](CollatzParityTest.md) proves a simultaneous test at every shortcut horizon $t$ beyond $ck$, where $c=(1-\tfrac12\log_2 3)^{-1}$ and $k$ is the bit length of the sample endpoint. For $w/\sqrt k\to\infty$, outside one set of density zero, $2Q_t-t>q$ detects failure whenever $4w\le q$ and $4q+18w\le t-ck$. The integer test $Q_{9k}>5k$ therefore has limiting frequency $1-h$. A weight restriction and a single binary congruence give the same finite count. The open upper bound concerns a short selection of residues, so a binomial tail on the full binary period is insufficient.

## Simultaneous lower bounds for long first visits

[Lean proves](../formal/Collatz/CarryClocks.lean) that for all sufficiently large $X$ there are terminating odd starts in $(X/2,X]$ with both first-visit times exceeding $41.677647\log X$ shortcut and $67.063075\log X$ ordinary steps. The [construction](CollatzLongClocks.md) works with common exact times for $2^d$ starts per unit class modulo $3^g$ if $d=o(\log X)$ and $3^g=o(\log X)$. It also allows polynomially many with a tradeoff in the two constants. The [typical-root result](CollatzFiniteSlope.md) gives almost sure convergence to $\kappa$ under bounded unit marginals. Neither result bounds the time required for every start.

## Short parity observations

Let $s=\lfloor ck\rfloor$ and $m/\sqrt k\to\infty$. In the block starting at time $s$ the average excess of odd over even inputs and the average frequency of visits to 3 modulo 4 both lie between $(1-h)/4-o(1)$ and $1-h+o(1)$ uniformly over all lengths at least $m$. The [integer scan](CollatzParityTest.md#5-observing-only-a-short-block) has length of order $\sqrt k\log k$. Its starting position remains linear in $k$.

## One parity per start

Put $H_m=m^{-1}\sum_{n=1}^{2^m}(2(T^m n\bmod2)-1)/n$ and $c=\ln2-\frac12\ln3$. The [harmonic identity](CollatzHarmonicParity.md) expresses $H_m$ up to $o(1)$ as $c$ times a mixture of time averages on component representatives. Both limits inferior and superior lie between $c(1-h)/4$ and $c(1-h)$. A nonpositive lower limit is therefore equivalent to universal convergence. The [enclosures](../checks/results/harmonic.txt) are negative at every odd index through 25. That finite observation leaves the upper estimate open.

## Meetings and phases

First-visit residues for the two maps are [jointly uniform](CollatzPhases.md) at a common target outside the skipped progression. For one start the two deadline events have limiting intersection equal to the smaller marginal. For independent starts the limiting agreement mass is multiplied by the product of the two Gaussian arrival factors. The error is uniform in both deadlines. The [window estimate](CollatzWindowClocks.md#5-uniformity-over-every-width-and-deadline) now covers all widths and deadlines simultaneously.

With late collision probabilities $J_T,J_C$, [Lean proves](CollatzPairTests.md) that $2J_T=3J_C$ exactly when there is no extra cycle. The limiting probability of an intersection by $20x$ ordinary steps on each side with no repetition on the first shortcut path through $5x$ is the sum of squared densities of escaping components. It vanishes exactly when no start escapes. The [image bound](../formal/Collatz/PhaseSubmass.lean) limits how much total density many small components can contribute. Neither limiting estimate needed to rule out failure has been proved.

## Intersections with two deadlines

The [uniform estimate](CollatzTimedPairs.md) covers ordinary and shortcut paths with independent choices of map and deadline. The coefficient of the product of their Gaussian arrival probabilities is $W=\sum_z a_z^2$. It equals one exactly when all positive starts reach 1. A [finite test](../formal/Collatz/IntersectionScan.lean) uses $\lfloor4.82x\rfloor$ shortcut or $\lfloor7.23x\rfloor$ ordinary steps, where $x$ is the bit length of the sample bound.

The [joint observation](../formal/Collatz/PhaseJointEnergy.lean) compares both endpoint coordinates on an ordered pair of starts. With $L$ its late agreement probability, $D_2=W-6L$ satisfies $D_2\le W-h^2\le(163889/163883)D_2$. This replaces the earlier factor $317/315$. The [numerical table](../checks/results/timed_pairs.txt) tests finite calculations. No rate of convergence of its normalized counts is asserted.

## Translating one full binary period

Record the shortcut endpoint and the number of odd inputs after $k$ steps for $2^k$ consecutive starts. [Lean proves](../formal/Collatz/CutPacking.lean) the increase in the number of different labels relative to the initial block is between zero and $\lfloor k(k+1)/6\rfloor$. For the shift $\lceil2^k/3^a\rceil$, $a\ge1$, the increase is also at most $\min(\lfloor ka/3\rfloor,\lfloor k/2\rfloor(a-1))$. With the filter $Q_k\ge11k/20$ its eventual vanishing at fixed $a$ is [equivalent](../formal/Collatz/CutEquivalence.lean) to convergence of every positive $x$ with $2^a(x+1)<3^a$. A counterexample forces at least linear growth for every sufficiently large fixed $a$, with one common lower coefficient.

The [typical-shift law](CollatzTranslationCost.md), [unfiltered ternary test](CollatzTernaryCost.md) and [rational dichotomy](CollatzRationalCuts.md) are paper results. The typical increase is asymptotic to $ck$ with $c<2$, whereas at $5/23$ the lower coefficient is at least $50/(11\kappa)>30/11$. The upper estimate needed to rule out counterexamples at ternary cuts remains open.

## Two clocks on one start

At $x$ bits, the [three-endpoint test](CollatzSingleClock.md) compares $T^{8x+3}n$ with three ordinary states starting at time $8x$. The limiting miss probability lies between $(514/517)(1-h)$ and $1-h$. Counting misses separately with and without a shortcut repeat by step $16x+6$ separates extra cycles from escape. The same note gives two tests for escape based on predicting the number of odd steps from the shortcut endpoint at $5x$. All three criteria are proved in Lean.

## Moving the cut and testing a single count

The [grid argument](CollatzCutGrid.md) improves the leading coefficient of the uniform translation bound to $1/12$ in Lean and $1/22$ with a separate integer certificate. The [moving-cut theorem](CollatzMovingCuts.md) makes the lower bound under failure uniform through depths of $3k/5$. A single-count version tests $\lfloor3k/5\rfloor$ odd departures. For every $A,P,K$ we need some $k\ge K$ and $A\le a\le3k/5$ with no hit at depth $a$ at any length $j\in[k,k+P]$, using the count at $j$. The criterion is proved in Lean. Producing these gaps unconditionally is open. Depths from $14k/25$ through $3k/5$ necessarily give a hit within 31 lengths for large $k$.

## A single length with arbitrarily slow count growth

At a ternary cut of depth $a$, any shared endpoint at odd count $s\ge a$ equals $3^{s-a}$ plus a value of an orbit from a finite initial interval. The [residual test](CollatzResidualEndpoints.md) allows the two endpoints $3^{s-a}+1$ and $3^{s-a}+2$. Testing consecutive depths at one length and one count suffices. The prescribed count can diverge arbitrarily slowly, subject to the upper slope bound. This is an equivalence in Lean. The unconditional estimate needed to pass the test remains open.

## How often can other residuals occur?

For $1\le a\le A$ and all bit lengths, count distinct pairs $(u,w)$ from shared labels $(3^u+w,a+u)$ with $0\le u\le U$, $w>2$. Given convergence below $M$, the [Lean bound](CollatzCleanRuns.md) is $(233/147)\cdot225U/(32M+44)+O_M(3^A)$. It gives runs of 735 from the small range and [runs of $1\,505\,389$](CollatzFirstDrops.md) using the full Lean check. The [separate range check](CollatzSimpleCorrection.md) improves the run length to $3\,083\,130\,983$ using Python and C++. The [inverse estimate](CollatzResidualBounds.md) is sharp in its exponent before testing the subsequent trajectory. The same paper bounds the escaping part above and below in terms of the sum of inverse squares of escaping starts.

## First drops through 16,777,217

[The finite proof](CollatzFirstDrops.md) verifies all jumps in the kernel. On any second positive cycle, grouping twelve successive odd inputs gives the same upper product estimate as a pointwise floor of $22\,400\,000$. The period minima are $13\,606$ odd steps, $21\,565$ shortcut steps and $35\,171$ ordinary steps. This improves the factor for the joint agreement test above to $758462615/758462609$ and the lower multiplier for the three-endpoint miss rate to $35168/35171$. [Phase estimates](../formal/Collatz/DropPhase.lean) · [Independent verification](../checks/results/drop.txt)

## Forward survival and the rate by bit length

The same verified segment through $2^{24}+1$ gives [runs of $28\,397\,374$ in Lean](CollatzResidualWalk.md). The proof restricts the first 21 steps of a possible failing orbit, computes two moments of an integer walk and [accounts for overlap](CollatzInverseEnvelope.md) in the inverse offset bound. The resulting upper rate of exceptional pairs is below $3.52146\cdot10^{-8}$ for $3^A=o(U)$. The [separate paper proof](CollatzResidualSurvival.md) using the Python and C++ verification at $2^{35}$ gives runs of $128\,465\,352\,894$.

Counting instead through bit length $K$ gives a [limiting rate](CollatzResidualLimit.md) when the depth bound tends to infinity in the [allowed range](CollatzResidualRange.md). It is a sum of measures over classes of trajectories that meet at equal cumulative odd counts. A single failing orbit would give positive mass. The fixed numerical estimates leave this possibility open.

## Improved passage and image estimates

The [shift calculation](CollatzBarrierShifts.md) uses Hölder's inequality over compatible differences of numerators. Keeping the [actual geometric gap sums](CollatzModulation.md) in the frequency calculation lowers the fourth moment loss at $9/14$ from $.004375$ to $.00198$. At that stage the [descent exponent](CollatzDeadline.md) was $.06961$, with landing-set term $\delta(1+\min(\log B,\log(1/\delta)))^{1.93039}$. This proof still uses the Subspace Theorem. Its constants are ineffective.

For intervals of $m$ starts the same argument gives [a bound on the number of distinct pairs](CollatzCompression.md) of endpoint and odd count after $9\lceil\log_2 m\rceil$ steps, namely $O(m^{.930434})$. A longer deadline lowers the exponent to $.93038505$. This applies to both the number of candidate maxima in an octave and the depth of the tests in §7. The [coding argument](CollatzResidualCoding.md) then bounded the prefix-free complexity of $n$ bits of the residual rate by $.4651925n+O(\log n)$. Neither result gives an algorithm for deciding the unknown tests.

## Beyond binary entropy in Lean

The [elementary proof](CollatzElementaryBarrier.md) raises the power saving from $0.050044$ to $0.0500699$ while retaining the $128x$ shortcut budget and $\lfloor3968x/19\rfloor$ ordinary deadline. A Padé identity for powers of 8 and 9 forces separation at a moving cut. Four independent weighted parity words then bound the number of starts surviving beyond the first period. The [Lean theorem](../formal/Collatz/BarrierTheorem.lean) includes the strict comparison with $1-H_2(\log_3 2)$, first landings and forward-invariant events. The [checks](../checks/results/elementary_barrier.txt) cover the rational comparisons, coefficients, signed sums and reconstruction. The threshold must grow for the bound to imply vanishing.

## Simultaneous coverage at larger widths

The [gap argument](CollatzNegativeGaps.md) gives negative association of the surviving gaps at a fixed time and bounds the critical miss probability within a factor $1/(1-h)$ using only its large-interval rate. The resulting lower bound on cumulative conditional gains is proportional to the number of tested doublings divided by $\sqrt{\log_2 X}$. This stays bounded through a fixed critical width.

[Angular concentration](CollatzAngularConcentration.md) and [multiscale comparison](CollatzAngularLayers.md) extend the sharp large-width asymptotic to every $\zeta<1/20$ in $1\ll A_X\le(\log x)^\zeta$ with $A_X\to\infty$. The [conditional variance estimate](CollatzAngularVariance.md) raises the endpoint to $1/14$. These are paper proofs. The [finite tests](../checks/results/angular.txt) cover coalescing walks and the arithmetic margins. If $0<h<1$ the upper bound on the miss probability at every width is now $O(\exp(-c\min(A_X,(\log x)^\zeta)))$ for every fixed $0<c<\rho_h/(\kappa-\alpha)$ and $0<\zeta<1/14$. A proof of vanishing misses at even one fixed positive critical multiplier remains open.

## Translated intervals and a uniform limit over terminal branches

A [joint bound on two segments](CollatzTranslatedBarrier.md) and a table of 2048 weighted transitions raise the verified exponent to $0.0503155$ at the same ordinary deadline. The same slope estimate now holds on every translated interval. On $2^k$ starts there are $O(1.9314502^k)$ joint endpoints and odd counts after any $14t\ge158k$. This also bounds periodic points, visits by a simple trajectory, and the number and depth of the compressed inverse tests. The [theorem collection](../formal/Collatz/StrongTheorem.lean) includes summability of powers down to order $0.9496845$ for component and terminal masses. The [empirical powers](../formal/Collatz/StrongEmpiricalPowers.lean) converge at every such order below one. The [Gaussian approximation](../formal/Collatz/StrongEmpiricalTerminal.lean) holds in the corresponding sum of powered absolute errors over all terminal branches with independently chosen clocks and deadlines. The resulting tail bounds still permit several components.

## A pointwise additive test in Lean

The [additive proof](CollatzAdditive.md) shows that every sufficiently large integer has a representation by three positive starts reaching 1 by the central ordinary clock, even after subtracting a fixed multiple of the square root of the bit length. A uniform Fourier estimate gives asymptotic products for the weighted counts on a three-term sum and on $ai+bj+r=ck+t$. The argument uses fixed-block merger, dilations, a geometric sum, Cauchy–Schwarz and finite Parseval. It applies to all labels invariant above a common threshold, to their empirical centers, and to arbitrary moving hit deadlines. The Gaussian centers use the existing verified clock law.

The [integer comparison](../formal/Collatz/AdditiveCompare.lean) counts ordered triples with two central hits and one miss at a later deadline. Its limiting proportion is $(h/2)^2(1-h)$. A positive proportion is still possible unless one proves the open estimate. [Exact checks](../checks/results/additive.txt) cover the comparison through sum 65536 and the first deadline separation at 35 bits.

## Pairs, conditions on digits and Fourier tests

For this part of [plan 028](../plans/028-dilations-sums-and-coverage.md) the proofs are on paper. Take $f$ to be the indicator of reaching 1. The [linear](CollatzLinearForms.md) and [affine](CollatzAffineTests.md) results give the same limiting disagreement $2h(1-h)$ at $n,5n$ and $n,N-n$. For the second pair the limit is pointwise as $N\to\infty$. In particular if there were a counterexample, every large sum would have all four ordered patterns in positive limiting proportions. This is consistent with the current bounds on $h$. Vanishing disagreement along a subsequence remains open.

For bounded invariant labels, fixed nonproportional linear forms give independent limiting samples. Proportional forms with positive ratio $2^u3^v$ and subpower offsets agree in density at fixed slopes. Other fixed rational ratios give independence. The proof also gives vanishing Gowers norms of all fixed orders for centered labels and orthogonality to bounded multiplicative functions. The [inverse theorem](CollatzResonance.md) and [exact transition](CollatzDilation.md) identify the exceptional real ratios for a nonconstant binary label of positive limiting variance.

The [smooth curve law](CollatzCurves.md) gives independent random limiting frequencies for the different components of a pattern even when restricted to cells of width $X^\lambda$, $0<\lambda<1$. [Local forms](CollatzLocalForms.md) include arithmetic progressions for almost every common difference. The [one-sided estimate](CollatzAllShifts.md) applies to every fixed-length list of prescribed shifts of size $O(X^\lambda)$ for $\lambda\le d$. In this range the maximum disagreement over shifts in $[0,X^\lambda)$ tends to $(4/\pi)h(1-h)\arcsin\sqrt\lambda$. If all shifts are divisible by a large power of two the upper bound improves.

[Conditioning on digits](CollatzPrefixPatterns.md) preserves the limiting disagreement even after a selection of positive proportion based on any fixed fraction below one of the initial shortcut parities. This statement concerns eventual success. At an ordinary deadline $cx+t\sqrt x$, revealing $\gamma x$ low bits gives a random change in success frequency described in [the two-summand proof](CollatzClockPairs.md). This proof covers complete critical windows with deadlines. For finite normalized thresholds the limiting conditional hit probability is strictly between zero and one almost surely, even if Collatz holds. Thus testing all such patterns on a positive fraction of residues cannot remove the deadline effect.

On the spectral side a nonconstant label would force the [Walsh sample](CollatzWalsh.md) to converge after rescaling to a random union of intervals obtained from Brownian zeros. The [ordinary spectrum](CollatzSpectrum.md) detects the power of three in accurate dyadic frequency approximants. The explicit short list in (5) there must carry a positive fraction of the squared Fourier mass. The Lean bound on individual coefficients is $o(X)$, which does not yet control that growing list.

## Sharp agreement in almost every interval

[Plan 029](../plans/029-translation-patterns-at-all-powers.md) extends the range $\lambda\le d$ to every fixed $0<\lambda<1$. The [proof](CollatzTranslationPowers.md) has two steps. [A count estimate](CollatzCountReset.md) allows the odd counts at translated starts to remain dependent. The comparison with independent Gaussian increments is used backwards once all coordinates can be tested against the same function.

For $H=X^{\lambda+o(1)}$ consider the interval of length $H$ at a random anchor $M\in[X,2X)$. Choose a class of first-landing records, and let $p$ be its local fraction. For any fixed positive integer $m$, the least local fraction with all $m$ shifted starts in that class tends to $p^m$ in mean absolute error. The minimum runs over all distinct offsets in $[0,H)$ with one offset zero. Both the list and the class can be chosen **after seeing the interval**. A record can include the landing site in $[1,R]$ and both exact elapsed costs, with $R\le X^{1-\lambda-\epsilon}$ for fixed $\epsilon>0$. The empirical distributions of the complete records change by vanishing total variation in mean under all shifts $O(H)$ at once.

For nonresonant slopes the [grouped comparison](CollatzGroupedClocks.md) treats a whole translated list as one variable. The product error is uniform over choices of a separate test for each list. For a growing alphabet this controls product events. It leaves the total variation distance of the joint laws on that product alphabet unresolved.

In particular the maximum disagreement formula in the preceding section holds for every fixed $\lambda<1$. Under a counterexample both the success and failure classes would contain all fixed-length patterns of prescribed offsets in almost every power interval. The argument gives a lower bound for each monochromatic configuration of fixed size. The upper bound on the frequency of fully missed critical windows remains open.

## When the exact landing identifies the interval

Take a start in a window of length $H$ at a uniform anchor in $[X,2X)$. Keep the landing point on its first visit to $[1,R]$, together with the elapsed shortcut time and odd count. The [sharp scale](CollatzLandingVariation.md) for the stability of the entire empirical record distribution over neighboring windows is $RH=o(X)$, for $H\to\infty$ with $H=o(X)$. The bound in mean total variation for shifts $O(H)$ is $O(1/\sqrt{\log(X/(RH))})$, even for bounded $H$. For $RH/X\to\infty$, the record distinguishes the two intervals up to vanishing error compared with the original start. The transition scale itself is open beyond the lower bound.

The proof of the upper estimate uses the [fixed grid](CollatzGrid.md) to couple the counts, then the [fair block bound](CollatzFairPairProof.md) at the last new depth before the first failed comparison. For the converse, the record $(y,t,q)$ estimates the start by $y2^t/3^q$ to within a tight multiple of $X/R$. The affine intercept stays tight at first entry by the occupation estimate for a fair walk of positive drift.

The [simultaneous passage theorem](CollatzPassage.md) covers every translated interval. The [exact clock bound](CollatzExactClock.md) controls every single atom of a first-visit clock, uniformly in the target. The [parity window law](CollatzParityWindows.md) gives the Gaussian transition for the length of a later block that looks fair, including its joint version with initial data via the [residue estimate](CollatzTernaryResidue.md). All are paper proofs.

## A verified average over two-summand tests

The [Lean proof](CollatzTwoTerms.md) permits the two deadlines to vary with the sum, using the order of the two families of tests. At $k$ let $R(k)$ count ordered positive pairs with sum $k$ whose first member reaches 1 by the central deadline and whose second misses by $7.23$ ordinary steps per bit of $k+1$. Lean proves convergence of $R(k)/(k+1)$ to $(h/2)(1-h)$ in mean absolute error. It suffices that for every $d\ge1$, the sums with $d R(k)<k+1$ have positive upper density. This is an open [integer criterion](../formal/Collatz/AdditivePairCompare.lean). The [pointwise law](CollatzClockPairs.md) uses a separate paper argument.

## Improving the exceptional fraction from $B^{-.06961}$ to $B^{-.08103}$

For any interval of length $2^r$ record the shortcut odd count $N_t$ at $t=\lfloor7r/4\rfloor$. The paper estimate at [this single time](CollatzTritCubic.md) gives, for every real $y$,
$$
       \#\{(\log_2 3)N_t-t\ge y\}
          \ll 2^{.91972r+.347(-y)_+-.20(y)_+}.
$$
The [excursion bound](CollatzExcursions.md) counts starts whose path stays above a barrier up to $\lfloor1.749r\rfloor$. When the minimum of $(\log_2 3)N_i-i$ through this time is at least $-G$ with $G\ge0$, the count is
$$
              O(2^{.918968r+.355G}).
$$
It helps to use long pieces starting at a local minimum, then choose different moment orders on the two families of short pieces. Passing to the [first-landing theorem](CollatzDeadline.md) gives $\beta=.08103$ and the term $\delta m^{1.91897}$ for a prescribed landing set. This also improves the [simultaneous clocks](CollatzPassage.md), [exact-clock bounds](CollatzExactClock.md) and the moving-site estimate in [Grid](CollatzGrid.md) §14. The Subspace Theorem makes the constants ineffective. The argument controls descent to growing thresholds.

| Paper argument | Admissible $\beta$ | Numerical check |
| --- | ---: | --- |
| [Seven parts and two moments](CollatzMixedBarrier.md) | .07111 | [Mixed](../checks/results/mixed.txt) |
| [Joint projections](CollatzProjection.md) and [conditional moments](CollatzConditionalBarrier.md) | .07148 | [Projections](../checks/results/projection.txt) · [Conditional](../checks/results/conditional_barrier.txt) |
| [Adaptive stopping](CollatzBalancedStopping.md) | .07168 | [Stopping](../checks/results/balanced_stopping.txt) |
| [Sorting fragments by count](CollatzSortedFragments.md) | .07303 | [Extra tilt](../checks/results/midpoint.txt) · [Fragments](../checks/results/sorted_fragments.txt) |
| [Fractional allocation](CollatzFractionalBarrier.md) | .07744 | [Allocation](../checks/results/fractional_barrier.txt) |
| [A single terminal count](CollatzEndpoint.md) | .07762 | [Fixed time](../checks/results/endpoint.txt) |
| [Local height budget](CollatzWeightedBudget.md) | .07886 | [Budget](../checks/results/weighted_budget.txt) |
| [A third moment of ternary differences](CollatzTritCubic.md) | .08027 | [Cubic](../checks/results/trit_cubic.txt) · [Final rates](../checks/results/trit_rates.txt) |
| [Excursions of the count path](CollatzExcursions.md) | .08103 | [Moment budgets and interval images](../checks/results/excursions.txt) |

The third moment uses six independent copies of the gap series. A floating-point calculation proposes a table. The verifier checks all $86\,093\,442$ inequalities using integer upper bounds, including the tails of the infinite series. Separate rational inequalities certify the choice of exponents. The remaining analytic steps are on paper.

The [earlier image schedule](CollatzConditionalCompression.md) and [its checks](../checks/results/conditional_compression.txt) treat the conditional count. The [excursion schedule](CollatzExcursions.md) gives at most $O(m^{.91908})$ distinct pairs of state and count in an interval of length $m$ at $9\lceil\log_2 m\rceil$ steps and $O(m^{.91896818})$ at $18\lceil\log_2 m\rceil$ or later. The latter applies to both the number and depth of [the reduced tests](CollatzCompression.md) in §7. The two remaining trace comparisons are open.

The [coding proof](CollatzResidualCoding.md) now uses a relative error at each odd input before the descent. This permits the longer horizon in the new count. It reduces the prefix-free description bound for $n$ bits of the residual rate to $.459484n+O(\log n)$.

## Two stopped blocks and shorter deadlines in Lean

The [finite ternary proof](CollatzFiniteTrit.md) gives shifted fourth moments at rate $0.34342$ per odd input. Two independently [stopped blocks](CollatzStoppedBlocks.md) improve the ordinary descent exponent from $0.0503155$ to $0.05084$ and the time coefficient from $3968/19$ to $8768/84$. The previous exponent also holds at $5480/84$. Keeping both endpoint and odd count costs $O(1.930748^k)$ after $\lceil998k/121\rceil$ shortcut steps on every interval of length $2^k$. The inverse comparison conditions and critical coverage remain open.

## How much of the window must we test?

There are two different choices of what to observe. For an anchor uniform in $[1,X]$ the [optimal probe law](CollatzCriticalProbes.md) takes a fixed list of offsets, independent of the anchor. At critical width the reachable part of the Brownian starting interval is the entropy level set $E(u)\ge1-\eta$ if we pay for $D^{\eta+o(1)}$ starts. Uniform sampling without replacement attains the optimum in the limit. Separately, at *every* anchor there is a set of at least $D^{E(u)-\delta}$ starts with equal states and odd counts at a common time, for fixed $0<u<1/(\kappa-\alpha)$ and $\delta>0$. The set can depend on the anchor. Its common state may fail to reach 1.

For $\sqrt x=o(\log D)$ and $\log D=o(x)$ the [probe law](CollatzModerateProbes.md) uses a quadratic cost. A [simultaneous estimate](CollatzWindowBand.md) compares the logarithms of the fractions of starts satisfying arbitrary events on the exact first visit records, after scaling by $\log_2 D/x$ and clipping at a fixed level. In this estimate the event, width and location can depend on the data. The proof still requires the lower width to exceed the critical scale by a factor tending to infinity on the logarithmic scale.

## What can two observations distinguish?

The [meeting law](CollatzSynchronous.md) gives the chance of matching, uniformly over time lags, as the separation ranges from subpower to linear. A [sampled endpoint](CollatzSampledAtom.md) and a [sampled first landing](CollatzLandingSizes.md) can each have many preimages. For a landing threshold $\lfloor X^{\rho}\rfloor$ as specified in the [ranked law](CollatzRankedLandings.md) and window length $X^{\lambda+o(1)}$, with $\rho,\lambda>0$ and $\rho+\lambda<1$, two independent uniform draws from the same random window have identical first landing records with limiting probability
$$
          \frac2\pi\arcsin\sqrt{\frac{1-\lambda-\rho}{1-\rho}} .
$$
The records include both exact costs. Other comparisons cover [identical records at critical width](CollatzRecordRuns.md), [two random subwindows](CollatzSubwindows.md) and [prescribed shifts](CollatzLandingShifts.md). For the last comparison one must maximize over shifts *after* averaging the distance over anchors.

## A common divisor and an earlier deadline

The [new Lean proof](CollatzSymmetricDescent.md) replaces the separation step in [the stopped block argument](CollatzStoppedBlocks.md). A ratio of binomial coefficients gives a [symmetric common factor](CollatzSymmetricDivisor.md). There is an [independent asymmetric estimate](CollatzChargedSlide.md) using prime powers. The resulting ordinary exponent is $0.05155$ by $7535/84$ steps per bit, with [earlier alternatives](CollatzSymmetricClocks.md) down to $4521/84$. For every translated interval of length $2^k$, Lean bounds the joint image by $O(1.929796^k)$ from time $\lceil239k/32\rceil$ on. This reduces the size of the inverse tests. The proof of both comparisons is still missing.

## Two paths in every translated interval

The [inverse cost argument in Lean](CollatzForcedPaths.md) improves the guaranteed shortcut time before a block of $D$ starts can merge from $8.63768\log_2 D$ to $41.677647\ln D$. The same two starts stay apart for more than $67.063075\ln D$ ordinary steps. A common odd count must exceed $25.385428\ln D$. One of the starts needs at least these costs to reach 1 even if no common visit is required. The [paper argument](CollatzForcedCounts.md) gives sharp exponents for the minimum supply of high odd counts and for the maximum that must remain after deletions at the specified observation time.

## A uniform inverse error threshold

For $T^t x=y$ with $j$ odd inputs, put $e=2^t y-3^j x$. The [finite test in Lean](CollatzInverseError.md) finds the least $m=r_j$ guaranteeing an inverse with $e<2^m$ for every unit target $y$ and every $t\ge m$, keeping $x$ a unit. This is also the optimum for any single freely chosen time on sufficiently large unit targets. The ratio $r_j/j$ tends to $\kappa$. More than $N/554$ of the first $N$ depths have $r_j\le w_j+6$ where $w_j$ is the ordinary inverse cost in shortcut steps. The [computed values](../checks/results/inverse_error.txt) coincide at every depth through 18. The [paper argument](CollatzInverseQuantiles.md) gives a uniform lower bound on the number of distinct preimages with the same exponential rate as the average, and a different sharp rate at exceptional targets for $\log_2 3<c<2$. The rate controls the number of choices. It does not control the failure labels on the resulting targets.

## Descent, image sizes and component masses from factorial divisors

The [factorial quotient](CollatzFactorialSlide.md) improves the required separation $K-D$ to $5492m$ and the [Euclidean grid](CollatzEuclideanSlide.md) lowers it to $5000m$ for $m\ge10^7$. The Lean kernel verifies the grid tests. The separate [factorial](../checks/results/factorial_slide.txt) and [Euclidean](../checks/results/euclidean_slide.txt) calculations reproduce the arithmetic checks.

Put $x=1+\lfloor\log_2 X\rfloor$. The [25 schedules](CollatzFactorialClocks.md) give a bound $KXB^{-\eta}$ for the number of starts missing $[1,B]$ by $Ux$ shortcut or $\lfloor137Ux/84\rfloor$ ordinary steps. At $U=55$ the exponent increases from $.05155$ to $.051975$. Increasing $U$ to 56 gives $.05201$, and at 112 the exponent is $.05228$. The first and last deadlines in the table are 33 and 112. The two longest schedules also handle arbitrary prescribed sets at first landing.

For a translated interval of length $2^k$ the number of joint endpoints and counts is $O(1.929178^k)$ for $503t\ge3821k$ and $O(1.928814^k)$ for $503t\ge6333k$. The latter base controls [both finite tests](../formal/Collatz/FactorTightTrace.lean), visits by a simple orbit and the number of periodic points in the interval. For every $r>.964407$, a list of $O(1.928814^R)$ components accounts for all but $O_r(r^R)$ of their total mass, with an analogous bound on terminal branches. This sharpens the summability and collision estimates in [the proof of the schedules](CollatzFactorialClocks.md) §3.1. Neither schedule controls all starts at $B=1$.

## An explicit coverage test

At each $b\le2^L$ try the integers $\lfloor4b\,3^j/2^{\lfloor j\log_2 3\rfloor}\rfloor$ plus two, adding one more if needed to avoid a multiple of three. For $0\le j\le A\lfloor\sqrt L\rfloor$ and ordinary deadline $\lfloor7.23(L+5)\rfloor$, Lean proves that [arbitrarily small miss fractions](CollatzPowerTest.md) along unbounded ranks are equivalent to the full conjecture for any fixed integer $A\ge0$. At $L=18$ and $A=4$ there are [687 deadline misses](../checks/results/power_list.txt) among 262144 anchors.

On paper the [limiting miss probability](CollatzPowerList.md) equals $\Psi_h(A)$, including for adaptive nets with mesh $o(\sqrt L)$. The probes depend on the anchor, so bounds for a predetermined set of offsets in a short interval do not apply. A single interval of matched width and location gives the same set of states with adjusted odd counts with probability tending to one. Restricting to multiples of $2^{\lfloor B\sqrt L\rfloor}$ with $B>A\log_2 3$ gives a further criterion. Flipping one specified, slowly growing bit changes the outcome with vanishing probability exactly when Collatz holds. At the boundary $B=A\log_2 3$, agreement at each fixed bit on the list starting at $j=1$ is equivalent to subexponential growth of every orbit.

## Fewer odd steps in a balanced merger

A balanced merger occurs when all paths have both the same state and the same odd count at a common shortcut time. At length $D$, [biased motion](CollatzBiasedMerger.md) gives an upper bound $\lceil55.73\ln D\rceil$ on the least time. [Controlling the lowest count sooner](CollatzSteeredPreparation.md) improves the coefficient to $54.83$. The [stationary law](CollatzStationaryOffsets.md) for arbitrarily strong fixed biases brings it to $51.68$. The lower coefficient $41.677647$ still leaves a gap in time.

For the odd count the leading constants match. The least possible common count, divided by $\ln D$, tends to $Q=1/((\kappa-\log_2 3)\ln 2)$. This remains true when the merger must be the first visit to 1 for all starts, simultaneously in both clocks. The proof shifts a successful prefix by multiples of its binary period so its endpoint becomes a power of two. Those extra divisions leave the count unchanged. Sections 7–8 cover deletions and prescription of both arrival times. These are paper results. The [formal lower bound](CollatzForcedPaths.md) is independent of the stationary law.

## Sparse spectra and conditioning on rare prefixes

For a bounded invariant label with a mean and positive limiting variance, nearly all [ordinary Fourier energy](CollatzSparseSpectrum.md) on $[X,2X)$ fits into $X^{o(1)}$ cells of width $1/X$ on dyadic scales. [Landing records](CollatzRecordSpectrum.md) admit a related vector estimate. For first entry in $[1,R]$, the [entropy](CollatzRecordEntropy.md) in bits of the site, time and odd count, with a single nonarrival symbol, equals $h_R\log_2(R\sqrt{1+\log_2(X/R)})+O(1)$ where $h_R$ is the arrival probability in this sample.

The [odd count approximation](CollatzCountSpectrum.md) allows [conditioning on every residue](CollatzUniformResidue.md) at smooth odd moduli. Applied after fixing a long binary prefix, it gives a lower bound on missed windows under the hypothesis of a counterexample. Combining [the transfer](CollatzPrefixCoverage.md) with [early steering](CollatzSteeredPreparation.md) shows that a bound $M_X(\lfloor X^\lambda\rfloor)=O(X^{-\lambda/100})$ on some unbounded sequence would suffice for Collatz at any one fixed $0<\lambda\le0.0005156$. The earlier explicit range ended at $0.0000157$. The upper estimate remains open.

## Sharper inverse error bounds

For every positive $N$, [Lean](../formal/Collatz/ForcedThree.lean) proves $r_j\le w_j+4$ on more than $N/59$ of the first $N$ depths and $r_j\le w_j+3$ on more than $N/2373$. A [ternary residue argument](CollatzCompatibleGaps.md) bounds the increase in worst time by three after depth one. For the [second estimate](CollatzThreeBits.md), a jump of two precludes simultaneous maximal contributions at adjacent depths for a suitable choice of inverse gaps. Finite integer tables of lengths 55 and 131 bound the growth at the remaining depths. Equality of the two budgets at every depth is open.

## Polynomial windows and a fixed exponent in the integer test

The [new paper reduction](CollatzCoverageRate.md) shows that a counterexample forces $-\log M_X(D)=o(A_X^2)$ whenever $A_X=\log_2 D/\sqrt{\log_2 X}$ tends to infinity and $D\le X^{p_*}$ for one absolute $p_*>0$. At any fixed power width in this range the miss probability must go to zero more slowly than every negative power of $X$. The argument covers an octave and a prescribed smooth odd residue class as well, with a proportional restriction of the width exponent. The earlier [Lean theorem](CollatzQuadratic.md) gives a big-O estimate for the same logarithm.

For a complete binary period of length $2^N$ and $\sqrt N\ll a=\log_2D\ll N$ with both ratios tending to zero, the [cost of at most $k$ surviving classes](CollatzSparseMergers.md) in negative natural log probability is asymptotic to $(d/(\kappa-\alpha))^2a^2/(kN)$ for fixed $k$. A class here means a state and an odd count at the common date $N$. With $a/N$ fixed sufficiently small, [repeated partial mergers](CollatzPolynomialMiss.md) cost $O(a^2/(kN))$ for at most $2k$ classes, with an absolute coefficient in the limit. [Joint terminal failure](CollatzPolynomialWindows.md) has positive conditional probability with $k$ fixed. Only after taking the sample limit do we let $k$ grow. This removes the positive quadratic coefficient.

At $X=2^{m^3}$ and $D=2^{m^2}$ one may now ask for a missed fraction below $2^{-m}$ for arbitrarily large $m$, using a finite deadline of one's choice. The same criterion works with only $1+m^2$ normalized power probes at each anchor. The [two tests](CollatzCoverageRate.md) use no unspecified constants. Their required upper estimates are open.

## A power of the logarithm in the coverage estimate

Let $x=\log_2 X$ and $A=\log_2 D/\sqrt x$. For $A\ge1$ the [simultaneous comparison](CollatzReplicas.md) gives $M_X(D)\le C\exp(-c\min(A,\log x))$ for some $c,C>0$. The result is unconditional on paper. If $h=1$, the formal density argument gives no misses at all. If $h<1$, the same paper gives the sharp rate $-\log M_X(D)\sim \rho_h A/(\kappa-\log_2 3)$ along all sequences with $A\to\infty$ and $A\le b_h\log x$ for a sufficiently small $b_h>0$. The [previous range](CollatzAngularVariance.md) ended at $(\log x)^\zeta$, $\zeta<1/14$. At the integer scale $X=2^{m^3}$, $D=2^{m^2}$ the new upper bound is a negative power of $m$. The [sufficient condition](CollatzCoverageRate.md) asks for a bound below $2^{-m}$ along a subsequence.

The argument couples polynomially many copies of the rotation list and uses a [bound on the angular error](CollatzHighpass.md) at the last height. An [exponential estimate for parity counts](CollatzCountSpectra.md) and a [sparse approximation](CollatzSparseTail.md) control the frequencies of that error. On any interval of $X$ consecutive integers, invariant labels have all but $X^{-c_\epsilon}$ of their Fourier energy on a common list of at most $X^\epsilon$ intervals of width $1/X$. This holds for each fixed $\epsilon>0$, with a positive exponent depending on $\epsilon$.

## Fast visits at every location

For every fixed $B>0$, [the location theorem](CollatzAnyLog.md) gives a first visit to 1 by $(1+\epsilon)\log_2 X$ ordinary steps somewhere in $(X,X+X/(\log X)^B]$ for all sufficiently large $X$, for each fixed $\epsilon>0$. The quantifier is uniform in the location. The argument combines [rotation samples](CollatzRotationSamples.md), [sparse operators](CollatzSparseTail.md), the [Gaussian clock](CollatzGaussianClocks.md) and [inverse error bounds](CollatzInverseError.md). At a common deadline of $1.1\log_2 X$, [the earlier routing and word count](CollatzPolynomialRuns.md) give at least $X^{0.178301915}$ disjoint runs of length $\lfloor X^\gamma\rfloor$ for some fixed $\gamma>0$ in this same interval, with the same first arrival time throughout. The interval is larger than $X^{1-\delta}$ for every fixed $\delta>0$ at sufficiently large $X$.

## How much can a short list save?

For $2^L$ anchors and $0<h<1$, [a paper argument](CollatzLogProbes.md) shows that $\Theta(\log L)$ deterministic indices among $0\le j\le L^{.52}$ are necessary and sufficient for a power saving in $L$. At $r=\lfloor c\log L\rfloor$ indices, for sufficiently small fixed $c>0$, the optimum miss rate is $(1+o(1))(1-h)^r$. On the shorter span $0\le j\le A\sqrt L$ with $A$ tending to infinity up to $b_h\log L$, even a net with mesh $o(\sqrt L)$ has negative log miss rate asymptotic to $\rho_h A$ for the prescribed probes.

[Lean](CollatzPowerCost.md) gives the least common arithmetic excess for all indices through $J$ under a uniform inverse numerator condition. It is asymptotic to $(\kappa-\log_2 3)J$. For $L=m^3$, the fixed multiplier $2^m$ now works with any cutoff $o(m^2)$, or with $\lfloor m^2/D\rfloor$ for all sufficiently large fixed $D$. The full $m^2$ cutoff has a Lean test with unbounded coefficients and a [paper test](CollatzCoverageRate.md) with fixed coefficient. The [finite search](../checks/results/power_cubic.txt) covers all anchors for each $m\le3$. The estimate at arbitrarily large ranks remains open.

## A growing power saving on the logarithmic scale

For every fixed $\lambda>0$ and $A>0$, the [angular exception estimate](CollatzAngularOutliers.md) gives $M_X(\lfloor X^\lambda\rfloor)\ll_{\lambda,A}(\ln X)^{-A}$. The [quantitative version](CollatzOutlierRate.md) has
$$
              M_X(\lfloor X^\lambda\rfloor)\ll_\lambda
              x^{-\exp(.154\sqrt{\log\log x})},\qquad x=\log_2 X .
$$
These are paper proofs. Compare the [earlier estimate](CollatzReplicas.md) with a single fixed exponent. An exponent of order $x/\log x$ here would give a power of $X$ and suffice for the [coverage criterion](CollatzCoverageRate.md) at small enough fixed $\lambda$.

The new argument considers two points chosen independently from an exceptional set. A rotation estimate for their difference survives arbitrary intercepts after taking second moments. On a suitable subinterval this lets us smooth the exceptional set before applying the [one-step estimate](CollatzHighpass.md). The proof uses [concentration at greater heights](CollatzAngularConcentration.md) and [uniform sampling at the last height](CollatzTandem.md).

## Densities in every interval

For fixed targets the visiting density and all three first-visit clocks have the [same limits on every sufficiently long interval](CollatzLogIntervals.md) of length $N$ beginning at $M$, for $1\le M/N\le(\log N)^B$. The theorem includes the fraction of starts of blocks of length $\exp(o(\sqrt{\log N}))$ with equal finite first visits. The first proof allows every fixed $B$. The [growing range](CollatzGrowing.md) and [its extension](CollatzGrowingPowers.md) use grouped replacements and [a complex parameter in the sparse approximation](CollatzSparseDeformation.md). A [second moment estimate on consecutive groups](CollatzTandem.md) permits $B=\exp(.155\sqrt{\log\log\log N})$. The latter exponent, using $X$ instead of $N$, also works for the fast visits and runs above.

## Rare errors across shorter lists

The [angular estimate](CollatzPolyheight.md) works for lists of $J\ge a\sqrt y(\log y)^{20}$ consecutive rotations at height $y$ for each fixed $a>0$. It bounds the accumulated products of parity signs between separated paths, controls the number of unsuccessful mergers and compares two translates from the same proposed exceptional set. This avoids assuming lower labels are independent of the leading digits.

As a result the [growing exponent](CollatzOutlierRate.md) applies already as soon as $\log_2 D\ge a\sqrt x(\log x)^{20}$, where $x=\log_2 X$. The [paper proof](CollatzShorter.md) also gives a missed fraction below $m^{-A}$ for every fixed $A$ and all large $m$ in the cubic list test with $2^{m^3}$ anchors. It uses only $O(m^{3/2}(\log m)^{20})$ initial indices and permits a common finite deadline. The missing estimate is below $2^{-m}$ for arbitrarily large $m$.

[Lean](CollatzModeProof.md) now covers the finite identities (2)–(5) in [Count spectra](CollatzCountSpectra.md), including arbitrary restrictions on the prefix count, total mass one and the explicit difference bound for high frequencies. The angular transfer and the coverage rate remain paper arguments.

## Ternary precision and descent

[Lean](CollatzSixClocks.md) now proves exponents $0.05297$, $0.05304$, $0.053306$ and $0.05331$ for the fraction missing $[1,B]$ by 56, 60, 112 and 119 shortcut steps per input bit. At the same 56 and 112 steps, the preceding values were $0.05201$ and $0.05228$. The [six-digit certificate](CollatzFiniteTrit.md) uses 826,686 integer checks. The [same argument](../formal/Collatz/SixMass.lean) accounts for all but $O_r(r^R)$ of the terminal mass with $O(1.9274438^R)$ tags for every $r>0.9637219$.

On paper the [excursion estimate](CollatzAdaptiveExcursions.md) raises the exponent from $0.08103$ to $0.08171$. It prices the positive variation of a limiting path and uses [two new moment checks](../checks/results/clock_excursions.txt). One verifies 774,840,978 integer inequalities. The bound retains an ineffective constant through the Subspace Theorem. Both the formal and paper estimates concern a growing target and do not control convergence to one at every start.
