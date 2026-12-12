# Collatz blocks and the coverage problem

*Research update, 12 December 2026*

**Lean verifies criteria for Collatz through window coverage, terminal branches and finite inverse tests.** A separate paper argument proves coverage for almost every anchor at slightly larger widths. Whether every positive integer reaches 1 remains open.

## How wide must a window be?

Let $M_X(D)$ be the fraction of integer anchors $1\le n\le X$ for which none of $n,\ldots,n+D-1$ reaches 1. The right end may exceed $X$. Unless a base is shown, logarithms are natural. The [rotation proof](CollatzRotation.md) gives
$$
        \frac{\log D}{\sqrt{\log X}}\longrightarrow\infty
                  \quad\Longrightarrow\quad M_X(D)\to0.
$$
This covers every fixed power width $\lfloor X^\lambda\rfloor$, $\lambda>0$. It also covers $\lfloor\exp(A_X\sqrt{\log X})\rfloor$ with $A_X\to\infty$ arbitrarily slowly. The witnesses may take a long time to reach 1. The result concerns almost every anchor. It allows individual gaps to remain large.

The open step is to replace $A_X$ by **one fixed positive constant** along any unbounded sequence of sample sizes. The proof gives
$$
       \limsup_{X\to\infty}M_X(\lfloor e^{A\sqrt{\log X}}\rfloor)
                     \le C/A\qquad(A\ge1).
$$
Taking $A$ large makes the upper bound small. It still allows a positive missed fraction for every fixed $A$. A separate sufficient estimate is $M_X(\lfloor X^\lambda\rfloor)=O(X^{-\lambda/100})$ for any one fixed $0<\lambda\le0.0000157$. The [progression proof](CollatzProgressions.md) supplies this explicit range. Showing only that the fraction tends to zero at a polynomial width leaves the rate unresolved.

## How the proof finds a witness

Start from the positive lower density of integers that reach 1. Sample a smaller octave $[Y,2Y)$ at angles separated by $\log_2 3$ modulo one. If the number of samples grows faster than $\sqrt{\log Y}$, their average convergence indicator approaches its angular mean in mean square. Almost every initial angle then gives many usable seeds. Applying inverse odd steps and doublings to a seed places a convergent integer inside the original window.

The main difficulty is that the sampled paths share binary digits. A [count of possible affine intercepts](CollatzRotationOverlap.md) controls this dependence. A [four-path normal approximation](CollatzFourPaths.md) then bounds the error from smoothing in the angular variable. The [progression estimate](CollatzProgressions.md) transfers the smoothed average to smaller octaves. Iteration reduces the last comparison to an irrational rotation over a bounded range of scales.

## Why a fixed constant would settle the conjecture

A shortcut step halves an even input and sends an odd $n$ to $(3n+1)/2$. The odd branch takes two ordinary steps. A **balanced merger** occurs when paths reach the same integer after the same number of shortcut steps with the same count of odd inputs. From then on they have a common fate.

[Lean proves](CollatzNaturalDensity.md) that the convergence density $h$ exists and $M_X(D)\to 1-h$ whenever $\log D=o(\sqrt{\log X})$. A [single counterexample](../formal/Collatz/Density.lean) would force $h<1$. The [formal proof](CollatzFormalReduction.md) transfers a positive proportion to every short binary prefix. For a fixed $A$, a positive fraction of those prefixes produce a balanced merger over the entire window. If the anchor fails, the whole merged window fails. This would force a positive missed fraction for every sufficiently large $X$, contradicting the desired fixed-$A$ estimate.

## Arrival times and merger bounds

For a width $W$ with $w=\log_2 W$, put $L=\log_2 X$, $m=L-w$ and $\mu=3/(2-\log_2 3)$. If $m\to\infty$ and $w/\sqrt m\to\infty$, the [arrival-time argument](CollatzRotationClock.md) bounds the earliest ordinary first visit to 1 in almost every window starting in $[X,2X)$. Measured from $w+\mu m$, the lower error is $O(\sqrt{m\log m})$. The upper error is $O(J)$ for any prescribed integer $J$ with $\sqrt m=o(J)$ and $20J\le w$. Additional modular routing gives many disjoint runs with common first visits near prescribed times.

For sufficiently large $D$ the minimum shortcut time for a balanced merger of $D$ consecutive starts satisfies
$$
       8.63768\log_2 D\le t_{\min}(D)\le\lceil62\log D\rceil .
$$
See the [stride bound](CollatzStrideBound.md) and [directed construction](CollatzDirectedMerger.md). Separately, [polynomial-length runs](CollatzPolynomialRuns.md) reach 1 by $1.1\log_2 X$ in every sufficiently large interval of length $CX/(\log X)^{0.296}$ at location $X$. That much earlier deadline is too restrictive for the new short-window result.

## Testing the density and possible maxima

For $j\ge2$ let $h_j$ be the density of visits to $(4^j-1)/3$. The [terminal branch theorem](CollatzTerminalBranches.md) gives $h=\sum_{j\ge2}h_j$. Showing that finite partial sums approach one would settle Collatz. The proof controls how much of $h$ is captured by branches accessible from a low starting value.

A [finite recurrence](CollatzFiniteTraces.md) assigns a ratio to each possible odd maximum $M$. Lean proves that two upper bounds on these ratios, with a verified finite base, are equivalent to Collatz. At most $12(1.932)^k$ targets in $[2^k,2^{k+1})$ need testing. The upper bounds are open. A [convergent excursion](../formal/Collatz/TraceCounterexample.lean) rules out a stronger square-root test for bases as large as $2^{68}$.

## What has been verified

[Lean proves](CollatzUniformPassage.md) that at most $KXB^{-0.045}$ starts through $X$ miss $[1,B]$ by $256(\lfloor\log_2 X\rfloor+1)$ ordinary steps. The same $K$ works for all $B,X\ge1$. The [audit](../formal/Audit.lean) restates both equivalences and checks their axioms. The rotation, arrival-time and minimum-time estimates are paper arguments. [Pair checks](../checks/results/fair.txt) · [Gap checks](../checks/results/coverage.txt) · [Literature comparison](CollatzWindowLiterature.md) · [Sources](../SOURCES.md)

## Formal milestones

The [Lean project](../formal/README.md) now checks both the positive predecessor-density input and its consequence for a counterexample. We built the pinned AxiomMath implementation from source using the Mathlib cache. The first full audit checked 13,855 declarations across 1,055 project and implementation modules and found only the three allowed foundations. The next audit checked 14,436 declarations in 1,087 modules, including the [full reduction](CollatzFormalReduction.md). It also verified the equivalence against an independently written formula for ordinary iterations and positive anchors. Both prefix transfer and critical merger abundance have proofs. The fixed-coefficient estimate remains open.

The exact gap identity, odd-budget recurrences, parity lifting, prefix-class counting and conditional moment inequality have Lean proofs. The [finite checker](../checks/verify_coverage.py) independently checks arbitrary hit sets and dyadic budget rows. Its [recorded output](../checks/results/coverage.txt) reports 395 budgeted misses for 262,144 anchors, width 16 and budget 54. These counts refer only to the specified budgets.

The [upper tail](../formal/Collatz/BlockTail.lean) and [matching lower bound](../formal/Collatz/BlockTailLower.lean) give order $\min(1,(\log D)/\sqrt N)$ for the chance of failing to merge at time $N$ when $D\ge2$. A separate exponential upper bound on merger holds above the critical scale. These results formalize arguments about the fair binary model. See [the probability bounds and credits](../formal/README.md).

The [finite inverse test](CollatzFiniteTraces.md) gives an independent equivalence through an optimal recurrence. A [second version](../formal/Collatz/TraceCycles.lean) removes the finite base by detecting cycles with a depth comparison. The audit checked 14,935 declarations in 1,104 modules. The [finite checks](../checks/results/trace.txt) compare inverse sums and forward paths. At the peak 3,077 on the orbit of 31, the minimum ratio is $4445566500712539/108262312917336064$, larger than $1/\sqrt{3077}$ but less than $3/64$. An [excursion above $2^{68}$](../formal/Collatz/TraceCounterexample.lean) proves the square-root obstruction also occurs far above that cutoff. The constant comparison and the small-ratio intervals remain open.

The [finite descent proof](CollatzFiniteDescent.md) controls both the first crossing and any prescribed set of landings. Its decay factor is $0.969^R$ for the threshold $2^R$, with an explicit loss linear in the bit length of the sample. [Plan 006](../plans/006-binary-blocks-and-uniform-descent.md) addresses that loss. The audit reached 15,054 declarations in 1,113 modules. See [the independent enumeration](../checks/results/descent.txt).

The [uniform estimate](CollatzUniformPassage.md) removes the bit-length loss. In Lean, $K X B^{-\eta}$ bounds the number still above $B$ after checking all ordinary iterates through $256(\lfloor\log_2 X\rfloor+1)$ for every $\eta>0$ with $2^\eta(969/1000)<1$. The [first-landing estimate](../formal/Collatz/PassageUniform.lean) holds uniformly for all sets of exceptional landing sites. It uses a [finite ternary digit estimate](../formal/Collatz/DigitIteration.lean). The [independent checks](../checks/results/digits.txt) include 194,400 exact progression rows. The audit checked 15,422 declarations in 1,144 modules.

The [natural mean theorem](CollatzNaturalDensity.md) holds uniformly for bounded labels unchanged above a common threshold. For any fully invariant set its density is approximated by the density of first landings in its part below $2^R$, inclusive, within $K_r r^R$ for any $r>0.969$. The limiting miss fraction at subcritical widths is the natural density of failures. The [finite comparisons](../checks/results/means.txt) cover 150 distributions. The audit checked 15,600 declarations in 1,158 modules.

The [terminal branches](CollatzTerminalBranches.md) account for the entire density $h$. At most $2^R$ branches account for all but $K_r r^R$ of $h$ when $r>0.969$. The proof selects those seen by low orbits and gives no bound on their largest index. The component densities sum to one, with every nonempty positive component having positive density. Changing one odd transition above any fixed sample can preserve every orbit in the sample and create a cycle with arbitrarily small positive basin density. The audit checked 15,745 declarations across 1,165 modules. [Independent checks](../checks/results/branches.txt) compare ordinary and shortcut paths through 65,536.

## Guide to the files

The [collected proofs](../reports/CollatzCollectedProofs.pdf) open with the summary and a two-page guide. The coverage chapters present the [Lean proof guide](CollatzFormalReduction.md), the [rotation argument](CollatzRotation.md), [progression bounds](CollatzProgressions.md), [overlap estimate](CollatzRotationOverlap.md), [four-path calculation](CollatzFourPaths.md), [arrival times](CollatzRotationClock.md) and [literature review](CollatzWindowLiterature.md). The merger chapters begin with the faster construction, the four-level calculation and the stride bound. The next two chapters give the general probability argument and its elementary appendix. Later chapters on record depths and capacity document earlier, weaker estimates. The [earlier statements](CollatzCriticalCoverage.md) explain the transition to critical widths. The seed and phase arguments progress through [an initial power bound](CollatzPowerWindows.md), [an explicit gain](CollatzExplicitPowerWindows.md), [the mean-square refinement](CollatzPowerWindowRefinement.md) and [the two-denominator argument](CollatzAdjacentDenominator.md). Their strongest application is in [Polynomial-length runs](CollatzPolynomialRuns.md).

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
