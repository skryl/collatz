# Lean development

The project uses Lean 4.35.0-rc2. The ordinary map comes from the pinned [AxiomMath implementation](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42). The [manifest](../lake-manifest.json) pins Mathlib at `065356127b1dc0016f66b7283ce0ce2c4055aa55` and fixes all transitive package revisions.

The [checked theorem](Collatz/Coverage.lean) `critical_coverage_iff` proves that **Collatz is equivalent to the fixed-coefficient coverage condition**. For any fixed $A>0$ and any natural numbers $d,N$, one must find $X\ge N$ with
$$
  d\,\#\{1\le n\le X : n,\ldots,n+D_A(X)-1\text{ all fail}\}<X ,
  \qquad D_A(X)=\lfloor e^{A\sqrt{\log X}}\rfloor .
$$
This condition is open. The proof covers both directions, including all the dependencies of the reduction. The [proof guide](../notes/CollatzFormalReduction.md) explains the argument. The [paper result at growing coefficients](../notes/CollatzRotation.md) is a separate assertion.

## What has been proved

* [Orbit](Collatz/Orbit.lean) proves that ordinary and shortcut convergence agree, including the time-zero visit. A failing positive orbit has a failing target coprime to three. Descent below every start above 1 would suffice by strong induction.
* [Density](Collatz/Density.lean) and [Predecessors](Collatz/Predecessors.lean) derive `failure_positive_density`. If one positive integer fails, there are positive integers $d$ and a cutoff $N$ such that $X\le d\,\#\{1\le n\le X:n\text{ fails}\}$ for every $X\ge N$. The proof uses [the actual endpoint theorem](https://github.com/AxiomMath/CollatzPositiveDensity/blob/c2e1f71e5ac8f54292d633cda70d23853c4e2c42/CollatzPosDens/Main/EndpointNotThreeDvd.lean), its positive real density constant, and a floor inequality. It also proves positive lower density of convergence.
* [Counts](Collatz/Counts.lean) and [Gaps](Collatz/Gaps.lean) count anchors from 1 through $X$. A width-$D$ window includes offsets $0$ through $D-1$. For $D\ge1$ the relevant hits run through $X+D-1$. The sum of the excesses of successive gaps over $D$, using sentinels 0 and $X+D$, equals the number of misses.
* [Budget](Collatz/Budget.lean) and [DecideBudget](Collatz/DecideBudget.lean) handle the number of odd inputs before first arrival. The Boolean checker is proved equivalent to the existential visit predicate. For a positive start $n$ and budget $k$ it needs at most $\lfloor\log_2 n\rfloor+2k$ shortcut steps. Kernel examples include 12 missed anchors at $(X,D,k)=(64,4,3)$ and none at $(100,5,7)$.
* [Gains](Collatz/Gains.lean) proves the exact change when both sample and width double, the product of conditional survival fractions, and a second-moment lower bound for each gain. It derives a vanishing subsequence **if** cumulative gains are unbounded. Each row keeps its budget fixed. A zero denominator contributes gain zero.
* [Parity](Collatz/Parity.lean) proves the parity-word bijection, affine lifting, and periodicity of balanced mergers. [PrefixTransfer](Collatz/PrefixTransfer.lean) gives the finite lower bound for missed windows by counting failures on merged residue classes, including incomplete final periods.

## Proof of the critical-window reduction

| Step | Lean results |
| --- | --- |
| Fair binary averages | [Fair](Collatz/Fair.lean) and [PairLifting](Collatz/PairLifting.lean) identify a two-path calculation with a full binary period of integer starts. |
| Survival of a pair | [Valuation](Collatz/Valuation.lean), [holding times](Collatz/PairHolding.lean), [moments](Collatz/PairMoments.lean) and [visits](Collatz/PairVisits.lean) yield the [uniform tail](Collatz/PairTail.lean). [PairSmall](Collatz/PairSmall.lean) gives logarithmic dependence on the offset at equal initial counts. |
| Prefix transfer | [UniformTransfer](Collatz/UniformTransfer.lean) compares each progression to nearby translates. The [application](Collatz/Coverage.lean) proves `uniformPrefixTransfer` without assumptions. |
| Pair merger at critical scale | [Exit estimates](Collatz/PairExit.lean), [descent](Collatz/PairDescent.lean) and a [finite schedule](Collatz/PairSchedule.lean) give [positive probability](Collatz/PairPositive.lean) for each fixed multiple of the square root of the time. |
| Whole block | [Initial compression](Collatz/BlockCompression.lean), [cardinality](Collatz/BlockPairs.lean), [count range](Collatz/BlockSpread.lean), [moments](Collatz/BlockWeight.lean) and [successive stages](Collatz/BlockStages.lean) bound the surviving family. The [upper](Collatz/BlockTail.lean) and [lower](Collatz/BlockTailLower.lean) bounds give the order of the probability that the block has yet to merge. |
| Critical merger abundance | [Size reduction](Collatz/BlockDrop.lean) and [positive probability for a family](Collatz/BlockPositive.lean) combine with the [prefix schedule](Collatz/CriticalSchedule.lean) and [positive-anchor identity](Collatz/BlockLifting.lean) in [CriticalMerger](Collatz/CriticalMerger.lean). |
| Final implication | [Coverage](Collatz/Coverage.lean) proves `counterexample_forces_critical_misses`, `conjecture_of_critical_windows` and the equivalence. A version using certified finite gap sums is `conjecture_of_critical_gaps`. |

[Reduction](Collatz/Reduction.lean) defines all three estimates used in the general argument. The critical-width application discharges `UniformPrefixTransfer` and `MergerAbundance` and leaves only `SparseWindows (criticalWidth A)`. Varying the width outside this application requires checking the corresponding merger hypothesis again.

## Probability bounds in Lean

Write $P_{N,D}$ for the proportion of positive binary representatives $1,\ldots,2^N$ whose $D$ paths have merged by shortcut time $N$ with equal odd counts. For all $N,D\ge1$, put $k=\lfloor\log_2 D\rfloor$. Lean proves, with one absolute constant $C$,

$$
 \tfrac14\min(1,k/\sqrt N)\ \le\ 1-P_{N,D}\ \le\ C(1+k)/\sqrt N .
$$

It also proves $P_{N,D}=0$ for $k\ge N$, and otherwise

$$
 P_{N,D}\le \exp\!\left(-\frac{k^2}{2(N-k)}\right).
$$

See [BlockTailLower](Collatz/BlockTailLower.lean) for the comparison with a pair whose initial counts differ by $k$, following Weaver. Each estimate concerns synchronized paths. The event does not specify which integer they reach.

## Polynomial windows and finite gaps

[QuadraticCoverage](Collatz/QuadraticCoverage.lean) proves `quadratic_coverage`, `polynomial_criterion` and `polynomial_coverage_iff`. If there is a counterexample, the missed fraction for $D\le X^c$ is at least $\rho\exp(-C(\log D)^2/\log X)$ eventually. The constants $c,C>0$ are absolute. A saving of $X^{-p/100}$ at any sufficiently small fixed width exponent $p>0$ would settle the conjecture.

* [Local exits](Collatz/LocalExit.lean), [extremes](Collatz/Frontier.lean), [pauses](Collatz/Pause.lean) and the [stopping argument](Collatz/Trial.lean) price the loss of a path or a reduction in the charge span. [Repeated trials](Collatz/RepeatedTrials.lean) and [preparation](Collatz/QuadraticMerger.lean) give the lower bound on the merger probability.
* [Absolute prefix transfer](Collatz/AbsolutePrefix.lean) permits the same prefix fraction regardless of the density witness. [QuadraticGaps](Collatz/QuadraticGaps.lean) gives equivalent tests with a finite odd budget. See the [proof and statement](../notes/CollatzQuadratic.md), [trial checks](../checks/results/quadratic.txt) and [gap counts](../checks/results/cubic.txt).

## Finite inverse tests

[TraceApplication](Collatz/TraceApplication.lean) proves a second equivalence, `optimal_candidate_criterion_iff`. The [proof and statement](../notes/CollatzFiniteTraces.md) give the recurrence in §9 and both comparisons in §11. Those comparisons remain unproved. The [audit](Audit.lean) restates the ordinary and shortcut maps, the base, the candidate filter and the quantifiers explicitly.

* [Trace](Collatz/Trace.lean) defines the local inequalities. [Paths](Collatz/TracePath.lean), [propagation](Collatz/TraceFlow.lean) and [the criterion](Collatz/TraceCriterion.lean) turn the two comparisons into universal convergence. A [checked excursion](Collatz/TraceCounterexample.lean) shows why the single stronger square test can fail.
* [Capped sums](Collatz/TraceCapped.lean) and [periodic grouping](Collatz/TracePeriodic.lean) supply examples satisfying the local inequalities. Their upper comparisons would suffice.
* [Chains](Collatz/TraceChain.lean), [dyadic packing](Collatz/TracePacking.lean) and [reciprocal sums](Collatz/TraceSum.lean) bound the [maximum chain sum](Collatz/TraceEnvelope.lean). This proves [necessity for general tests](Collatz/TraceEquivalence.lean).
* [Candidates](Collatz/TraceCandidates.lean) limits both tests to a sparse set of possible peaks. [Optimality](Collatz/TraceOptimal.lean) eliminates the choice of functions. The recurrence uses real-valued finite maxima in Lean. The [numerical cross-check](../checks/verify_trace.py) implements the same operations with rational numbers.

The [compressed criterion](Collatz/TraceCompressed.lean) gives `compressed_criterion_iff` for any schedule of shortcut lengths. It bounds both the recurrence depth and the number of target values by finite image counts. [Details in §13](../notes/CollatzFiniteTraces.md) · [Arithmetic checks](../checks/results/compressed.txt)

[TraceImage](Collatz/TraceImage.lean) bounds the number of distinct endpoints at linear times. [TraceEntropy](Collatz/TraceEntropy.lean) attains the upper exponent $H_2(\log_3 2)$ at time $k(1+\lfloor\log_2 k\rfloor)$ for $2^k$ starting values. [TraceTranslated](Collatz/TraceTranslated.lean) proves `jointImage_entropy` for arbitrary translates, including the odd count as a second output. These bounds control the compressed test and simple trajectories. [Proof](../notes/CollatzImages.md) · [Checks](../checks/results/images.txt)

The [cycle test](Collatz/TraceCycles.lean) gives a quantitative gap when the recurrence depth doubles. The theorem `optimal_stability_iff` combines stability with small ratios on sparse intervals and removes the need for a verified base. Both conditions remain open.

## The exact uniform inverse cost

[CarryUniform](Collatz/CarryUniform.lean) proves `uniform_threshold` for the least budget that works for every eligible root at a given depth. It states the limit, a strict inequality at every positive finite depth and the recurrence in terms of integer arrays. The [audit](Audit.lean) unfolds all path conditions and checks the threshold equation and rational certificate. See [the proof, §8](../notes/CollatzFiniteSlope.md).

* [Finite affine experiments](Collatz/CarryModel.lean), the [digit gain](Collatz/CarryDigit.lean), [prediction bound](Collatz/CarryPredict.lean) and [scale selection](Collatz/CarryScale.lean) lead to [first-digit averaging](Collatz/CarryMain.lean).
* The [adaptive experiment](Collatz/CarryExperiment.lean) gives [cheap words on average](Collatz/CarryCheap.lean). A second use of digit averaging with [return words](Collatz/CarryReturn.lean) gives [uniform transfer](Collatz/CarryTransfer.lean) to a supplied integer.
* The [counting lower bound](Collatz/CarryRoots.lean), [integer tests](Collatz/CarryCut.lean) and [real limit](Collatz/CarryLimit.lean) yield the [exact endpoint](Collatz/CarryEndpoint.lean). [Numerical checks](../checks/results/carry_return.txt) independently verify small instances and the two power comparisons.

## Lower bounds in every window

[Padding](Collatz/ForcedBlocks.lean) gives exact inverse lengths at every target coprime to three. The [scale argument](Collatz/ForcedScale.lean) keeps the lengths independent of the position of the window. [Two inputs](Collatz/ForcedTimes.lean) in every sufficiently long window stay apart through $41.677647\ln D$ shortcut steps and $67.063075\ln D$ ordinary steps. A balanced merger requires more than $25.385428\ln D$ odd inputs. [The deletion lemma](Collatz/ForcedDelete.lean) allows an arbitrary discarded set with a corresponding change in the constants. [Proof guide](../notes/CollatzForcedPaths.md)

## Finite tests of inverse error

[Cutting an orbit](Collatz/ForcedCut.lean) shows that $2^t y-3^j x<2^m$ precludes odd inputs at all positions $i\ge m$. The [upper bound](Collatz/ForcedApprox.lean) works at every sufficiently large odd count $j$ with $m=\lfloor cj\rfloor$ for $c>\kappa$ and all $t\ge m$. The [finite test](Collatz/ForcedTable.lean) checks only $t=m$ and a complete set of unit targets modulo $3^{j+1}$. It is equivalent to existence at some common time on all sufficiently large targets coprime to three. The [remainder calculation](Collatz/ForcedRemainder.lean) and [two successive depths](Collatz/ForcedSix.lean) prove the six-bit bound. [Failure propagates](Collatz/ForcedInterior.lean) onto every unit in an explicit interval for each pair of costs. See the [mathematical statements](../notes/CollatzInverseError.md).

[ForcedSaved](Collatz/ForcedSaved.lean) reduces the maximal rise in worst cost from four to three at every depth after the first. [ForcedFour](Collatz/ForcedFour.lean) combines [the numerator bound](Collatz/ForcedEnvelope.lean) and [a 55-step dyadic calculation](Collatz/ForcedDyadic.lean) to prove $r_j\le w_j+4$ on more than $N/59$ depths through $N$. Using [adjacent gaps](Collatz/ForcedCompatible.lean) and [131 steps](Collatz/ForcedThreeTable.lean), [ForcedThree](Collatz/ForcedThree.lean) gives $r_j\le w_j+3$ on more than $N/2373$ depths. Both statements hold for every positive $N$.

## Testing normalized powers of three

[PowerUnit](Collatz/PowerUnit.lean) puts unit preimages for a whole list of prescribed odd counts inside one aligned block. [PowerTransfer](Collatz/PowerTransfer.lean) counts such blocks inside failed windows. [PowerFinite](Collatz/PowerFinite.lean) proves the [integer criterion](../notes/CollatzPowerTest.md) with ordinary deadline $\lfloor7.23(L+5)\rfloor$ for $2^L$ anchors. The audit instantiates the equivalence with the ordinary map written out. The proof leaves a limiting estimate open. It does not rely on the marked limit law.

[PowerCost](Collatz/PowerCost.lean) proves the exact uniform numerator cost for longer lists, with limiting excess $0.05683162\ldots$ per index. [PowerBand](Collatz/PowerBand.lean) enumerates nearby allowable units, [PowerPenalty](Collatz/PowerPenalty.lean) transfers the quadratic lower bound and [PowerScale](Collatz/PowerScale.lean) passes to scaled exponents. For $2^{m^3}$ anchors [PowerCubic](Collatz/PowerCubic.lean) proves the [integer criterion](../notes/CollatzPowerCost.md) for $1+m^2$ probes and multiplier $2^{am}$ at arbitrarily large integer coefficients $a$. [PowerCutoff](Collatz/PowerCutoff.lean) proves the fixed multiplier $2^m$ when the last index is $\lfloor m^2/D\rfloor$ for sufficiently large fixed $D$, or any $o(m^2)$ cutoff. These tests allow a freely chosen common finite deadline.

## Prescribed inverse paths and long stopping times

[CarryTypical](Collatz/CarryTypical.lean) bounds the lower tail of the optimum by counting. [CarryAlmost](Collatz/CarryAlmost.lean) gives almost sure convergence for random starting units with marginals dominated by a constant times uniform. No sampling assumption enters the remaining construction.

[CarryExact](Collatz/CarryExact.lean) uses the powers of two modulo a power of three to adjust the total and endpoint with two labels. [CarryExactLimit](Collatz/CarryExactLimit.lean) proves the sharp rational cut for exact costs. [CarryPrescribed](Collatz/CarryPrescribed.lean) gives a path with any requested mean at least the root. The [first-visit identities](Collatz/CarryVisits.lean) from 5, the [height limit](Collatz/CarryHeight.lean) and [selection below every large ceiling](Collatz/CarryCeiling.lean) give simultaneous lower bounds.

[CarryTreeLimit](Collatz/CarryTreeLimit.lean) produces many odd starts with common exact clocks in each unit class. [CarryClocks](Collatz/CarryClocks.lean) states both first-visit conditions with all earlier times excluded, proves decimal enclosures and gives an unconditional theorem about starts in $(X/2,X]$. [Explanation](../notes/CollatzLongClocks.md) · [Examples](../checks/results/long_clocks.txt)

## First passages

The [descent proof](../notes/CollatzFiniteDescent.md) gives a finite upper bound for the number of starts up to $2^x$ missing $[1,2^R]$ by $128x$ shortcut steps. The [parity count](Collatz/DescentParity.lean), [transport](Collatz/DescentTransport.lean), [preimage bound](Collatz/DescentFiber.lean), [route](Collatz/DescentRoute.lean) and [sum](Collatz/DescentSum.lean) prove [the estimate](Collatz/DescentBound.lean). A [first-landing variant](Collatz/DescentLanding.lean) controls every forward invariant property from its count below the threshold. The [ordinary-clock consequence](Collatz/DescentDensity.lean) proves zero exceptional natural density for a polylogarithmic minimum.

The [adaptive descent argument](../notes/CollatzAdaptiveDescent.md) uses a [schedule relative to the target rank](Collatz/AdaptiveSchedule.lean), [parity weights](Collatz/AdaptiveParity.lean) and [summing the exceptions](Collatz/AdaptiveCover.lean). The schedules share the transport lemma and the first-landing proof. The [power comparisons](Collatz/AdaptivePower.lean) give the exponent $12511/250000$ in [Deadline.barrier_adaptive](Collatz/Deadline.lean).

The [elementary improvement](../notes/CollatzElementaryBarrier.md) increases the ordinary exponent to $0.0500699$ at the same deadline. The [Padé congruence](Collatz/BarrierPade.lean) and its [size bounds](Collatz/BarrierPadeBounds.lean) give [separation](Collatz/BarrierObstruction.lean). A [sliding choice of cut](Collatz/BarrierSlide.lean), [four-copy parity count](Collatz/BarrierFour.lean), [list bound](Collatz/BarrierCollision.lean) and [energy estimate](Collatz/BarrierTrip.lean) control the regular words. The [second tilt](Collatz/BarrierTiltRate.lean) handles the rest. The [stage](Collatz/BarrierStage.lean) feeds an [early stop](Collatz/BarrierPassFast.lean), a [uniform estimate](Collatz/BarrierTransferFast.lean) and bounds on [first landings](Collatz/BarrierTransferLanding.lean) and [component tails](Collatz/BarrierTransferMass.lean). [BarrierTheorem](Collatz/BarrierTheorem.lean) gives the final statements, including strict comparison with binary entropy.

The [translated proof](../notes/CollatzTranslatedBarrier.md) raises the ordinary exponent to $0.0503155$. The [joint tilt](Collatz/StrongTiltRate.lean), [asymmetric coefficient](Collatz/SharpPade.lean), [two lists of differences](Collatz/StrongCollision.lean) and [2048 transition inequalities](Collatz/BarrierFourSharpTable.lean) prove [the uniform slope bound](Collatz/StrongStage.lean). A [variable stopping rank](Collatz/StrongPassSharp.lean) preserves its base through the passage argument. [StrongTheorem](Collatz/StrongTheorem.lean) gives the descent, first landing, joint image, simple trajectory, periodic point, trace and mass estimates. [Empirical powers](Collatz/StrongEmpiricalPowers.lean) converge for every $0.9496845\le p<1$. [Terminal clocks](Collatz/StrongEmpiricalTerminal.lean) gives the Gaussian limit in summed $p$th powers of the errors uniformly over branch-dependent clocks and deadlines. [Interpolation](Collatz/StrongTransferMoment.lean) applies the moments to flight and paired-clock collision probabilities.

## Descent with six ternary digits

The [updated schedule](../notes/CollatzSixClocks.md) uses [SixRate](Collatz/SixRate.lean), [SixClock](Collatz/SixClock.lean) and [SixRows](Collatz/SixRows.lean). At 60 and 119 shortcut steps per bit the exponents for missing $[1,B]$ are $0.05304$ and $0.05331$. At the earlier deadlines of 56 and 112 they are $0.05297$ and $0.053306$. The long schedule gives [landing and power estimates](Collatz/SixLanding.lean) and [terminal and component tails](Collatz/SixMass.lean) at every base above $0.9637219$. These bounds on reaching a growing target do not resolve the case $B=1$.

## Faster descent from factorial divisors

The [arithmetic argument](../notes/CollatzFactorialSlide.md) obtains common factors from factorial ratios. The [Euclidean algorithm](../notes/CollatzEuclideanSlide.md) allows arbitrary grid indices, with [kernel comparisons](Collatz/EulerRows.lean) across $167{,}160$ positions. This gives the [shorter separation](Collatz/FactorSlide.lean) for $m\ge10^7$ at $k\ge5030m$. The project checks every grid and prime-power argument. The [Python verifier](../checks/euclidean_slide.py) provides an independent check.

* For $x=1+\lfloor\log_2 X\rfloor$ the [first schedule](Collatz/FactorTheorem.lean) gives saving $.05201$ by $56x$ shortcut steps, or $\lfloor7672x/84\rfloor$ ordinary steps, with [23 earlier choices](Collatz/PacedFactorTable.lean). The [second](Collatz/FactorTight.lean) gives $.05228$ by $112x$ shortcut steps, or $\lfloor15344x/84\rfloor$ ordinary steps.
* A [variable local descent](Collatz/PacedAdaptive.lean) controls first landings even with a small permitted drop. The [mass bounds](Collatz/FactorTightMass.lean) apply both to terminal tags and components. The [power theorem](Collatz/FactorTightOrders.lean) gives summable powers of every order strictly between $\log_2(1.928814)$ and one.
* [Two image bounds](../notes/CollatzFactorialClocks.md) retain the exact odd count. The [longer one](Collatz/FactorTightImage.lean) gives base $1.928814$ when $503t\ge6333k$. [Reduced inverse tests](Collatz/FactorTightTrace.lean) at this base still require both trace comparisons.

## Symmetric divisibility and the two stopped blocks

The [endpoints](Collatz/SymTheorem.lean) and [proof guide](../notes/CollatzSymmetricDescent.md) give the ordinary saving $0.05155$ by $7535/84$ steps per input bit. At $4521/84$ steps per bit the verified saving is $0.050531$. [Audit.lean](Audit.lean) checks the ordinary inequality with the map expanded and the joint endpoint count with its interval and odd count expanded.

* [Finite ternary differences](../notes/CollatzFiniteTrit.md) use [826,686 integer checks](Collatz/TritBlocks.lean), [table decoding](Collatz/TritChecks.lean) and [induction over all remaining digits](Collatz/TritTransfer.lean). Lean handles every shift. Run `python3 checks/verify_trit_table.py` for a second check with Python integers.
* The [split](Collatz/BarrierSplit.lean) pairs a binary prefix with a ternary suffix. The [fixed-length proof](Collatz/XStage.lean) uses two tilts. In the [variable-length proof](Collatz/YStage.lean), [stopping at a prescribed count](Collatz/YSlide.lean) controls both active blocks.
* The [symmetric factor](Collatz/SymPadeCarry.lean) uses carries in binomial coefficients. [Six ranges](Collatz/SymSlide.lean) for the primitive difference give separation with $6400m$ in place of $12100m$. The [translated estimate](Collatz/SymRate.lean) costs $G-\lfloor G/4\rfloor$ extra bits. The [independent asymmetric proof](Collatz/ZSlide.lean) uses a common factor from a prime power interval.
* The [schedule](Collatz/PacedSym.lean) spends 55 shortcut steps per bit. [Earlier schedules](Collatz/PacedSymTable.lean) exchange a small part of the power for time. The same input yields [first landings](Collatz/PacedSymLanding.lean), [mass estimates](Collatz/PacedSymMass.lean), [power sums](Collatz/PacedSymPowers.lean) and [collision bounds](Collatz/PacedSymMoment.lean).
* [Translated images](Collatz/SymImage.lean) have base $1.929796$ for $32t\ge239k$. The [inverse tests](Collatz/SymTrace.lean) use $\lceil239(k+2)/32\rceil$ steps at octave $k$. The two comparisons remain hypotheses.

## Uniform bounds in the sample size

For any $\eta>0$ satisfying $2^\eta(0.9659067)<1$, the number of starts through $X$ staying above $B$ through ordinary time $256(\lfloor\log_2 X\rfloor+1)$ is at most $K_\eta X B^{-\eta}$. The constant is independent of $B,X$. The [proof guide](../notes/CollatzUniformPassage.md) also covers arbitrary sets of first landings.

* [Digits](Collatz/Digit.lean), [count masses](Collatz/DigitMass.lean), [numerators](Collatz/DigitWord.lean) and a [square-root moment](Collatz/DigitReal.lean) describe reversed parity words.
* [Centered tests](Collatz/DigitBias.lean), [orthogonality](Collatz/DigitMoment.lean), [truncation](Collatz/DigitTruncate.lean), [tails](Collatz/DigitTail.lean) and [typical counts](Collatz/DigitTypical.lean) give a [sum over digits](Collatz/DigitAverage.lean). The [product inequality](Collatz/DigitProduct.lean) and [variable middle block](Collatz/DigitSpacer.lean) yield [arbitrary inverse powers](Collatz/DigitIteration.lean).
* [Digit averaging](Collatz/DigitMix.lean) and [projection](Collatz/DigitProjection.lean) combine with the [parity permutation](Collatz/DigitParity.lean), [least residues](Collatz/DigitRow.lean) and [exact sampling identity](Collatz/DigitSample.lean) to give [progression transfer](Collatz/DigitTransfer.lean).
* The [one-step inequality](Collatz/PassageStep.lean) combines [clock shifting](Collatz/PassageShift.lean), [sample rows](Collatz/PassageRows.lean) and the [slope estimate](Collatz/PassageSlope.lean). The [base case](Collatz/PassageBase.lean), [error estimate](Collatz/PassagePower.lean), [budget](Collatz/PassageBudget.lean) and [choice of rank](Collatz/PassageBalance.lean) complete the [uniform bound](Collatz/PassageUniform.lean). The [ordinary-clock application](Collatz/PassageApplication.lean) includes the explicit exponent $0.050044$.

## Uniform means and subcritical windows

The [proof guide](../notes/CollatzNaturalDensity.md) covers the following modules.

* For every [bounded label](Collatz/Mean.lean) unchanged above a fixed cutoff, a [full period](Collatz/MeanPeriod.lean) yields an average over two scales. [Endpoint errors](Collatz/MeanEndpoint.lean) and a [schedule](Collatz/MeanSchedule.lean) give an [approximate recurrence](Collatz/MeanHarmonic.lean) with fourth-power decay in the binary rank.
* [Pairs](Collatz/MeanPairs.lean), [close powers of 2 and 3](Collatz/MeanPowers.lean) and a [finite grid](Collatz/MeanFlat.lean) bound oscillation over one octave. The [maximum principle](Collatz/MeanMaximum.lean) extends this to a [uniform limit](Collatz/MeanLimit.lean) over all later sample sizes.
* [Miss counts](Collatz/MeanWindows.lean) and [indicator densities](Collatz/MeanApplication.lean) yield the [subcritical coverage theorem](Collatz/MeanCoverage.lean). The target density exists for any fixed ordinary target. The [first-landing distributions](Collatz/MeanLanding.lean) give a uniform approximation to each invariant density.

## Terminal branches and components

[Branch](Collatz/Branch.lean) numbers the roots $(4^{j+2}-1)/3$ from zero. Each convergent start that is not a power of two visits exactly one root. [Finite density sums](Collatz/BranchDensity.lean) and the [landing estimate](Collatz/BranchLanding.lean) prove that the sum over all these disjoint visiting sets equals the density of convergence. [Roots divisible by three](Collatz/BranchRays.lean) have visiting density zero. The [application](Collatz/BranchApplication.lean) characterizes the remaining lower bounds and [the audit](Audit.lean) checks the formula with the ordinary map.

[Components](Collatz/BranchComponents.lean) proves countable additivity for disjoint sets with a common invariance threshold and the distribution over components. [A single altered input](Collatz/BranchDefect.lean) preserves all iterates from a chosen finite sample and creates a second cycle with positive visiting density. See the [proof guide](../notes/CollatzTerminalBranches.md).

## Patterns of invariant labels

[Pattern](Collatz/Pattern.lean) proves the alternating equalities along columns of the form $3^j m-1$, a general necessary condition on finite patterns and the exclusion of $a,b,a,a,b,a$ whenever $a$ and $b$ differ. The [table through width sixteen](../notes/CollatzPatterns.md) is checked separately with integer arithmetic. The asymptotic claims in the [split measure proof](../notes/CollatzThreeSurvivors.md) are on paper.

## Finite-time coverage

The [deadline proof](Collatz/Deadline.lean) converts 128 shortcut steps per sample bit into at most $3968/19$ ordinary steps per bit for descent. The reserve up to 209 steps per bit covers eventual visits to every fixed finite target set outside a set of density zero. The [window transfer](Collatz/DeadlineWindows.lean) works for any deadline with this property at target 1. The [integer test](Collatz/DeadlineCheck.lean) includes a verified Boolean evaluator, finite examples and the equivalence with Collatz. See the [proof guide](../notes/CollatzFiniteCoverage.md).

## Fourier estimates and sums of two or three starts

[The proof guide](../notes/CollatzAdditive.md) explains the [dilation hypothesis](Collatz/AdditiveRegular.lean), [uniform cancellation](Collatz/AdditiveFourier.lean), [progression bounds](Collatz/AdditiveProgression.lean) and [pointwise estimates for sums and equations](Collatz/AdditiveCenters.lean). [Three fixed types](Collatz/AdditiveWays.lean) give the product of their densities. [Moving deadlines](Collatz/AdditiveDeadline.lean) give the product of the corresponding Gaussian limits. In particular every sufficiently large integer is a sum of three positive starts reaching 1 by the ordinary center minus any fixed multiple of the square root of the bit length.

[The mixed limit](Collatz/AdditiveMixed.lean) is $(h/2)^2(1-h)$ for two central hits and a miss by $7.23$ ordinary steps per bit. [The exact integer test](Collatz/AdditiveCompare.lean) uses the bit length of $N+1$ for a prescribed sum $N$. It includes a kernel example where the center and the later deadline differ. Proving that the proportion has lower limit zero remains open.

For two summands the [proof guide](../notes/CollatzTwoTerms.md) covers the [weighted equation](Collatz/AdditivePairForm.lean), [finite cover](Collatz/AdditivePacking.lean), [moving parameters](Collatz/AdditivePairDiagonal.lean) and [mean error estimate](Collatz/AdditivePairMean.lean). [Almost every sum](Collatz/AdditivePairBasis.lean) is a sum of two early starts. The [mixed count](Collatz/AdditivePairDeadline.lean) gives a [finite test](Collatz/AdditivePairCompare.lean) for which positive upper density at every tolerance suffices. The [pointwise two-term result](../notes/CollatzClockPairs.md) remains a paper proof.

## Parity count spectra

The [guide to the formal statements](../notes/CollatzModeProof.md) matches the complex unit convention in Lean to [Count spectra](../notes/CollatzCountSpectra.md) equations (2)–(5). [ModeLift](Collatz/ModeLift.lean) and [ModeSplit](Collatz/ModeSplit.lean) supply a unique intermediate frequency and the exact decomposition across any cut. [ModeMass](Collatz/ModeMass.lean) and [ModeGrid](Collatz/ModeGrid.lean) prove Parseval on the twisted grid, total mass one and the restricted identity on arbitrary sets of prefix counts. [ModeDiff](Collatz/ModeDiff.lean) bounds the squared mass with $|1-x|\ge1/2$ using eight times the loss at neighboring inputs. The loss weights sum to twice the fair pair survival probability. The exponential tail still requires further estimates.

## Gaussian first-visit clocks

The [formal proof guide](../notes/CollatzGaussianClocks.md) gives the constants and compares the [paper argument](../notes/CollatzDensityClocks.md). All three clocks include visits at time zero.

* [Joint transfer](Collatz/ClockTransfer.lean) and the [one-step estimate](Collatz/ClockStep.lean) retain the odd count as well as the endpoint. The [rank error](Collatz/ClockRanks.lean) and [exact cosine bounds](Collatz/ClockCos.lean) control the [Gaussian approximation](Collatz/ClockModel.lean).
* A [square-root budget](Collatz/ClockBudget.lean), [schedule](Collatz/ClockSchedule.lean), [base case](Collatz/ClockBase.lean), [one-step comparison](Collatz/ClockComparison.lean) and [induction](Collatz/ClockIteration.lean) give the [characteristic function limit](Collatz/ClockLimit.lean).
* [Lévy convergence](Collatz/ClockDistribution.lean) and the [endpoint correction](Collatz/ClockScale.lean) yield a [law for moving integer cutoffs](Collatz/ClockLaw.lean). The [visit identities](Collatz/ClockVisits.lean) give the [three first-visit laws](Collatz/ClockApplication.lean), including ordinary targets skipped by shortcut steps.
* The [ordinary test](Collatz/ClockDeadline.lean) works with 7.23 steps per bit, rounded down. The [dyadic gap criterion](Collatz/ClockGaps.lean) works both with the initial budget of $3L$ and with $\lfloor2.41(L+1)\rfloor$ odd inputs. The estimate on those gaps remains open.

## Reading failure density from parity counts

[BiasPower](Collatz/BiasPower.lean) verifies the small cases by kernel computation and proves the growth inequality for all remaining inputs. [BiasRates](Collatz/BiasRates.lean) and [BiasTargets](Collatz/BiasTargets.lean) turn the fixed-target clock laws into a statement for arbitrary varying events. [BiasLimit](Collatz/BiasLimit.lean) proves that one exceptional set works simultaneously for every later observation time and every threshold in the stated band.

[BiasCertificate](Collatz/BiasCertificate.lean) supplies the $9k$ test, its one-sided guarantee and the limiting proportion of rejections. [BiasWords](Collatz/BiasWords.lean) removes forward iteration from the count and proves that an upper bound along a subsequence is equivalent to the ordinary conjecture. The upper bound is open. See the [proof](../notes/CollatzParityTest.md) and [numerical checks](../checks/results/bias.txt).

[BiasBlock](Collatz/BiasBlock.lean) and [BiasDoubles](Collatz/BiasDoubles.lean) reduce the observation to a block near the typical shortcut visit. [BiasAverage](Collatz/BiasAverage.lean) proves the density bounds and simultaneous decisions for all lengths above a given scale. [BiasScan](Collatz/BiasScan.lean) gives the integer-only comparison using visits to 3 modulo 4. See [§5](../notes/CollatzParityTest.md#5-observing-only-a-short-block).

## Harmonic parity

[HarmonicFlow](Collatz/HarmonicFlow.lean) gives the finite identity for a single weighted parity. [HarmonicPrefix](Collatz/HarmonicPrefix.lean) and [HarmonicSum](Collatz/HarmonicSum.lean) bound the ternary progression error uniformly in the observation time. [HarmonicIdentity](Collatz/HarmonicIdentity.lean) passes to the lower boundary and [HarmonicExact](Collatz/HarmonicExact.lean) identifies it with a mixture over all components. [HarmonicBound](Collatz/HarmonicBound.lean) proves the bounds in terms of the missing density and two equivalences to the ordinary conjecture. See the [proof](../notes/CollatzHarmonicParity.md) and [enclosures](../checks/results/harmonic.txt). The required upper bound remains open.

## First-visit phases and pair probabilities

The [phase proof](../notes/CollatzPhases.md) develops the following steps.

* [Periodic families](Collatz/PhaseFamily.lean), [dilation](Collatz/PhaseDilation.lean), [balance](Collatz/PhaseBalance.lean) and [visits](Collatz/PhaseVisits.lean) give the clock residues. [Joint deadlines](Collatz/PhaseCentral.lean) use the [bounded correction](Collatz/PhaseOrder.lean) on a simple path.
* The [moving-target theorem](Collatz/PhaseMoving.lean) and [atom bounds](Collatz/PhaseDiffuse.lean) control individual states. [Total mass](Collatz/PhaseEscape.lean) equals the density of eventual periodicity, with the [tail criterion](Collatz/PhaseDiagonal.lean) for escape.
* [Meeting times](Collatz/PhaseMeetings.lean), [uniform state frequencies](Collatz/PhaseState.lean), the [two-time comparison](Collatz/PhaseCross.lean) and the [extra-step test](Collatz/PhaseAdjacent.lean) use two independent uniform starts. The [ordinary](Collatz/PhaseOrdinaryEnergy.lean) and [mixed](Collatz/PhaseMixedEnergy.lean) probabilities use the same finite [dot-product bound](Collatz/PhaseCompare.lean).
* [Testing cycles and escape separately](../notes/CollatzPairTests.md) uses the [period comparison](Collatz/PhaseContrast.lean), [intersections](Collatz/PhaseMeet.lean), [component weights](Collatz/PhaseSubmass.lean), [difference of meeting probabilities](Collatz/PhaseGap.lean) and [paths without a repeat](Collatz/PhaseFlight.lean). [PhaseExtraCycles](Collatz/PhaseExtraCycles.lean) gives two nonnegative tests and [PhaseSeparation](Collatz/PhaseSeparation.lean) bounds the density in terms of the two collision probabilities. Both vanishing estimates remain open.

See the [phase counts](../checks/results/phases.txt) and [intersections](../checks/results/intersections.txt) for integer examples.

## Translation of endpoint labels

For $2^k$ inputs and $k$ shortcut steps, [CutLabels](Collatz/CutLabels.lean) proves the translation identity, including restrictions on the number of odd inputs. [CutBlocks](Collatz/CutBlocks.lean) excludes three relative crossing positions and [CutPacking](Collatz/CutPacking.lean) gives the bound $\lfloor k(k+1)/6\rfloor$ for arbitrary nonnegative shifts.

At ternary cuts [CutReduction](Collatz/CutReduction.lean) proves both linear bounds and reduces shared labels to orbits on a finite initial interval. [CutLaunch](Collatz/CutLaunch.lean) and [CutBinary](Collatz/CutBinary.lean) produce shared labels from starts in this interval. [CutEquivalence](Collatz/CutEquivalence.lean) proves the criterion for at least 55 percent odd inputs. [CutProfile](Collatz/CutProfile.lean) gives the maximum and bounded gaps for intermediate counts. See the [translation note](../notes/CollatzTranslationCost.md) for the boundary between these results and the paper proofs.

## Two independent paths with separate deadlines

[Meetings with two deadlines](../notes/CollatzTimedPairs.md) treats all four choices of shortcut or ordinary clocks. Times may differ even on the same choice of map.

* [IntersectionFinite](Collatz/IntersectionFinite.lean) compares an intersection with first entrances to a fixed low interval. [IntersectionClock](Collatz/IntersectionClock.lean) includes positive and negative shifts. [IntersectionAtoms](Collatz/IntersectionAtoms.lean) controls first entrances at a common value and the absence of any entrance.
* [IntersectionLabel](Collatz/IntersectionLabel.lean) separates late starts on the two paths. [IntersectionComparison](Collatz/IntersectionComparison.lean) proves the product estimate uniformly in both deadlines. [IntersectionLimit](Collatz/IntersectionLimit.lean) gives the exact central and sparse sequence criteria. [IntersectionScan](Collatz/IntersectionScan.lean) gives the integer test with 482 or 723 hundredths of a step per bit.
* [PhaseJointState](Collatz/PhaseJointState.lean) controls pairs of endpoint labels on each input, with four free deadlines across the two inputs. [PhaseJointEnergy](Collatz/PhaseJointEnergy.lean) detects other cycles. [PhaseJointGap](Collatz/PhaseJointGap.lean) reduces the error in recovering the sum of squared exceptional component masses.

## Sharp deadlines across windows

The [window theorem](../notes/CollatzWindowClocks.md) uses the following steps.

* [Agreement on balanced mergers](Collatz/ClockDiscord.lean), the [window law](Collatz/ClockWindow.lean) and [central Gaussian value](Collatz/ClockRounding.lean) give the exact short-window limit under a common deadline.
* [Residue selection](Collatz/ClockSelected.lean), a [restricted transfer](Collatz/ClockRestricted.lean), a [fixed prefix](Collatz/ClockPrefix.lean) and the [new center](Collatz/ClockCenter.lean) let us use a [positive Gaussian tail](Collatz/ClockTail.lean) on a positive fraction of merging prefixes. This gives the [uniform lower bound](Collatz/ClockBound.lean) at all widths up to any fixed critical multiplier.
* [Subsequences and liminf](Collatz/ClockCritical.lean) and the [three clock applications](Collatz/ClockCoverage.lean) include an exact characterization of the odd-input budgets in the dyadic gap problem. The gap estimate itself remains open.

[ClockUniform](Collatz/ClockUniform.lean) passes from fixed normalized cutoffs to a common estimate for every integer deadline. [ClockAllWidths](Collatz/ClockAllWidths.lean) adds the window error for every width.

## Reproduce

With Git and [Elan](https://github.com/leanprover/elan) installed, run from the repository root. The Mathlib cache is optional. The first build compiles over a thousand files from the density project and can take significant time and disk space.

~~~sh
lake exe cache get
make check-lean
~~~

The default project builds the [Collatz library](Collatz.lean). Four previous standalone standard-library proofs are also checked, with warnings as errors. Use `make check-std` to run only those four. Set `LEAN_NUM_THREADS` to limit parallel jobs on smaller machines.

[Audit.lean](Audit.lean) independently restates the target map and the entire window equivalence, checks the density implication's type and rejects imports of the upstream statement-only challenge. It collects transitive axiom dependencies for every declaration in the imported project and density modules. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. A conditional theorem can pass this audit while still having hypotheses. The audit does not discharge them.

For a separate replay of all imported and project declarations into an empty kernel environment, run `make replay-lean`. This uses Lean's own kernel. It is a more expensive check than building the project and listing axioms.

## Comparing clocks on one start

[PhaseCoincidence](Collatz/PhaseCoincidence.lean) gives the exact-index correction to the uniform formula. [PhaseTrioTest](Collatz/PhaseTrioTest.lean) splits the three-endpoint test according to repetition. [PhasePredLimit](Collatz/PhasePredLimit.lean) bounds the optimum for lists of guesses of the odd count using only the endpoint. [PhasePredCorrection](Collatz/PhasePredCorrection.lean) gives a second criterion for no escape with one integer inequality. See [proofs](../notes/CollatzSingleClock.md) and [examples](../checks/results/single_clock.txt).

## Moving cuts and grid bounds

[CutGrid](Collatz/CutGrid.lean) checks a potential on 864 refinements and proves the bound $k(k+61)/12$ for every translation and odd-count filter. The [second certificate](../checks/verify_clock_grid.py) for the $1/22$ leading coefficient is separate from the Lean audit.

[CutOffset](Collatz/CutOffset.lean) makes the inverse offset bounded at every cost above the entropy slope. [CutMoving](Collatz/CutMoving.lean) gives shared labels with bounded gaps across a uniform region. [CutPrescribed](Collatz/CutPrescribed.lean) proves the single-count criterion, including its integer version at three fifths. [CutUniform](Collatz/CutUniform.lean) gives the uniform linear bounds and the unconditional obstruction for depths from 56 to 60 percent of the bit length. See the [moving-cut proof](../notes/CollatzMovingCuts.md).

## Residual endpoints

[CutResidual](Collatz/CutResidual.lean) recovers an orbit value from a shared label and proves the one-length test with arbitrarily slowly growing odd counts. [CutExamples](Collatz/CutExamples.lean) verifies arithmetic progressions for both allowed endpoints. The [residual proof](../notes/CollatzResidualEndpoints.md) gives the full quantifiers and explains the cost dependence.

[CutTailScalar](Collatz/CutTailScalar.lean) and [CutTailRoots](Collatz/CutTailRoots.lean) bound the frequency of large inverse offsets. [CutTailPath](Collatz/CutTailPath.lean) extracts the first inverse gap from a shared label. The [period](Collatz/CutTailPeriod.lean) and [time bound](Collatz/CutTailClock.lean) give a [finite estimate](Collatz/CutTailCount.lean) for distinct exceptional pairs across every bit length. [CutTailLimit](Collatz/CutTailLimit.lean) allows growing cut depth. [CutTailGaps](Collatz/CutTailGaps.lean) proves 735 consecutive clean relative counts and `all_gaps_iff`. See the [proof guide](../notes/CollatzCleanRuns.md) for definitions and scope.

## First drops and cycle periods

[DropVerify](Collatz/DropVerify.lean) uses only core Lean and proves the Boolean certificate with kernel reduction. [DropTransfer](Collatz/DropTransfer.lean) checks the tables and lifting rules, proving convergence through $2^{24}+1$. The [count estimate](Collatz/CutTailChecked.lean) gives runs of $1\,505\,389$. [DropTwelve](Collatz/DropTwelve.lean) compares the sizes of twelve successive odd inputs. [DropPeriod](Collatz/DropPeriod.lean) excludes second cycles of shortcut period below 21,565. [DropPhase](Collatz/DropPhase.lean) applies the new denominator to both clock tests. The earlier phase tests still use only the small initial range. [Proof and independent check](../notes/CollatzFirstDrops.md)

## Survival through 21 steps

[CutTailOverlap](Collatz/CutTailOverlap.lean) and [CutTailStrong](Collatz/CutTailStrong.lean) bound the inverse contribution of a start $z$ by $9/(2z^2)$ after the first gap. [CutDigits](Collatz/CutDigits.lean), [CutHeight](Collatz/CutHeight.lean) and [CutMoment](Collatz/CutMoment.lean) reduce forward survival to a reflected walk and verify two moments by kernel computation. [CutTailSum](Collatz/CutTailSum.lean) bounds the contribution of one residue class. [CutTailSurvival](Collatz/CutTailSurvival.lean) and [CutTailWalk](Collatz/CutTailWalk.lean) combine the estimates. [CutTailRecord](Collatz/CutTailRecord.lean) proves the run length $28\,397\,374$ and a lower bound on the number of starts of such runs. [Proof guide](../notes/CollatzResidualWalk.md)
