# Collatz Conjecture

This repository collects research on how quickly consecutive Collatz trajectories can merge and how often an interval contains a starting value that reaches 1. The latest research update is dated **12 December 2026**. The conjecture remains open. Lean verifies equivalent criteria using [critical windows](notes/CollatzFormalReduction.md), [terminal branch densities](notes/CollatzTerminalBranches.md), [finite inverse tests](notes/CollatzFiniteTraces.md) and [three-term sums](notes/CollatzAdditive.md).

[Two-page summary](reports/CollatzProgress.pdf) · [Collected proofs](reports/CollatzCollectedProofs.pdf) · [Summary as Markdown](notes/CollatzProgress.md) · [Cited sources](SOURCES.md)

## Results and open question

For each anchor $1\le n\le X$, look for a start that reaches 1 among $n,\ldots,n+D-1$. Let $M_X(D)$ be the fraction of anchors where the search fails, allowing unlimited time. The [natural density proof](notes/CollatzNaturalDensity.md) gives one number $h\in(0,1]$, the density of starts reaching 1. **Proving $h=1$ remains open.**

With $x=\log_2 X$ and $A_X=\log_2D/\sqrt x$, the [window law](notes/CollatzOverview.md) has three regimes.

| Width | Limit of $M_X(D)$ | Proof status |
| --- | --- | --- |
| $A_X\to0$ | $1-h$ | [Lean](formal/Collatz/MeanCoverage.lean) |
| $A_X\to A\in(0,\infty)$ | $\Psi_h(A/(\kappa-\log_2 3))$ | [Paper proof](notes/CollatzCriticalSets.md) |
| $A_X\to\infty$ | $0$ | [Paper proof](notes/CollatzRotation.md) |

Lean proves that the [limiting worst inverse cost](notes/CollatzFiniteSlope.md) $\kappa=1.64179412077\ldots$ is the solution above one of $\kappa\ln\kappa-(\kappa-1)\ln(\kappa-1)=\ln3$. The critical argument is therefore about $17.59584 A$. The [Brownian probability](notes/CollatzRotationProfile.md) $\Psi_h$ measures the chance that no survivor of a merging family receives a success label. It is strictly positive at every finite argument if $h<1$. The [gap bounds](notes/CollatzNegativeGaps.md) give $(1-h)e^{-\rho_h B}\le\Psi_h(B)\le e^{-\rho_h B}$ for every fixed $B>0$ and $0<h<1$. Under the same hypothesis the [exponential rate](notes/CollatzAngularVariance.md) applies to actual misses as $A_X\to\infty$ through $A_X\le(\log x)^\zeta$ for **every fixed $0<\zeta<1/14$**. These profile and rate estimates remain paper results. [Prior work](notes/CollatzWindowLiterature.md)

[Lean also proves](notes/CollatzQuadratic.md) that a counterexample forces $M_X(D)\ge\rho\exp(-C(\ln D)^2/\ln X)$ for $1\le D\le X^c$ with absolute constants $c,C>0$. Consequently **any one sufficiently small fixed $p>0$** would settle Collatz if $M_X(\lfloor X^p\rfloor)\le X^{-p/100}$ for arbitrarily large $X$. The [finite version](formal/Collatz/QuadraticGaps.lean) uses $X=2^{m^3}$ and $D=2^{m^2}$. The upper bound is open.

A [single parity test](notes/CollatzHarmonicParity.md) uses $H_m=m^{-1}\sum_{n=1}^{2^m}(2(T^m n\bmod2)-1)/n$. With $c=\ln2-\frac12\ln3$, [Lean proves](formal/Collatz/HarmonicBound.lean) that its lower and upper limits lie in $[c(1-h)/4,c(1-h)]$. **Collatz is equivalent to $\liminf H_m\le0$.** This sign estimate remains open.

With a finite ordinary deadline $k(X)$ put $t_X=(k(X)-3x/(2-\log_2 3))/\sqrt{x}$. For any width with $A_X$ bounded, [Lean proves](notes/CollatzWindowClocks.md) that the missed fraction tends to zero **if and only if Collatz holds and $t_X\to+\infty$**. The same condition applies along any prescribed unbounded sequence tending to infinity. At $A_X\to0$ and $t_X\to0$, the missed fraction tends to $1-h/2$. A [uniform estimate](formal/Collatz/ClockAllWidths.lean) holds for all deadlines simultaneously.

The [finite-time profile](notes/CollatzWindowProfile.md) on paper starts the same Brownian family at $-A/(2-\log_2 3)$ and counts just the survivors ending at or below $t/(1+\log_2 3)$ for a finite ordinary deadline on this scale. If the first multiple of $2^{\lfloor\log_2 D\rfloor}$ in the window reaches 1, it ties or wins the race for all three clocks, except on a set of anchors of density tending to zero. The [short-window correction](notes/CollatzShortDeadlines.md) measures how often neighboring starts change the answer at a fixed deadline.

A **balanced merger** occurs when all trajectories reach the same integer after the same number of shortcut steps and with the same number of odd inputs. A shortcut step halves an even integer or takes an odd integer $n$ to $(3n+1)/2$.

| Question | Result in the research notes | Proof |
| --- | --- | --- |
| Can convergence be tested without specifying a target? | For $k=1+\lfloor\log_2 X\rfloor$, run two independent starts for $5k$ shortcut steps. Allow the second one extra step. Agreement for a fraction tending to one is equivalent to Collatz. | [Lean](formal/Collatz/PhaseAdjacent.lean) · [Proof](notes/CollatzPhases.md) · [Counts](checks/results/phases.txt) |
| How long would a second cycle have to be? | With convergence verified through 16,777,217, Lean proves lower bounds of 13,606 odd inputs, 21,565 shortcut steps and 35,171 ordinary steps. External computations cover larger ranges. | [Proof](notes/CollatzFirstDrops.md) · [Lean](formal/Collatz/DropPeriod.lean) · [Check](checks/results/drop.txt) |
| Can cycles and escape be tested separately? | If $S,O$ are the limiting agreement probabilities at $5k$ shortcut and $8k$ ordinary steps respectively, then $2S=3O$ exactly when there is no other positive cycle. A separate intersection count detects escape. | [Tests](notes/CollatzPairTests.md) · [Lean](formal/Collatz/PhaseContrast.lean) · [Counts](checks/results/intersections.txt) |
| What if the paths have separate deadlines? | For either choice of map on each path, the meeting probability is the product of both Gaussian arrival probabilities and the chance of sharing a component, up to a uniform error tending to zero. At the two centers a limit of $1/4$ is equivalent to Collatz. | [Proof](notes/CollatzTimedPairs.md) · [Lean](formal/Collatz/IntersectionLimit.lean) · [Counts](checks/results/timed_pairs.txt) |
| Can a single input distinguish cycles and escape? | Compare one shortcut endpoint with three consecutive ordinary states on that input. Split misses by whether a shortcut state has repeated. Each limiting fraction is zero exactly when the corresponding type of failure is absent. | [Proof](notes/CollatzSingleClock.md) · [Lean](formal/Collatz/PhaseTrioTest.lean) · [Counts](checks/results/single_clock.txt) |
| How much can a shift change the set of endpoint labels? | On $2^k$ starts, Lean bounds the increase by the smaller of $k(k+1)/6$ and $k(k+61)/12$. A separate integer certificate gives $k^2/22+13k$. | [Proof](notes/CollatzCutGrid.md) · [Lean](formal/Collatz/CutGrid.lean) · [Certificate](checks/verify_clock_grid.py) |
| How many consecutive counts can we handle? | [Lean proves runs of 28,397,374 relative counts](notes/CollatzResidualWalk.md) with only two allowed shared endpoints, for every bit length and all depths up to any fixed bound. A paper argument with separate integer checks gives 128,465,352,894. Arbitrary run lengths are equivalent to Collatz. | [Proof](notes/CollatzCleanRuns.md) · [Lean](formal/Collatz/CutTailRecord.lean) · [Computation](notes/CollatzResidualSurvival.md) |
| What if we count exceptional pairs up to a given bit length? | The count divided by the maximum bit length has a [limit](notes/CollatzResidualLimit.md) for slowly growing cut depths. The limit vanishes if and only if Collatz holds. No proof of vanishing is known. | [Range of depths](notes/CollatzResidualRange.md) · [Sharpness](notes/CollatzResidualBounds.md) |
| How slowly can the tested odd count grow? | Arbitrarily slowly, if we keep the endpoint. At one length and count, test consecutive depths for two permitted endpoints. Infinitely many passes for every interval size and minimum depth are equivalent to Collatz under the stated upper bound on the count. | [Proof](notes/CollatzResidualEndpoints.md) · [Lean](formal/Collatz/CutResidual.lean) · [Examples](formal/Collatz/CutExamples.lean) |
| Can we test just one odd count? | At a ternary cut, look only for shared labels with $\lfloor3k/5\rfloor$ odd departures. Arbitrarily long gaps at arbitrarily deep cuts are equivalent to Collatz with the depth restriction in the theorem. Depths between 56% and 60% of $k$ always give a hit within 31 lengths for large $k$. | [Proof](notes/CollatzMovingCuts.md) · [Lean](formal/Collatz/CutPrescribed.lean) · [Checks](checks/results/moving_cuts.txt) |
| Can a bounded parity word detect failures? | Among $1\le n\le X$, the fraction with more than $5k$ odd inputs in $9k$ shortcut steps tends to $1-h$, with $k=1+\lfloor\log_2 X\rfloor$. The remaining starts reach 1 by step $9k+70$. | [Lean](formal/Collatz/BiasWords.lean) · [Proof](notes/CollatzParityTest.md) · [Shorter test, §5](notes/CollatzParityTest.md#5-observing-only-a-short-block) |
| What is the minimum cost in the worst case? | The maximum minimum through $n$ inverse odd steps, divided by $n$, is strictly above $\kappa$ at every positive depth and tends to $\kappa$. Lean verifies $1.6417941206<\kappa<1.6417941209$. | [Integer paths in Lean](formal/Collatz/CarryUniform.lean) · [Proof](notes/CollatzFiniteSlope.md) · [Checks](checks/results/carry_return.txt) |
| What inverse odd frequency is attainable? | For a Haar-typical ternary unit the optimum is exactly $1/\kappa=0.60908976792\ldots$. Every unit admits a path attaining this mean. The entropy formula also holds with exponents capped at any $M\ge6$. | [Finite proof](notes/CollatzFiniteSlope.md) · [Carry proof](notes/CollatzFullEntropy.md) · [Transfer](notes/CollatzCarryTransfer.md) · [Finite caps](notes/CollatzCapEntropy.md) |
| How slow can a terminating orbit be? | For every sufficiently large $X$, some odd start in $(X/2,X]$ first reaches 1 after more than $41.677647\ln X$ shortcut steps and $67.063075\ln X$ ordinary steps. Many starts can share both times. Matching upper bounds are open. | [Lean](formal/Collatz/CarryClocks.lean) · [Proof](notes/CollatzLongClocks.md) · [Checks](checks/results/long_clocks.txt) |
| What is the gain from checking the rest of a short window? | For $a=\log_2D\to\infty$ with $a=o(\sqrt x)$ the extra success probability is $(2\sqrt{d/\pi}\,\Gamma_0 h(1-h)+o(1))a/\sqrt x$, where $d=1-\frac12\log_2 3$ and $\Gamma_0=d/(\kappa-\log_2 3)$. | [Short windows](notes/CollatzShortWindows.md) and [local fractions at subpower widths](notes/CollatzShortMoments.md) |
| Which mixed patterns are possible if Collatz fails? | At any length a mixed pattern occurs exactly when it has a finite split witness, under the failure hypothesis. There are 10,307 such splits at length 16. The word `010010` and its complement are impossible. | [Split frequencies](notes/CollatzThreeSurvivors.md) · [Table and assumptions](notes/CollatzPatterns.md) · [Exclusion in Lean](formal/Collatz/Pattern.lean) |
| How variable are the fractions within windows? | With $D=\lfloor X^\lambda\rfloor$ for fixed $0<\lambda<1$, their variance tends to $h(1-h)(2/\pi)\arcsin\sqrt{1-\lambda}$. | [Local densities](notes/CollatzLocalFractions.md) |
| How likely is a balanced merger? | If $\log_2D/\sqrt N\to A>0$, the merger probability after $N$ steps for a uniform binary anchor tends to $\operatorname{erfc}(\Gamma_0 A)$, where $\Gamma_0=(1-\frac12\log_2 3)/(\kappa-\log_2 3)$. | [Early counts](notes/CollatzEarlyRange.md) and [merger law](notes/CollatzCriticalLaw.md) |
| Which rate at polynomial widths would suffice? | $M_X(\lfloor X^\lambda\rfloor)=O(X^{-\lambda/100})$ along an unbounded sequence for one fixed $0<\lambda\le 0.0000157$ would imply Collatz. This rate is open. | [Progression estimates, §5](notes/CollatzProgressions.md) |
| How soon can a block of $D$ consecutive starts merge? | For sufficiently large $D$, the minimum lies between $8.63768\log_2 D$ and $\lceil62\ln D\rceil$ shortcut steps. | [Lower bound](notes/CollatzStrideBound.md) and [construction](notes/CollatzDirectedMerger.md) |
| How long can a block be if every member uses exactly $r$ odd inputs to merge? | For sufficiently large $r$, the maximum lies between $\lfloor e^{r/33}\rfloor$ and $2^{(1-\frac12\log_2 3+o(1))r}$. | [Construction](notes/CollatzDirectedMerger.md) and [upper bound](notes/CollatzStrideBound.md) |
| When do successful paths reach 1? | The first-visit law is Gaussian on the successful mass $h$, with centers of about 7.2283 ordinary steps, 4.8188 shortcut steps and 2.4094 odd inputs per bit. | [Proof and constants](notes/CollatzGaussianClocks.md) · [Lean](formal/Collatz/ClockApplication.lean) |
| What would suffice on dyadic samples? | At $X=2^L$, $D=2^{\lfloor\sqrt L\rfloor}$ the fraction missed under a $3L$ odd-input budget must approach zero along some unbounded sequence. This is equivalent to Collatz, even with the smaller budget $\lfloor2.41(L+1)\rfloor$. | [Gap equivalence in Lean](formal/Collatz/ClockGaps.lean) · [Finite counts](checks/results/clocks.txt) |
| Can every large sum be made from fast starts? | Yes for three positive summands. Write $x=1+\lfloor\log_2(N+1)\rfloor$, $c=3/(2-\log_2 3)$. Every large $N$ has such a representation with all three reaching 1 by $cx+t\sqrt x$ ordinary steps for each fixed real $t$. The fraction with two hits by $cx$ and a third start missing by $7.23x$ tends to $(h/2)^2(1-h)$. | [Proof](notes/CollatzAdditive.md) · [Integer test](formal/Collatz/AdditiveCompare.lean) · [Checks](checks/results/additive.txt) |
| How far do most individual orbits descend? | For all $B,X\ge1$ at most $KXB^{-0.0503155}$ starts through $X$ miss $[1,B]$ by $\lfloor3968(1+\lfloor\log_2 X\rfloor)/19\rfloor$ ordinary steps. The exponent exceeds $1-H_2(\log_3 2)+1/3700$. | [Proof](notes/CollatzTranslatedBarrier.md) · [Lean](formal/Collatz/StrongTheorem.lean) · [Checks](checks/results/translated_barrier.txt) |
| How much of the basin is accounted for by the last odd inputs? | Exactly $h=\sum_{j\ge2}h_j$ where $h_j$ is the visiting density of $(4^j-1)/3$. A list of $O(1.9314502^R)$ branches captures all but $K_r r^R$ of $h$ for $r>0.9657251$. Each branch may have a different clock and deadline in the Gaussian limit. | [Decomposition](notes/CollatzTerminalBranches.md) · [Tails](notes/CollatzTranslatedBarrier.md) · [Clocks in Lean](formal/Collatz/StrongEmpiricalTerminal.lean) |
| How small can the exceptional set be made on paper? | Uniformly for $X\ge B\ge4$, the fraction that stays above $B$ is $O(B^{-.06961})$. The proof also bounds late first visits and landings in an arbitrary set. It uses the Subspace Theorem and has an ineffective constant. | [Proof](notes/CollatzDeadline.md) · [Shift estimate](notes/CollatzBarrierShifts.md) · [Gap sums](notes/CollatzModulation.md) |
| How many different endpoints can an interval produce? | A paper bound for any interval of length $m$ is $O(m^{.930434})$ after nine shortcut steps per bit, even if we keep the odd count. At 17.834 steps per bit the exponent is .93038505. The latter also bounds visits by a simple trajectory. | [Image bound and reduced tests](notes/CollatzCompression.md) · [Coding of meetings](notes/CollatzResidualCoding.md) |
| Which maxima need inverse tests? | The original test needs at most $12(1.932)^k$ targets in $[2^k,2^{k+1})$. Both target count and depth are $O(1.9314502^k)$ after compression. This uses a bound on joint images for every translated interval of length $2^k$ and $14t\ge158k$. Two comparisons on the reduced list remain open. | [Equivalence](notes/CollatzFiniteTraces.md) · [Bounds in Lean](notes/CollatzTranslatedBarrier.md) |
| What would imply convergence for every starting value? | For one fixed $A>0$, it suffices that the fraction of windows of length $\lfloor e^{A\sqrt{\ln X}}\rfloor$ containing a start that eventually reaches 1 tends to one along an unbounded sequence of $X$. The anchor is chosen uniformly from $1,\ldots,\lfloor X\rfloor$. Proving this coverage estimate is open. | [Checked equivalence](formal/Collatz/Coverage.lean) |

The asymptotic bounds are research manuscripts. The notes identify which arguments use preprints, which finite inequalities have computational certificates, and which lemmas have Lean proofs. The literature comparison is preliminary. [Research record](notes/CollatzResearchRecord.md)

## Lean status

[Lean proves](formal/Collatz/Density.lean) that a single positive counterexample forces positive lower density of counterexamples. The [natural mean proof](formal/Collatz/MeanLimit.lean) establishes existence of the density. The [formal reduction](formal/Collatz/Coverage.lean) then proves that the conjecture is equivalent to arbitrarily small missed fractions at arbitrarily large sample sizes for any one fixed positive multiplier. The [integer-only version](notes/CollatzGaussianClocks.md) uses $D=2^{\lfloor\sqrt{\lfloor\log_2 X\rfloor}\rfloor}$ and a [finite search](formal/Collatz/ClockDeadline.lean) of 7.23 ordinary steps per sample bit, rounded down. The only missing input for this route is the fixed-multiplier coverage estimate itself. The estimate at growing multipliers has a paper proof. [Proof map and reproduction instructions](formal/README.md)

## Repository layout

| Location | Contents |
| --- | --- |
| [plans/](plans/) | Research plans, status and links to results |
| [notes/](notes/) | Editable Markdown proofs, the research record and supporting notes |
| [reports/](reports/) | Downloadable summary and collected proofs with a linked chapter guide |
| [checks/](checks/) | Python and C++ verifiers, with [recorded output](checks/results/) |
| [formal/](formal/) | [Lean project, proof status and axiom audit](formal/README.md) |
| [SOURCES.md](SOURCES.md) | Bibliography with the role of the main references |
| [Original archive](archive/2026-12-12/CollatzProofsAndChecks.zip) | The 74-file research packet as delivered, including individual chapter PDFs |

## Reproduce the checks

Run these commands from the repository root. The numerical checks use Python 3.8 or later with assertions enabled, and a C++17 compiler. The [Lean project](formal/README.md) uses Lean 4.35.0-rc2 and pins Mathlib and AxiomMath's predecessor-density proof. The first full build is substantial. The recorded output includes all 512 four-level cases and 1,010,394 lifted residue comparisons. A separate [pair and block check](checks/results/fair.txt) enumerates 478,764 binary leaves and 36,855 blocks.

~~~sh
make check
lake exe cache get
make check-lean
~~~

Run `make check-passage` to reproduce the [binary](checks/results/binary_barrier.txt) and [ternary](checks/results/ternary_fourth.txt) estimates, [shift bounds](checks/results/barrier_shifts.txt), [gap moments](checks/results/modulation.txt), [power saving](checks/results/barrier_rates.txt) and [image counts](checks/results/compression.txt). It needs Python 3.9+, a C++17 compiler named `c++` supporting `unsigned __int128`, GMP development files and about 3 GiB of available memory.

A separate `make check-profile` runs the [walk and angular checks](checks/results/angular.txt), [inverse policy certificates](notes/CollatzInverseWindow.md), the [additional inverse-word calculations](notes/CollatzStrictGain.md) and [pair constant](notes/CollatzSiblingLoss.md). It uses NumPy, a C++17 compiler with OpenMP and about 1.71 GiB for the largest check. It does not reconstruct the external depth-22 certificate.

## Continue the research

Use this repository for further work. Archive each new plan in the [plan index](plans/README.md) and verify the plan commit on GitHub before implementation. Edit the relevant manuscript in `notes/`, keep its citations and verification instructions with the result, and update the research record when a bound or dependency changes. To regenerate both PDFs, install Pandoc, XeLaTeX with the standard Pandoc LaTeX dependencies, and PyMuPDF. The December build used Pandoc 3.1.11.1 and PyMuPDF 1.26.6.

~~~sh
python3 tools/build_proofs.py
~~~
