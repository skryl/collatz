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

The [Lean audit](../formal/Audit.lean) checks formal statements and dependencies. The critical profile and rate remain paper results. [Research record](CollatzResearchRecord.md) · [Sources](../SOURCES.md)

\newpage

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
