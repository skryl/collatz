# Collatz blocks and the coverage problem

*Research update, 12 December 2026*

**The conjecture remains open.** Lean verifies equivalent tests using window coverage, branch densities, parity, inverse paths, meetings, ternary cuts and sums. A paper argument identifies the limiting chance that a window contains no start reaching 1, in terms of the still unknown convergence density $h$.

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

Put $\alpha=\log_2 3$ and $d=1-\alpha/2$. The [early count argument](CollatzEarlyRange.md) determines how the possible counts of odd inputs spread out. Lean shows the [worst inverse cost](CollatzFiniteSlope.md) per odd step tends to $\kappa=1.64179412\ldots$, solving $\kappa\log\kappa-(\kappa-1)\log(\kappa-1)=\log3$. This converts $A$ into an interval of length $B=A/(\kappa-\alpha)\approx17.59584 A$. The same $\kappa$ gives [slow terminating starts](CollatzLongClocks.md). In every sufficiently large $(X/2,X]$ some odd start takes more than $67.063075\ln X$ ordinary steps to reach 1.

The [rotation argument](CollatzRotationProfile.md) identifies the limiting search on that interval. Start particles on a fine grid, moving as independent Brownian motions of variance rate $1/(4d^3)$ until they meet. Particles that meet stay together. At time 1 mark each survivor independently with probability $h$. The probability of no marks tends to $\Psi_h(B)$ as the mesh tends to zero. The limit is positive for every finite $B$ if $h<1$.

## What remains to be shown?

Given a counterexample, [the rate estimate](CollatzAngularVariance.md) gives $-\log M_X(D)\sim c A_X$ with $0<c<\infty$ when $A_X\to\infty$ and $A_X\le(\log x)^\zeta$ for fixed $0<\zeta<1/14$. Proving that this ratio to $A_X$ instead grows without bound along a single such sequence would settle Collatz. [Lean also gives a power-width test](CollatzQuadratic.md). For any sufficiently small fixed $p>0$, it suffices to prove $M_X(\lfloor X^p\rfloor)\le X^{-p/100}$ for arbitrarily large $X$. Both upper bounds remain open.

The [Lean audit](../formal/Audit.lean) checks the statements and dependencies of the formal results. The critical profile, supercritical rate, local variance and merger time estimates are paper arguments. [Research record](CollatzResearchRecord.md) · [Sources](../SOURCES.md)

\newpage

## Eight ways to test the open step

A [counterexample](CollatzFormalReduction.md) forces a positive density of failures. For $X=2^L$, $D=2^{\lfloor\sqrt L\rfloor}$, [testing coverage](CollatzWindowClocks.md) with a budget of $3L$ odd inputs suffices.

The [visiting densities](CollatzTerminalBranches.md) $h_j$ of $(4^j-1)/3$ satisfy $h=\sum_{j\ge2} h_j$. Showing that finite sums approach one suffices. Just $O(1.930748^R)$ branches carry all but $K_r r^R$ of $h$ for $r>0.965374$ by the [tail bound](../formal/Collatz/PacedYMass.lean). [Lean](../formal/Collatz/StrongEmpiricalTerminal.lean) allows a distinct deadline and clock per branch.

With $k=1+\lfloor\log_2 X\rfloor$, the fraction through $X$ exceeding $5k$ odd inputs in $9k$ [shortcut steps](CollatzParityTest.md) tends to $1-h$. All others reach 1 within $9k+70$ steps. A [single parity](CollatzHarmonicParity.md) with harmonic weights also suffices.

With a verified base, two [recurrence bounds](CollatzFiniteTraces.md) at candidate odd maxima suffice. On $[2^k,2^{k+1})$, [Lean](CollatzStoppedBlocks.md) bounds the [test](../formal/Collatz/YTrace.lean) count and depth by $O(1.930748^k)=o(2^{(H_2(\log_3 2)-1/1260)k})$. A [convergent excursion](../formal/Collatz/TraceCounterexample.lean) refutes a square-root test even at base $2^{68}$.

[Pair agreement](CollatzPhases.md) with budgets $5k,5k+1$ detects failure. [Separate tests](CollatzPairTests.md) detect cycles and escape. At the [Gaussian centers](CollatzTimedPairs.md), a limiting intersection probability of $1/4$ is equivalent to Collatz.

At [ternary cuts](CollatzCleanRuns.md) of depth $1\le a\le A$ and odd count $a+u$, [Lean](CollatzResidualWalk.md) gives arbitrarily late runs of $28\,397\,374$ consecutive $u$ with shared endpoints confined to $3^u+1,3^u+2$ for all lengths. Arbitrary run lengths for each $A$ are equivalent to Collatz.

[Add three positive starts](CollatzAdditive.md) to a prescribed $N$. Put $x=1+\lfloor\log_2(N+1)\rfloor$ and $c=3/(2-\log_2 3)$. The fraction reaching 1 by $cx$ ordinary steps on the first two coordinates and missing by $7.23x$ on the third tends to $(h/2)^2(1-h)$. Vanishing along a subsequence is equivalent to Collatz.

[Two early starts](CollatzTwoTerms.md) suffice for almost every sum in Lean and [every large sum](CollatzClockPairs.md) on paper. Ultimate outcomes at $n,5n$ or $n,N-n$ disagree at rate $2h(1-h)$ even under [parity selection](CollatzPrefixPatterns.md). See also the [Fourier test](CollatzSpectrum.md).

## What a local search can detect

At $D=\lfloor X^\lambda\rfloor$ for fixed $0<\lambda<1$, almost every interval has [sharp agreement bounds](CollatzTranslationPowers.md) for all shifts up to $D$ at once. Neighboring windows have similar [first landing records](CollatzLandingVariation.md) at threshold $R$ exactly when $RD=o(X)$. The [variance](CollatzLocalFractions.md) of the success fraction tends to
$$
                h(1-h)\frac2\pi\arcsin\sqrt{1-\lambda}.
$$
If $1\ll a=\log_2D=o(\sqrt x)$ with $a\to\infty$ and $h<1$, [both outcomes](CollatzShortWindows.md) occur with probability of order $a/\sqrt x$, a [roughly even split](CollatzShortMoments.md) with order $\sqrt{a/x}$. Width 16 allows [10,307 mixed patterns](CollatzPatterns.md) up to exchanging outcomes. Lean excludes `010010`.

## First visits, descent and mergers

By [Lean's Gaussian law](CollatzGaussianClocks.md), the limiting fraction reaching 1 by $3x/(2d)+t\sqrt x$ ordinary steps is $h$ times the centered normal CDF at $t$ with variance $(1+\alpha)^2/(4d^3)$. At critical or shorter widths, misses vanish iff Collatz holds and $t\to+\infty$. See the [finite-time profile](CollatzWindowProfile.md) and [short-window gain](CollatzShortDeadlines.md), which persists even if $h=1$.

Set $x=1+\lfloor\log_2 X\rfloor$. For all $B,X\ge1$, [Lean](CollatzStoppedBlocks.md) proves that at most $KXB^{-0.05084}$ starts through $X$ miss $[1,B]$ by $\lfloor8768x/84\rfloor$ ordinary steps. On paper the [exponent](CollatzDeadline.md) reaches $0.08027$. For large $D$ the minimum shortcut time to merge $D$ consecutive starts with equal odd counts lies between [$8.63768\log_2D$](CollatzStrideBound.md) and [$\lceil62\log D\rceil$](CollatzDirectedMerger.md). See [first arrivals](CollatzRotationClock.md).
