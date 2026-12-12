# Collatz blocks and the coverage problem

*Research update, 12 December 2026*

**The conjecture remains open.** Lean verifies equivalent tests using window coverage, branch densities, parity, inverse paths, meetings and ternary cuts. A paper argument identifies the limiting chance that a window contains no start reaching 1, in terms of the still unknown convergence density $h$.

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

## Six ways to test the open step

[Lean proves](CollatzFormalReduction.md) that a counterexample forces a positive limiting density of failures. At critical widths, mergers spread failure from the anchor to a whole window. At $X=2^L$, $D=2^{\lfloor\sqrt L\rfloor}$, allowing $3L$ odd inputs suffices for the [equivalence](CollatzWindowClocks.md).

For $j\ge2$ let $h_j$ be the visiting density of $(4^j-1)/3$. The [terminal branch theorem](CollatzTerminalBranches.md) gives $h=\sum_{j\ge2}h_j$. Showing that finite partial sums approach one would suffice. A list of $O(1.9314502^R)$ selected branches carries all but $K_r r^R$ of $h$ for each $r>0.9657251$. The [joint approximation](../formal/Collatz/StrongEmpiricalTerminal.lean) allows a separate deadline and clock for each branch. Their indices depend on the orbits of low starting values.

A [parity test](CollatzParityTest.md) uses $k=1+\lfloor\log_2 X\rfloor$. The fraction of starts through $X$ with more than $5k$ odd inputs in $9k$ shortcut steps tends to $1-h$. All other starts reach 1 within $9k+70$ steps. A [single parity](CollatzHarmonicParity.md) with harmonic weights gives another equivalent test.

Two bounds on a [finite recurrence](CollatzFiniteTraces.md) at candidate odd maxima are equivalent to Collatz with a verified base. On $[2^k,2^{k+1})$, both the target count and depth in the [compressed test](../formal/Collatz/TraceCompressed.lean) are [bounded in Lean](CollatzTranslatedBarrier.md) by $O(1.9314502^k)$, which is $o(2^{(H-1/3700)k})$ for $H=H_2(\log_3 2)$. Both comparisons remain open. A [convergent excursion](../formal/Collatz/TraceCounterexample.lean) rules out a stronger square-root test even for bases as large as $2^{68}$.

A [pair test](CollatzPhases.md) runs two starts for $5k$ steps and allows the second one more. Agreement for almost every pair is equivalent to Collatz. [Separate tests](CollatzPairTests.md) detect cycles and escape. With [two deadlines](CollatzTimedPairs.md) at the Gaussian centers, a limiting intersection probability of $1/4$ is equivalent to Collatz.

At each [ternary cut](CollatzCleanRuns.md) of depth $a$, test shared labels at odd count $a+u$. [Lean proves](CollatzResidualWalk.md) there are runs of $28\,397\,374$ values of $u$ allowing only endpoints $3^u+1,3^u+2$ for every length and all $1\le a\le A$, arbitrarily far out at each fixed $A$. Arbitrary run lengths are equivalent to Collatz.

## What a local search can detect

At widths $D=\lfloor X^\lambda\rfloor$ for fixed $0<\lambda<1$, the [variance](CollatzLocalFractions.md) of the fraction reaching 1 within a window tends to
$$
                h(1-h)\frac2\pi\arcsin\sqrt{1-\lambda}.
$$
For $a=\log_2D\to\infty$ and $a=o(\sqrt x)$, if $h<1$, seeing [both outcomes](CollatzShortWindows.md) has probability of order $a/\sqrt x$. Seeing a [fraction between one quarter and three quarters](CollatzShortMoments.md) has smaller order $\sqrt{a/x}$. At width 16, [10,307 mixed patterns](CollatzPatterns.md) up to exchanging the outcomes would each occur with positive leading coefficient. Lean rules out `010010` at any position.

## First visits, descent and mergers

The [Gaussian law in Lean](CollatzGaussianClocks.md) gives the limiting probability of reaching 1 by $3x/(2d)+t\sqrt x$ ordinary steps. It is $h$ times the centered normal distribution function at $t$ with variance $(1+\alpha)^2/(4d^3)$. For critical or shorter windows the missed fraction tends to zero exactly when Collatz holds and the normalized deadline $t$ tends to $+\infty$. At subcritical widths and $t=0$, it tends to $1-h/2$. On paper, the [finite-time profile](CollatzWindowProfile.md) counts marked survivors to the left of a deadline and the [short-window gain](CollatzShortDeadlines.md) includes a term that persists even if $h=1$.

[Lean proves](CollatzTranslatedBarrier.md) that at most $KXB^{-0.0503155}$ starts through $X$ miss $[1,B]$ by $209(\lfloor\log_2X\rfloor+1)$ ordinary steps, with one constant for all $B,X\ge1$. The [paper bound](CollatzDeadline.md) improves the exponent to $0.06961$ and controls the first landing site. For large $D$ the minimum shortcut time to merge $D$ consecutive starts with equal odd counts lies between $8.63768\log_2D$ and $\lceil62\log D\rceil$ on paper. See the [stride bound](CollatzStrideBound.md), [construction](CollatzDirectedMerger.md) and [first arrivals](CollatzRotationClock.md).
