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

\newpage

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
