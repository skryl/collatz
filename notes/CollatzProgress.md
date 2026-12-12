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

\newpage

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
