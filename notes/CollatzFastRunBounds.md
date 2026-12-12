# Consecutive Collatz starts with near-minimal first-arrival times in every large interval

For the ordinary map $C$, an even step halves its input and an odd step sends $n$ to $3n+1$. Let $\tau(n)$ denote the first time the orbit reaches 1, with value infinity if it never does. Every finite $\tau(n)$ is at least $\log_2 n$. Below, $\alpha=\log_2 3$ and unmarked logarithms are natural.

## The result

There are absolute constants $b,c,\kappa,A>0$ with the following property. Let $K$ be sufficiently large and let $X\ge2^{3K}$. Write $q=q(K)$ for the largest continued-fraction denominator of $\alpha$ at most $\kappa K$. The interval
$$
                      (X,\ X+AX/q]
$$
contains at least $2^{cK}$ **pairwise disjoint runs**, each consisting of $\lfloor\exp(b\sqrt K)\rfloor$ consecutive integers. The runs can be selected so that **all their members, across all selected runs, first reach 1 at one common ordinary Collatz time** at most $\log_2 X+K$.

* **Every sufficiently large budget.** With $\rho=1/4.116201$, the interval can have length $O(X/K^\rho)$, where $\rho\approx0.24294$. This version uses the 2018 two-logarithm estimate. Chudnovsky’s 2026 preprint gives $O_a(X/K^a)$ for each fixed $0<a<1/2$. [Bondareva, Luchin and Salikhov, Theorem 1](https://www.chebsbornik.ru/jour/article/download/422/362) · [Chudnovsky, Theorem 11.1](https://arxiv.org/abs/2610.28079)
* **Infinitely many budgets.** The length is $O(X/K)$ uniformly for **all** $X\ge2^{3K}$ at those budgets. For each convergent denominator $q_0$ take $K=\lceil q_0/\kappa\rceil$. Then $q(K)\ge q_0\asymp K$. This conclusion needs no irrationality-measure estimate.
* For any fixed $0<\delta\le1/3$, take $K=\delta\log_2 X$. Every interval of length $O_\delta(X/(\log X)^\rho)$ then contains at least $X^{c_\delta}$ disjoint runs of length $\lfloor\exp(b_\delta\sqrt{\log X})\rfloor$, each with a common first arrival by $(1+\delta)\log_2 X$. The constants $c_\delta,b_\delta$ are positive. Taking $K=o(\log X)$ instead makes the allowed excess time sublinear while the guaranteed run length still grows.

Jivatmanx's December 3 manuscript already proves the sharp synchronization bound and produces positive proportions of runs reaching a fixed target together in every interval of length $X/(\log X)^{1/10}$. The common first-arrival time is unrestricted there. A separate result prescribes a target and a clock and leaves the location free. Here the interval is prescribed, the clock is measured above the minimum possible time, and the count is an absolute lower bound. The earlier positive-proportion conclusion and the present fast-run conclusion have different strengths. [Sharp fusion and local target blocks, pp. 1 and 5](https://github.com/Jivatmanx/open-math-agents/blob/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf) · [Prescribed target and clock](https://github.com/Jivatmanx/open-math-agents/blob/a76eaf13a310a8f18033623894d298d770d085d6/first-hit-blocks/CollatzFirstHitBlocks.pdf)

## 1. A binary residue producing a common trajectory

Write $T$ for the shortcut map, which includes the first halving in an odd step. Jivatmanx's bound is $C(1+\log d)/\sqrt{t+1}$ for failure of simultaneous balanced fusion of $d$ consecutive starts at shortcut time $t$. Taking $t\le C_0(1+\log d)^2$ with a sufficiently large absolute $C_0$ gives positive probability of fusion. Thus there is $0\le r<2^t$ where all starts $r+i$, $0\le i<d$, have the same endpoint $c_0$ and the same odd count $s\le t$. The parity-word affine formula gives
$$
      T^t(r+2^t k+i)=c_0+3^s k\qquad(k\ge0,\ 0\le i<d).
$$
The formula also holds at an offset crossing a binary-period boundary. Write $M=3^s$. For the anchor's parity word $2^t c_0=M(r+E)$ with $0\le E<2^t$. Indeed $E$ is the sum over odd-input positions $0\le j<t$ of $2^j/3^{o_{j+1}}$, where the positive prefix counts $o_{j+1}$ at these positions are distinct. [Sharp fusion theorem and binary transport](https://github.com/Jivatmanx/open-math-agents/blob/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf)

For a prescribed $X$, the target height for the common endpoint is
$$
       x'=c_0+\frac{M}{2^t}(X-r)=\frac{M}{2^t}(X+E).
$$
It suffices to find many $m>x'$ close to $x'$, congruent to $c_0\bmod M$, with a controlled path to 1. Each gives starting anchor $r+2^t(m-c_0)/M$.

## 2. Transferring an observed fast fraction to one odd residue

Suppose $I\subset[Y,2Y)$ has length $H$, and a fraction at least $\delta>0$ of its starts reach 1 by a common absolute ordinary deadline $F$. Let $P$ be odd, with $P\le Y^\eta$ for a sufficiently small $\eta>0$. We use $H\asymp Y/q$, $q=O(\log Y)$, with fixed positive comparison constants. Every residue class modulo $P$ then has a fast fraction at least $\delta/2$, for sufficiently large $Y$.

To prove this, translate a class in $I$ onto another class by a shift $0\le e<P$. This changes at most two class members at the interval boundaries. Set $v=\lfloor\frac12\log_2(H/P)\rfloor$. Leen's scalar estimate bounds the fraction of binary residues modulo $2^v$ on which $n,n+e$ fail to merge with equal counts by
$$
             C\sqrt{\frac{1+\log(1+e)}{v}}.
$$
On a successful residue the paths stay above 1 up to their common endpoint because each shortcut step decreases a positive integer by at most a factor of two. The odd counts agree, so the ordinary clocks to this endpoint also agree. The two indicators of a first visit by $F$ are identical. Each starting class has odd stride $P$ and visits all binary residues once in each full period. The exceptional fraction on that class is at most $1+O(P2^v/H)$ times the Haar bound. Thus the two fast proportions differ by at most $O(\sqrt{\eta})+o(1)$, including endpoints, uniformly for $P\le Y^\eta$. Average over the second class and choose $\eta$ small relative to $\delta$. This lemma requires the fast mass only in the interval where it is used. [Leen, uniform pair tail and exact binary cylinders](https://doi.org/10.5281/zenodo.23268751)

## 3. Choosing the fast seeds and the inverse path

Fix a sufficiently small $\gamma>0$ and let $Y_0=2^{\gamma K}$. Mazur's fast-start estimate gives constants $\delta_0,A_0>0$ such that at least $\delta_0Y_0$ starts through $Y_0$ reach 1 in at most $A_0\log_2 Y_0$ ordinary steps. Choose a fixed integer $l$ with $2^{-l}<\delta_0/2$. By dividing $[2^{-l}Y_0,Y_0)$ into its $l$ dyadic octaves, some $[Y,2Y)$, with $Y\asymp Y_0$, has a positive fraction of fast starts. Use the common deadline $F=A_0\log_2 Y_0$ on this octave. [Mazur, positive density of logarithmic first-arrival times, Theorem 1.1](https://proofatlas.ai/formalizations/positive-density-log-time-collatz/)

Choose $d=\lfloor\exp(b\sqrt K)\rfloor$ in Section 1. Thus $t\le C_0(1+\log d)^2$. Consider the $q$ phases, for $0\le j<q$,
$$
       \theta_j=\{\log_2(x'/Y)+j\alpha\}.
$$
Each is within $1/q$ of a different point on a translated equally spaced $q$-grid, by the convergent inequality. Their largest circular gap is at most $3/q$. The arcs $[\theta_j+2/q,\theta_j+10/q]$ modulo 1 cover the circle for large $q$. Use the seed coordinate $\log_2(u/Y)$. The arcs split into at most $2q$ ordinary pieces in $[0,1)$. Every fast seed of the octave is covered. Some piece therefore contains at least $c_1Y/q$ fast seeds. Its integer interval $I$ has length at most $C_1Y/q$ and at least $c_1Y/q-O(1)$. It has a fixed positive fast fraction. This counts the seeds themselves and includes arcs that wrap at zero.

For this piece there exist a single index $j<q$ and a single integer $R$ such that every $u\in I$ has
$$
 \log_2 u=\log_2 x'-j\log_2(4/3)-R+\xi,\qquad 2/q\le\xi\le10/q .
$$
Here $\log_2(4/3)=2-\alpha$. The octave is exponentially smaller than $x'$, and $j\le\kappa K$, so $R\ge K$ for all sufficiently large $K$ when the constants are chosen as below. Rounding the endpoints of $I$ only restricts the included integers.

To build a visitor at height $x'$, take a seed of the form $u=1+3^j z$. Then
$$
         w_i=1+4^i 3^{j-i}z,\qquad 0\le i\le j,
$$
satisfies $w_0=u$ and $3w_i+1=4w_{i-1}$ for every $i\ge1$. Each $w_i$ with $i\ge1$ is odd, and exactly three ordinary steps take it to $w_{i-1}$. We want $m=2^R w_j$ congruent to $c_0\bmod M$. Choose
$$
        4^j z\equiv 2^{-R}c_0-1\pmod M .
$$
The choice of $u$ is now **one residue modulo $P=3^jM$**. It imposes the whole inverse path and the merger congruence simultaneously.

Here is the order in which the constants are chosen. First take $\gamma$ small enough that $A_0\gamma<1/4$. The fast fraction guaranteed on the chosen arc has a fixed positive lower bound determined by the octave fraction and the arc length constants. Take $\eta$ from Section 2 for that bound. Then take $\kappa,b>0$ small enough that for large $K$,
$$
  3^{j+s}\le Y^\eta,\qquad t<K/4,\qquad (1+\alpha)(j+s)<K/3
  \qquad(0\le j<q).
$$
These choices work because $\log_2 Y=\gamma K+O(1)$, $j\le\kappa K$ and $s\le t\le C_0(1+\log d)^2$. They also ensure $R\ge K$ from its displayed formula, $x'\ge X2^{-t}$ and $X\ge2^{3K}$.

Section 2 now supplies at least $c_2 H/P\gg Y^{1-\eta}/q\ge2^{cK}$ fast seeds in the required residue, with some absolute $c>0$. For each, $z>0$ since $u\asymp Y$. We have
$$
 w_j=(4/3)^j u\left(1-\frac{1-(3/4)^j}{u}\right).
$$
The logarithm of the factor in parentheses is $O(1/Y)$, smaller in magnitude than $1/q$ for all large $K$. The deliberate positive shift of each phase interval makes $x'<m\le x'(1+C_2/q)$. For $j=0$ the correction is zero and the same conclusions hold.

## 4. Location, number of runs, and first-arrival time

Write $n_0=r+2^t(m-c_0)/M$. Then
$$
       0<n_0-X=\frac{2^t}{M}(m-x')=O((X+E)/q)=O(X/q).
$$
We have $d=o(X/q)$, so all $d$ integers fit in the claimed interval after enlarging its constant. Distinct seeds in the selected residue differ by at least $3^j M$. Consequently distinct starting anchors differ by at least $2^{t+R}4^j>d$. This proves disjointness.

All members stay above 1 during the merger prefix because $X/2^t>1$. They reach $m$ at the same ordinary time $t+s$. The next $R$ halvings and $j$ inverse-path segments stay above 1 until the common seed $u>1$. Thus their common first-arrival time is exactly $t+s+R+3j+\tau(u)$. Substituting the formula for $R$ and the formula for $x'$ gives
$$
 \begin{aligned}
 t+s+R+3j+\tau(u)
 &=\log_2(X+E)+(1+\alpha)(s+j)-\log_2 u+\xi+\tau(u)\\
 &\le\log_2 X+K .
 \end{aligned}
$$
The last inequality uses $E<2^t$, $\tau(u)\le A_0\log_2 Y_0$, and the fixed margins in the constants. The selected seeds are all subject to the same $j,R,t,s$ and to an integer seed deadline $F=O(K)$. Pigeonholing their exact first-hit times therefore leaves at least $2^{cK}/(1+F)$ runs with one common first arrival across the entire selection. Decreasing $c>0$ absorbs this factor and finishes the proof.

If $\|m\alpha\|\gg m^{-\nu}$, the next convergent denominator after $q$ is $O(q^\nu)$. That denominator exceeds $\kappa K$, so $q(K)\gg K^{1/\nu}$. The 2018 bound takes $\nu=4.116201$. Chudnovsky's preprint permits each fixed $\nu>2$.

## What remains open

The search interval $O(X/q(K))$ is much wider than the additive windows of width $\exp(o(\sqrt{\log X}))$ in which almost all starts synchronize. Finding a convergent member in almost every window at that smaller scale would give density one for convergence. Mazur's positive-density counterexample criterion would then give the full Collatz conjecture. The fast runs located here leave that coverage step open. [Mazur, Corollary 1.2](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf)

This is a research proof using the cited Collatz preprints. It does not require the local Gaussian-clock argument. Lean verifies the inverse family, its ordinary and shortcut step counts, and absence of any earlier hit on that segment. The density, averaging, and assembly of the full existence theorem are paper proofs. [Lean inverse-path certificate](../formal/CollatzClockLift.lean) [Additional estimates](CollatzTimedRuns.md) · [Exact fixed-budget gap verifier](../checks/verify_extended_odd_gaps.py)
