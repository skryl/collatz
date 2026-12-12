# Quantitative control of two parity streams under conditioning

We sharpen [Sparse mergers](CollatzSparseMergers.md), SM §§7,9. Use the shortcut map and the notation of [Fair pairs](CollatzFairPairProof.md), FP §1. Start with two affine integer forms on a common source of $N$ binary bits, with odd strides $s,3^{g_0}s$, $g_0\ge0$, and initial relation $Y=3^{g_0}X+c_0$. Charge the second form $g_0$ additional odd inputs. Stop when the counts including those charges and the states agree simultaneously, at time $\tau$. Write $G_t$ for second count minus first at time $t$ and $\chi_t$ for the product of the two parity signs at that time.

**Theorem.** Use any probability $Q$ on the source bits. Let $D$ be its relative entropy in nats against the uniform law $P$, $w=\sqrt{(1+D)/N}$ and $U_0=|c_0|/3^{g_0}$. Then
$$
 \mathbb E_Q\max_{I\subset [0,N)}
       \left|\sum_{t\in I,\ t<\tau}\chi_t\right|
       \ll g_0+\log(2+U_0)+N\sqrt{w\log(2+1/w)},                 \tag{1}
$$
where $I$ ranges over intervals. Consequently for $0<\eta\le1$ and $g_0+\log(2+U_0)\le c\eta N$,
$$
 P\left(\max_I \left|\sum_{t\in I,\ t<\tau}\chi_t\right|
                   \ge\eta N\right)
       \le C\exp\left(-\frac{c\eta^4N}{\log^2(2/\eta)}\right)       \tag{2}
$$
for absolute $c,C>0$. Both results allow replacing $\chi_t$ by any bounded function of the next $l$ parity bits of each path centered for independent fair words, omitting $t>N-l$, with constants depending only on fixed $l$ and the bound. In particular one may take the maximum over any prescribed finite collection of pairs in (2) by multiplying its right side by the number of pairs.

To see (2), condition on the displayed event, giving $D$ equal to minus the logarithm of its probability. Then (1) forces $w\gg\eta^2/\log(2/\eta)$. We prove (1) for small $w$ since the remaining range is immediate.

## 1. Occupation estimates

Write $\beta_t$ for the conditional mean under $Q$ of the next source sign given the bits before $t$. The entropy chain rule gives $\mathbb E_Q\sum\beta_t^2\le2D$, hence $\mathbb E_Q\sum|\beta_t|\ll wN$. At a moving step the increment of $G$ is a sign times that next sign, with the choice of factor and whether to move both predictable. Therefore
$$
 \mathbb E_Q\max_{t\le N}|G_t-g_0|\ll wN
$$
by the martingale maximal inequality. The expected number of moves from any one value $i$ of $G$ is $O(wN)$, by telescoping $|G_t-i|$. Its fair conditional increment is one on a move from $i$ and zero otherwise, and the drift changes by at most $|\beta_t|$.

For $r\ge1$, the expected number of steps at $|G|=r$ is
$O(wN(1+\nu_2(r)))$. Indeed orient the count gap upwards. In the upper valuation region of FP §1 a step leaves that region with probability at least $(1-|\beta_t|)/2$. The number of departures is bounded by the number of moving steps from the level plus one, since thereafter the offset valuation decreases strictly until a move. The lower region costs at most $2+\nu_2(r)$ steps per visit. This proves the estimate even with a final unfinished visit.

For ties, let $Z=\log(1+\sqrt{|z|})$ with normalized offset $z$ as in FP. It has absolutely bounded increments by the transition table, and strictly negative fair drift for $Z$ larger than an absolute constant, by the square-root contraction and Jensen's inequality. With $H=\lceil w^{-1/2}\rceil$, apply
$V(Z)=\int_0^Z\min(t/H,1)\,dt$. The conditional drift is at most
$$
                -c\mathbf1_{Z\ge H}+C/H+C|\beta_t|
$$
by Taylor with derivative of Lipschitz constant $1/H$. Thus the expected number of steps with $Z\ge H$ is $O(Z_0+N/H+wN)$. During a tie before absorption, once $Z<H$ at most $O(H)$ further steps are possible in that tie, since the nonzero offset valuation drops by one on each hold. The move count from level zero bounds the number of ties up to one. Hence the expected time before absorption with $|G|<H$ is $O(Z_0+N\sqrt w)$, including nonzero levels by summing the preceding estimate. Also
$$
 \mathbb E_Q\sum_{t<N:\, |G_t|\ge H}
          \sqrt{\frac{\log(2+|G_t|)}{|G_t|}}
                 \ll N\sqrt{w\log(2+1/w)} .                    \tag{3}
$$
Indeed use dyadic blocks up to $1/w$ and $\sum_{r\le R}(1+\nu_2(r))\le2R$, then the trivial bound on the larger levels.

## 2. A fair bound on a fixed window

Take $r\ge H$, $b=\lfloor r/2\rfloor$, $4r\le t\le N-b$. For fixed $A\ge7$ and $\lambda>0$, call $[t-4r,t+b)$ bad if $|G_t|=r$ and the maximum absolute sum on any subinterval of $[t,t+b)$ exceeds
$$
                   C_A\sqrt{r\log(2+r)}+\lambda r .
$$
For length-$l$ tests use only words wholly within the forward piece. We claim that under $P$, conditional on the bits strictly before $t-4r$, the probability of badness is
$$
                       \ll_A r^{-A}e^{-c\lambda^2r}.             \tag{4}
$$

Use the lattice estimate of SM §9.1 with the gap prescribed at $t$. For either sign orient by the counts at $t$, without assuming this orientation at $t-4r$. Write $q_i,F_i$ for the odd counts and affine intercepts over the $4r$ preceding steps. The two initial forms on the remaining bits have slope ratio $3^s$ for a possibly negative integer $s$ and offset $c_*$ possibly rational. Each marginal word is fair. Outside probability $O(B^{-1/2})$, $0\le F_i\le B$, by the square-root moment bound. At fixed counts with $s+q_2-q_1=r$, the new offset
$$
                c=3^{q_2}2^{-4r}c_*+F_2-3^r F_1
$$
is an integer lying in an interval of length $O(B3^r)$. Each fixed $c$ restricts $F_1$ to length $B3^{-r}$. At fixed count its distinct word values have spacing at least $2^{-4r}$ by binary peeling of the numerator. Thus prescribing $c\bmod 2^b$ costs $O(B^2 2^{-b})$ on the restrictions and fixed counts, since $2^{4r}\ge3^r\ge2^b$. A prescribed pair of next parity words determines this residue. The first next word still costs $2^{-b}$ given the entire past. Summing counts and signs gives mass at most $Cr^2 B^2 2^{-2b}$ per pair on the restrictions.

For independent fair words use Hoeffding's inequality and a union bound over the intervals. For fixed $l$ first split the terms by their dates modulo $l$. Take $B=(2+r)^{2A+4}\exp(c'\lambda^2r)$ with $c'>0$ small enough and $C_A$ sufficiently large. Both the exceptional cost and the product-law bound after multiplying by $Cr^2B^2$ give (4).

## 3. Charging overlapping windows

Let $L_\lambda$ be the largest total length of a disjoint collection of bad intervals, including their preceding $4r$ steps. Under $P$ the bound (4) multiplies on every fixed disjoint collection by successive conditioning. Hence
$$
 \mathbb E_P \exp(c_1\lambda^2 L_\lambda)
       \le \left(1+C_A\sum_{r\ge H}r^{-A}\right)^N .
$$
Indeed sum over all disjoint collections including the empty one, absorb the exponential in (4) with $5c_1<c$, then drop disjointness and at each date omit it or choose one $r$. The entropy inequality now gives
$$
 \mathbb E_Q L_\lambda
     \ll \min(N,(D+NH^{1-A})/\lambda^2)\ll N\min(1,w^2/\lambda^2).
$$

Partition the actual dates before $\tau$ from left to right. At date $t$ let $r=|G_t|$. Use a single step if $r<H$, $t<4r$ or $t+\lfloor r/2\rfloor>N$. These steps cost in expectation $O(Z_0+N\sqrt w+g_0)$ by §1, since the two boundary conditions use only the first or last $4\max|G|+1$ dates. Otherwise take the entire forward piece of length $b$. The absolute gap throughout it is comparable to $r$ by unit increments, so fusion does not occur on it. Charge the ordinary error $C_A\sqrt{r\log(2+r)}$ to (3). This also covers the $O_l(1)$ possible end terms of longer tests.

The remaining excess on each piece is bounded by the integral over $\lambda>0$ of $r$ times its indicator of badness. For each $\lambda$, the forward pieces are disjoint. Their expanded bad intervals may overlap. Greedily retaining disjoint expanded bad intervals in decreasing length covers their union by triple enlargements of the retained intervals. Thus the sum of $r$ over bad forward pieces is $O(L_\lambda)$. Integration costs $O(wN)$ in expectation. The use of subinterval maxima permits any outer interval in (1), completing the proof.
