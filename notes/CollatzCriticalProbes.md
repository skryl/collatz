# How many starts succeed in a critical window?

[Window profile](CollatzWindowProfile.md) · [Early count range](CollatzEarlyRange.md) · [Inverse entropy](CollatzFullEntropy.md)

Use the shortcut map $T(n)=n/2$ at an even input and $(3n+1)/2$ at an odd input. Write $L$ for first visit time to 1 and $P$ for odd inputs up to that time. The ordinary clock is $L+P$. Use a common failure symbol on nonarrival. Let $h$ be the natural density of starts reaching one. We use WP for [Window profile](CollatzWindowProfile.md), ER for [Early range](CollatzEarlyRange.md), and IE for [Inverse entropy](CollatzFullEntropy.md).

For a uniform integer $n\in[1,X]$ consider $n+i$ for $0\le i<D$. Write
$$
 x=\log_2 X,\qquad w=\log_2D,\qquad w/\sqrt x\to A\in(0,\infty).
$$
The conclusions also hold for anchors uniform on $[X,2X)$. All unspecified logarithms are natural. Put
$$
 \alpha=\log_2 3,\quad d=1-\alpha/2,\quad
 \sigma_0=1/(2d^{3/2}),\quad
 u_0=1/(2d),\quad U=1/(\kappa-\alpha)
$$
where $\kappa=1.64179412\ldots$ is the inverse cost in IE, so $U=17.595838\ldots$. For $u\ge0$ define
$$
 E(u)=(1+\alpha u)H_2\!\left(\frac{u}{1+\alpha u}\right)-\alpha u,    \tag{1}
$$
where $H_2$ denotes binary entropy in bits. This is the exponent of the available multiplicity as a function of the early count.

The function is strictly concave, vanishes at $0,U$, attains its maximum one at $u_0$, and is negative for $u>U$. Indeed $(1+\alpha u)H_2(u/(1+\alpha u))$ is the entropy perspective on a line with strictly increasing ratio. Also
$$
  E(u)=1-(1+\alpha u)\left(1-H_2\!\left(\frac u{1+\alpha u}\right)\right)
      =\frac{u}{\log2}\big(h_\infty(\alpha+1/u)-\log3\big)
$$
for $u>0$, where $h_\infty(t)=t\log t-(t-1)\log(t-1)$ from IE. For $0\le z\le1$ define the nonempty closed intervals
$$
        K_z=\{u\ge0:E(u)\ge z\},\qquad I_z=A(K_z-u_0).              \tag{2}
$$
They shrink continuously from the full range to a point.

## 1. Counts, clocks and sparse probes

Take a clock $aL+bP$ with $(a,b)=(1,0),(0,1)$ or $(1,1)$. Put
$$
 c=(a+b/2)/d,\qquad \chi=a\alpha+b,\qquad
                   (k-cx)/(\chi\sqrt x)\to t\in[-\infty,\infty] .
$$
Allow $k=+\infty$ to test eventual success, always excluding nonarrivals. Let $N_X$ count starts meeting this deadline in the window. For a compact interval $I$ let
$$
 Q(I,t)=\mathbb E(1-h)^{J(I,t)}
$$
where $J(I,t)$ is the number of distinct survivors at or below $t$ at time one of coalescing Brownian motions from $I$ of variance rate $\sigma_0^2$. Use $0^0=1$. This is the WP probability with the indicated starting interval.

**Theorem 1 (multiplicities).** For every fixed $0<z<1$,
$$
                  \Pr(N_X<D^z)\longrightarrow Q(I_z,t).            \tag{3}
$$
The same limit holds with any positive threshold $D^{z+o(1)}$. For $z=0$ it holds with any threshold at least one and of size $D^{o(1)}$. More precisely the number of *distinct exact clock records*, including a single failure type, and the logarithms to base $D$ of their multiplicities have a joint limit described in §5.

**Theorem 2 (optimal deterministic probes).** Take any $1\le M\le D$ with $\log M/\log D\to\eta\in[0,1]$. For any fixed set $S\subseteq\{0,\ldots,D-1\}$ test all $n+i$ with $i\in S$ against the common deadline. Then
$$
  \min_{|S|=M}\Pr\{\text{all probes in }S\text{ miss}\}
                              \longrightarrow Q(I_{1-\eta},t).      \tag{4}
$$
A uniformly random size-$M$ subset chosen independently of $n$ achieves this limiting miss probability in probability over the draw of the subset. The offsets in (4) may depend on $X$ but must be fixed before seeing the anchor. In fact, at the optimal probe sets one can capture the exact records of every deterministic competitor up to vanishing probability of a missed record as made precise in §4. A selection depending on the observed low binary digits has different capabilities, as WP already shows for the earliest arrival.

With no deadline, $Q(I,t)=\Psi_h(|I|)$ in the notation of [Critical windows](CollatzOverview.md). Thus under $0<h<1$ the miss law is strictly worse for every $\eta<1$ than for the full window. Indeed strict enlargement of the interval has positive probability of contributing a new survivor, by nonmeeting of the old and new extreme paths. Conditional on such a realization with finitely many survivors, marking the new one a success and all old ones failures has positive probability. For any finite $t$, the inequality is strict even for $h=1$ since the left endpoint of $I_{1-\eta}$ is then strictly to the right of the full window's left endpoint, and ordered nonmeeting paths from these two points have positive probability of straddling $t$. This last argument extends to every $h>0$ by marking that new left path a success.

## 2. An inverse family at every source

We first give the uniform counting input. Let $t>\kappa$ and $\epsilon>0$. There is a fixed length $r$ such that at every ternary unit source there are at least
$$
                  \exp\{r(h_\infty(t)-\log3-\epsilon)\}            \tag{5}
$$
legal inverse gap words of length $r$ with total between $(t-\epsilon)r$ and $(t+\epsilon)r$. A legal inverse gap of cost $e$ sends $y$ to $(2^e y-1)/3$ and must stay among units at each endpoint. This argument uses the minimum over roots in IE Theorem 2. A statement about a typical root alone would not give the uniformity in (5).

Choose a finite cap $M_0\ge26$ large enough that the entropy $h_{M_0}(t)$ in IE is within $\epsilon/4$ of $h_\infty(t)$ and strictly greater than $\log3$. Indeed truncate the optimal geometric law at $M_0$ by moving the tail to $M_0$, then restore its mean by moving vanishing mass from one to two. The resulting entropies converge by the geometric tail. In particular $t$ is interior to $[a_{M_0},b_{M_0}]$ by IE Theorem 2 and continuity of the finite-cap entropy.

For clarity we recall the passage from pressure to word counts. Write
$$
        P_k(v)=\frac1k\min_y\log Z_{M_0,k}(y,v)
$$
for the normalized finite pressure with parameter $v\in\mathbb R$, so $Z$ sums $e^{vS}$ over legal words with total $S$. By IE, $P_k$ converges pointwise to $P_{M_0}$, and uniformly on every compact set by the common Lipschitz constant $M_0$. Choose $\xi>0$ so for all sufficiently large $k$, at each source the least and greatest totals divided by $k$ straddle $t$ with margin $\xi$, by the definitions of $a_{M_0},b_{M_0}$. Thus at every source
$$
       k^{-1}\log Z_{M_0,k}(y,v)-vt\ge \xi|v|
$$
and the value at zero is at most $\log M_0$. A minimizing $v=v_y$ lies in a fixed compact set. Use the law on these $k$-words proportional to their weights at $v_y$. Its expected total is $kt$ by differentiation at the minimum, and its entropy divided by $k$ is at least
$$
   \inf_v(P_{M_0}(v)-vt)-\epsilon/4
       =h_{M_0}(t)-\log3-\epsilon/4
       \ge h_\infty(t)-\log3-\epsilon/2
$$
by taking $k$ sufficiently large and using the uniform comparison at $v_y$.

Fix this $k$ and concatenate $N$ independent fresh draws using the law at the current source. The total costs and negative logarithms of conditional probabilities are bounded per block since $k,M_0,v_y$ are bounded. After subtracting their conditional means they give martingale differences. For sufficiently large $N$, uniformly over the initial source, with probability at least $1/2$ their sums before centering give total within $\epsilon Nk$ of $tNk$ and negative log probability at least $Nk(h_\infty(t)-\log3-3\epsilon/4)$. This follows from variance $O(N)$ for each centered sum. Counting these outcomes proves (5) for $r=Nk$.

### 2.1. Putting the family inside a given window

Fix $0<u<U$ and $\delta>0$. We claim that for every sufficiently large $D$ and every positive integer $n$, there are a deterministic time $L_*$ and odd count $j$, depending on $D,u,\delta$, at which at least
$$
                          D^{E(u)-\delta}                            \tag{6}
$$
members of $[n,n+D)$ have **the same state**, each with odd count $j$. They satisfy
$$
          j=uw+O_{u,\delta}(1),\qquad L_*=w+\alpha j+O_{u,\delta}(1).
$$
All iterations here continue through visits to one.

Choose $t<\alpha+1/u$ sufficiently close to that value, then $\epsilon>0$ sufficiently small, so
$$
    \kappa<t-\epsilon,\qquad t+\epsilon<\alpha+1/u,\qquad
      u(h_\infty(t)-\log3-\epsilon)>(E(u)-\delta)\log2 .
$$
Apply (5). Let $j=r\lfloor uw/r\rfloor$ and concatenate $j/r$ blocks of that length, using all the choices at each new endpoint.
For any resulting word with gap totals $s_i$ through position $i$ the real offset
$$
                          F=\sum_{i=1}^j3^{i-1}2^{-s_i}
$$
is bounded by a constant $C$ independent of $D$ and source. Indeed each completed block multiplies the remaining contribution by at most $2^{-r(t-\epsilon-\alpha)}<1$, and the within-block sum is bounded at fixed $r$.

Choose a fixed integer $v$ with $2^v>8(C+2)$ and put
$$
       L_*=\lfloor w+\alpha j\rfloor-v,\qquad
       \lambda=3^j 2^{-L_*}.
$$
Take a positive integer $y$ coprime to three within two of $\lambda(n+D/2)$. For every word from this source the total is at most $(t+\epsilon)j\le L_*$ for large $D$. Pad to $L_*$ by inverse doublings after the last inverse odd move. The resulting integer is
$$
                         n'=\lambda^{-1}(y-F).
$$
All inverse moves give positive integers. The inverse odd move of cost $e$ first doubles $e-1$ times and then takes the odd predecessor $(2^e y-1)/3$, which is positive and odd whenever legal. The formula follows by composition. Because $\lambda D\ge 2^v$, every $n'$ is within $D/8$ of $n+D/2$. All are distinct, since the word can be recovered from the reversed parity sequence of the first $L_*$ steps, reading $e-1$ zeros then a one successively $j$ times and ignoring the remaining zeros. The number of such starts is at least
$$
         \exp\{j(h_\infty(t)-\log3-\epsilon)\}\ge D^{E(u)-\delta}
$$
for large $D$. This proves (6). It only asserts common state and equal accumulated costs through the specified time. The common state need not reach one.

## 3. The multiplicity spectrum on the initial digits

Let $m=\lceil44\log D\rceil$, let $q_i$ count odd inputs through time $m$ at $n+i$ and put
$$
                u_i=u_0+\frac{q_i-m/2}{dw}.
$$
Thus WP (7)'s starting position is $(w/\sqrt x)(u_i-u_0)$. Group offsets into classes of equal state and equal $q_i$ at time $m$. The grouping depends only on $n\bmod 2^m$, since raising $n$ by $2^m$ adds $3^{q_i}$ to that state. In the following statements use a uniform binary prefix, equivalent to either sampling convention up to total variation $O(2^m/X)=o(1)$.

### 3.1. Upper bounds

Stop each path at its first time $r$ with $r-\alpha q_i(r)\ge w$, writing $j=q_i(r)$ at this crossing. With probability $1-o(1)$ every path stops by $m$. This is the binomial bound of ER §2, unchanged for general $D$ by enlarging to $2^{\lceil w\rceil}$ and changing $m$ by a bounded amount relative to that dyadic width. Here $r=\lceil w+\alpha j\rceil$ because the final step was even. At the stop the intercept is in $[0,r/2]$ by the record slope property, so the states at a fixed $r$ have at most $O(1+r)$ possible values, since the linear term spans at most one. There are $O(1+m^2)$ classes at date $m$ as well.

Uniformly over all the stopped paths,
$$
                       u_i=j/w+o_{\Pr}(1).                          \tag{7}
$$
Indeed for each possible $r$ condition just on the $r$ low bits. The equivalence into equal states for paths stopping at $r$ is determined by these bits since $j$ is fixed by $r$. Each of the $O(1+r)$ representatives then has independent fair parities along its own next $m-r$ steps, by its odd stride $3^j$ in the fresh suffix. A union bound over representatives and dates using the binomial tail gives $q_i=j+(m-r)/2+o_{\Pr}(w)$ uniformly, as claimed.

For a deterministic list $S$ of $D^{\eta+o(1)}$ offsets the expected number in $S$ stopping at $j$ by $m$ is at most
$$
      |S|\,2^{-r}\binom rj\le D^{E(j/w)-1+\eta+o(1)}.              \tag{8}
$$
This uses the upper entropy bound for the binomial coefficient and $r=w+\alpha j+O(1)$, uniformly since $j=O(w)$. Consequently all $u_i$ of this list belong to an $o_{\Pr}(1)$ neighborhood of $K_{1-\eta}$. Indeed away from any fixed neighborhood the exponent in (8) has a fixed negative upper bound, and there are $O(m)$ possible counts. Use (7). This is uniform over deterministic lists of a given size, without a simultaneous assertion for all lists on the same prefix.

Let $S_z^*$ be the union of all classes at date $m$ of size at least $D^z$, $0\le z<1$. Then with probability tending to one all its points $u_i$ are in any prescribed neighborhood of $K_z$. To see this, use (8) for the full window, $\eta=1$. Outside a fixed smaller neighborhood of $K_z$ the expected total number of stopped members is at most $D^{z-\xi}$ for some $\xi>0$. By (7), any offending class would supply at least $D^z$ such members except for an event of vanishing probability. Use Markov's inequality.

### 3.2. Lower bounds

In fact, in Hausdorff distance in probability,
$$
                      \{u_i:i\in S_z^*\}\longrightarrow K_z
                                 \qquad(0\le z<1).                  \tag{9}
$$
In particular the sets are nonempty with probability tending to one. For a fixed point $0<u<U$ with $E(u)>z$, use (6) with $E(u)-\delta>z$. The date $L_*$ is smaller than $m$ eventually since $1+\alpha U<44\log2$ by IE. At date $L_*$ take the first qualifying class in order of its least offset, with odd count $j$ and size as in (6). The $L_*$ low bits determine the selection. Among offsets with count $j$, equality of the resulting states depends only on those bits. Its existence for every lift was supplied by (6).

From that date on, all selected members remain in a single class. Their common added count is binomial $(m-L_*,1/2)$ since the source state has odd stride $3^j$ in the remaining suffix. Thus
$$
         q_i-m/2=j-L_*/2+o_{\Pr}(w)
                  =dj-w/2+o_{\Pr}(w),
$$
giving $u_i\to u$ in probability. A finite net of such interior points approximates all of $K_z$, proving (9) by the preceding upper bound. The selection on the low bits is important here. The original inverse construction used the full anchor to certify existence, so its particular choice of source would not itself justify fresh fair bits.

## 4. Applying the profile

For a selection $S$, let $\mathcal R(S)$ denote the set of its exact records as in WP §7, consisting of the successful clock triples and at most one failure symbol. Membership depends on equality of actual integer clocks, before normalizing any of them. Outside probability $o(1)$ the first $m$ steps of all starts precede any visit to one, since we may discard $n\le2^m$. Thus every class at date $m$ gives exactly one record.

By WP (8), (9) here and the continuity there, the miss probability on $S_z^*$ tends to $Q(I_z,t)$. If this selection has a success by the deadline then $N_X\ge D^z$. Conversely for fixed $0<z'<z<1$, if $N_X\ge D^z$ then $S_{z'}^*$ has a success by the deadline except with probability $o(1)$, since the number of classes is $O(1+m^2)=D^{o(1)}$ with high probability. Squeezing between the two miss probabilities and sending $z'\uparrow z$ proves (3). Allowing $D^{z+o(1)}$ costs another application of continuity. At $z=0$ use the full miss law for the lower bound and let $z\downarrow0$ for the upper bound.

### 4.1. Deterministic placement

For any deterministic list $S$ of the size in Theorem 2, §3.1 places all its WP starting locations in a shrinking neighborhood in probability of $I_{1-\eta}$. Therefore the liminf of its miss probability is at least $Q(I_{1-\eta},t)$. Indeed use WP (8) and monotonicity under inclusion, first enlarging that interval by any fixed amount on each side, then letting the enlargement shrink. This works along arbitrary choices of a minimizing sequence.

To obtain equality assume first $\eta>0$ and sample a uniform $M$-element subset independently of the anchor. At any fixed $u$ with $E(u)>1-\eta$ choose $\delta>0$ leaving this a strict inequality with $E(u)-\delta$. Section 3.2 produces a class near $u$ with size at least $D^{E(u)-\delta}$ except on a vanishing prefix event. Given this prefix the probability of missing the class in our sample is at most
$$
                 \exp\{-M D^{E(u)-\delta-1}\}=o(1).
$$
Thus the whole set of starting locations in WP (7) tends in Hausdorff probability to $I_{1-\eta}$ by a finite net and the deterministic upper bound averaged over the subset. For $\eta=0$ this convergence already holds for every deterministic choice because the interval is a singleton.

Use WP (8) to conclude (4). In fact the conditional miss probability given the random set converges in $L^1$ over the choice of set to $Q(I_{1-\eta},t)$. Indeed WP is uniform after conditioning on a fixed choice of offsets, and the Brownian miss probabilities converge in mean over prefixes and sets. One can also choose deterministic sets $S_X$ along which the Hausdorff convergence holds in probability over anchors. For instance minimize the expected truncated Hausdorff distance to $I_{1-\eta}$ over size-$M$ sets. The same sets work for all clocks and thresholds.

By WP (16) this choice satisfies the stronger assertion
$$
 \sup_{S:\,|S|\le M}
       \Pr\{\mathcal R(S)\not\subseteq \mathcal R(S_X)\}\to0 ,       \tag{10}
$$
where the supremum is over deterministic sets. Indeed enlarge any competitor to size $M$ and use §3.1 and the Hausdorff approximation to pair its locations to points of the chosen set. In particular when $\eta=1$ we may compare even with the full size-$D$ set directly, since then both sets approximate the full interval. Thus $D^{1-o(1)}$ probes suffice to recover the exact record set with probability tending to one, even for a vanishing probe fraction. Conversely no smaller fixed exponent can achieve this, by the strict gap for a finite deadline in §1.

## 5. Joint multiplicities of the exact records

Here is a joint version of Theorem 1. On the discrete side keep one entry per distinct successful triple of integer clocks $(L,P,L+P)$, sorted by $P$ and then $L$. Give it marks
$$
        \left(\frac{L-x/d}{\sqrt x},\quad
        \frac{P-x/(2d)}{\sqrt x},\quad
        \frac{L+P-3x/(2d)}{\sqrt x},\quad
        \log_D(\text{number of its occurrences})\right).
$$
If a failure occurs, keep one separate failure entry marked just with its log multiplicity. Use the disjoint union topology for these finite lists with integer length and presence of a failure entry discrete.

For the limit start the WP coalescing motions from the full interval $I_0$. Each distinct survivor at position $v$ at time one is marked successful independently with probability $h$. Give it weight
$$
     b(v)=\sup\left\{ E(u): 0\le u\le U,\
                 \text{the path from } A(u-u_0)
                        \text{ ends at }v \right\}.                 \tag{11}
$$
Keep successful entries in increasing order of $v$, with marks
$$
                         (\alpha v,v,(1+\alpha)v,b(v)).
$$
Use one failure entry, if needed, marked with the maximum weight among unsuccessful survivors. One may use the right-continuous version of the time-one map on the whole line from a countable dense starting set and include the deterministic endpoints. There are finitely many survivors over $I_0$ almost surely by the adjacent reflection bound in WP §4.2. The map is locally constant at each specified deterministic point almost surely, also by reflection, and is nondecreasing.

**Theorem 3.** The discrete list converges in distribution to this marked list.

To prove it fix an integer $J>1$ and use the nested selections $S_{k/J}^*$ for $0\le k<J$. First mark each record by the highest level $k/J$ where it occurs instead of its log multiplicity. Do the same in the motion system, using the survivor sets from the nested starting intervals $I_{k/J}$. We claim convergence of these discretized lists, retaining the real clock marks as above.

Indeed partition the common bounded range of WP starting locations into intervals of length at most $\xi$, with all the deterministic endpoints of the finitely many $I_{k/J}$ in cell interiors. In every occupied cell at each level retain the two extreme locations, using a single representative at a duplicate point. By (9), at fixed mesh the occupied cells at each level agree with those in the motion experiment with probability tending to one. Their extreme locations converge in probability to the corresponding deterministic extremes, using the closure on each cell.

At all levels together this gives a bounded list at fixed mesh. Apply the finite-list comparison of WP §4.1, including the equality partition and ordering of the exact successful pairs and the failure flags. It applies to the union since all choices depend only on the prefix and repeated starting locations are permitted. The real clock marks follow from WP (10). The resulting marked lists for these representatives therefore converge, keeping track of the highest level of each exact record. Empty selections on exceptional prefixes may be ignored.

For the discrete lists the probability a retained set omits any exact record from its level is $O_J(\xi^2)+o(1)$ by the two-extreme approximation of WP §§3–4. The same argument works in the Brownian model because a missed survivor needs at least three distinct survivors within a cell, and the same reflection estimate of WP §3 for finite grids passes to the continuum by the monotone version and deterministic endpoint property. Thus letting $\xi\downarrow0$ proves the claim for fixed $J$.

The highest level of a discrete record differs from its log multiplicity by at most
$$
                     1/J+\log_D\big(O(1+m^2)\big)
$$
outside a vanishing event, since the largest contributing class and the sum of all its contributing classes differ by a factor of at most their number. In the motion system the error is at most $1/J$ by (11) and continuity of $E$, even if a supremum is not attained. Letting $J\to\infty$ now proves Theorem 3, since the lengths are tight by the comparison already at level zero.

In the limit there is almost surely exactly one entry of weight one, determined by the path from zero. All other weights, when present, are strictly between zero and one because clusters meeting $I_0$ contain starting points from its interior, and a neighborhood of zero belongs to just one cluster. Thus a critical window with a successful start generally has a positive-power supply of starts with that exact record. This statement need not imply positive relative frequency. It also does not determine $h$ or exclude a missed interval.
