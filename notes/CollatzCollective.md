# Simultaneous covariance bounds for separated odd counts

Use [Pair conditioning](CollatzPairConditioning.md), PC §2, [Fair pairs](CollatzFairPairProof.md), FP, and the affine forms convention of [Critical law](CollatzCriticalLaw.md). The issue is controlling many small cross terms in a drift. For rows whose count gaps are macroscopic we get an **operator norm** bound with a cost determined by the count resolution and the total span. A bounded number of nearby neighbors per row is allowed.

## 1. Main estimate

On a common fresh fair binary suffix take at most $N^C$ paths with integral states and slopes a common odd number times $3^{q_i}$, with current nonnegative charges $q_i$. Let $Q_i(t)$ denote the charges after $t$ further steps, adding their odd counts. Let $\sigma_{it}\in\{-1,1\}$ be the parity signs at date $t$, starting at zero. For quadratic expressions these can instead be the predictable signs relative to the common fresh bit. Define the intercept $F_i(t)$ by
$$
       T^t n_i=3^{Q_i(t)-q_i}2^{-t}n_i+F_i(t).
$$
Each one-step update is $F\mapsto F/2$ or $F\mapsto(3F+1)/2$, so the intercept of any subword ending at $t$ is nonnegative and at most $F_i(t)$.

Consider a calendar interval $I=[u,u+n)$ in the first $N$ dates with $u\ge4R$, $n\ge H$, where $H\le R$ and $H,n$ are bounded below by positive constant multiples of $N$. These constant fractions can be arbitrarily small but fixed as $N\to\infty$. All dates and widths may be taken integral. Choose at most $m$ rows, with $m$ fixed but arbitrarily large. Each row $i$ is active up to a chosen date in the interval and then inactive. Write $a_{it}$ for this initial-segment indicator. Allow a set $G\subset I$ of observed dates omitting at most $N^{9/10}$ dates. Form the real symmetric matrix
$$
      M_{ij}=\sum_{t\in G}a_{it}a_{jt}
                         (\sigma_{it}\sigma_{jt}-\mathbf1_{i=j}).
$$
Use a graph of maximum degree at most a fixed $\Delta$ on the selected rows. At every observed date require every distinct active pair to have absolute charge difference in $[N^{1/20},R]$, and at least $H$ if the pair is a nonedge. Require the intercepts on the selected rows to be at most $N^C$ throughout $I$.

**Theorem.** For fixed $0<\epsilon<1$, the probability under fair bits that some such choices meet these requirements but have
$$
                      \|M\|_{\rm op}>\epsilon n
$$
is at most
$$
               \exp(-c_\Delta\epsilon^2 nH/R)                     \tag{1}
$$
for all sufficiently large $N$. The positive constant $c_\Delta$ depends only on $\Delta$. The onset may depend on $m,C,\epsilon$ and the minimum fractions above. All choices, including which dates to omit, may be made after observing the bits. Thus for two arbitrary real vectors $v,w$ the same event controls $|v^TMw|$ by $\epsilon n\|v\|_2\|w\|_2$.

An extension in §5 allows different active sets and vector weights on successive intervals, at a cost depending on the number of cuts. As in (1), there is no cost in the rate for the number of rows.

## 2. A short piece after a long history

Take a date $t\ge4R$ and a piece of length $l\le H/2$ starting there. Conditional on every bit before $t-2R$, impose at $t$ the following restrictions on any fixed $m'$ selected rows.

* The charges have total span at most $R$ and pairwise distances at least $H$.
* Their intercepts at $t$ are at most $B=N^C$.

On this event the **unnormalized** joint law of their next $l$ parity words is dominated by $N^{O_{m,C}(1)}$ times the product of independent uniform words. The claim is trivial with zero or one row.

To prove it, prescribe all counts $p_i$ in the preceding $2R$ steps, paying polynomially many choices. Renumber the rows in order of increasing charge at $t$ and write
$$
        0=g_1<\cdots<g_{m'}\le R
$$
for the differences from the first. At $t-2R$ row $i$ is $3^{s_i}$ times row one plus a possibly rational offset $c_i^*$, with $s_i=g_i-p_i+p_1$ possibly negative. With $F_i$ denoting the intercept over these $2R$ steps, its relation at $t$ has integer offset
$$
                    c_i=3^{p_i}2^{-2R}c_i^*+F_i-3^{g_i}F_1.
$$
The restrictions imply $0\le F_i\le B$. A specified list of future words prescribes every $c_i\bmod2^l$, by the parity bijection.

For $i=2,\ldots,m'$ in turn impose this residue on $c_i$. It confines $F_1$ to intervals of length $B3^{-g_i}$ with left endpoints spaced by $2^l3^{-g_i}$. Every surviving interval at the preceding level, starting with $[0,B]$, meets at most
$$
               1+2B3^{g_i-g_{i-1}}2^{-l}
                   \le 3B3^{g_i-g_{i-1}}2^{-l}
$$
such intervals, since $g_i-g_{i-1}\ge H$. Retain full new intervals in this upper bound. As in PC §2, the $2R$-step intercepts for row one have spacing at least $2^{-2R}$ for fixed count, and each corresponding word costs $2^{-2R}$. Since $3^{g_{m'}}\le2^{2R}$ the last intervals therefore cost at most $2B3^{-g_{m'}}$ each. Multiplying gives at most $(3B)^{m'}2^{-(m'-1)l}$. The first future word still costs $2^{-l}$ given this history since its slope on the fresh suffix is odd. This proves the domination.

## 3. Separated rows

First suppose the graph is empty. Fix the choices of rows, dates and omissions for the moment. For a unit vector $v$ set $v_{it}=v_i a_{it}$ at observed dates and zero otherwise. Under independent fair row words the variables
$$
             Y_t=\left(\sum_i v_{it}\sigma_{it}\right)^2
                               -\sum_i v_{it}^2
$$
are independent and centered and satisfy
$\mathbb E\exp(zY_t)\le\exp(C_1z^2)$ for $|z|\le c_1$ with absolute constants. Indeed the linear forms have tails bounded by $2\exp(-r^2/2)$ at level $r$ by Hoeffding. Thus $\mathbb E(Y_t^2e^{c_1|Y_t|})$ is bounded for small fixed $c_1$, giving the estimate by Taylor.

Partition $I$ into consecutive pieces of length $\lfloor H/2\rfloor$, allowing a shorter final piece. For each piece start at its first observed date, skipping empty pieces. Apply §2 to the remaining part and the rows active then. These include all subsequently active rows in that piece. Let $E_P$ denote just the restrictions at that first observed date and $Z_P$ the sum of the $Y_t$ in piece $P$. Thus conditionally on the history before its $2R$ preceding dates,
$$
       \mathbb E[\mathbf1_{E_P}e^{z Z_P}\mid\text{history}]
             \le N^{O_{m,C}(1)}\exp(C_1 z^2|P|).                 \tag{2}
$$
We can split the pieces into $d_0=O(R/H)$ classes so that the pieces including their $2R$ preceding dates are disjoint within each class. Indeed color the intervals in order of their starts, assigning a free color, since at any one date only $O(R/H)$ such expanded intervals can overlap.

Within each class multiply (2) by successive conditioning. Across classes apply Hölder with all exponents $d_0$. The number of pieces is bounded independently of $N$. Hence
$$
       \mathbb E\left[\prod_P\mathbf1_{E_P}
                           \exp\left(\frac z{d_0}\sum_P Z_P\right)\right]
        \le\exp\left(o(N)+\frac{C_1 z^2 n}{d_0}\right).
$$
Taking $z$ a sufficiently small absolute multiple of $\pm\epsilon$ gives the tail in (1) for $|v^TMv|$. A $1/4$-net of the real unit sphere of cardinality at most $9^m$ bounds the operator norm within a factor two by the quadratic forms there. The row and calendar choices together have $\exp(o(N))$ possibilities, since $m$ is fixed and one can omit only $N^{9/10}$ dates. This proves (1) for separated rows with an absolute constant.

## 4. Nearby rows

For a single pair the following estimate needs no intercept bound. Write $g_t$ for its absolute gap, $\chi_t$ for the product of the two signs and $h=\lceil N^{1/20}\rceil$. Set
$$
 Z_*=\max_{J\subseteq I}
       \left(\left|\sum_{t\in J}\chi_t\right|
                     -\#\{t\in J:g_t\notin[h,R]\}\right)
$$
using all intervals including the empty one. The argument of [Pair conditioning](CollatzPairConditioning.md), §§2–3, with the gap exclusion as in the polynomial-window application, gives
$$
           \Pr(Z_*>\epsilon n)
               \le\exp(-c\epsilon^2 n^2/(n+R)).                  \tag{3}
$$

Here are details. Extend the source by independent fair bits when needed. In $[u-4R,u+n+R)$ consider the expanded bad windows of PC (4), with $A=30$, gap $h\le r\le R$ at date $t$ and tolerance $C_A\sqrt{r\log(2+r)}+\lambda r$. Let $L_\lambda$ be the largest total length of a disjoint collection. Conditioning successively gives, for any alternative law of relative entropy $D$ as in PC §3,
$$
      \mathbb E_* L_\lambda\ll
       \min\left(n+R,\frac{D+(n+R)h^{1-A}}{\lambda^2}\right).
$$
Partition each $J$ as in PC §3, taking a single step outside the permitted gaps, otherwise a piece of length $\lfloor r/2\rfloor$, possibly cut short at the end. Every full window including its preceding dates is available. The subtraction in $Z_*$ covers single steps and the ordinary errors sum to $O((n+R)\sqrt{\log(2+h)/h})$, allowing the full last piece. The overlap bound of PC §3 for the excess is $O(\int_0^\infty L_\lambda\,d\lambda)$ simultaneously on all intervals. Thus $\mathbb E_*Z_*\ll o(N)+\sqrt{(n+R)D}$. Conditioning on the event in (3) gives the claim.

Since $n\ge H$ we have $n/(n+R)\ge H/(2R)$. On the joint active dates of a pair, a single interval with at most $N^{9/10}$ omitted dates, (3) therefore gives an entrywise bound on $M$ at the required rate. Both skipping the missing terms and compensating for excluded gaps cost at most $N^{9/10}$ each.

Use the separated-rows estimate and this entrywise bound at tolerance $\epsilon'$ simultaneously over all choices, so every independent set of vertices has its principal matrix bounded in operator norm by $\epsilon'n$, and all entries are bounded by $\epsilon'n$. This costs a failure probability at most
$\exp(-c(\epsilon')^2nH/R)$ with changed absolute $c>0$. For a fixed admissible matrix, sample vertices independently with probability $1/2$, retaining only sampled vertices with no sampled neighbors. Write $I_i$ for the retention indicator, $p_i=\mathbb E I_i\ge2^{-1-\Delta}$. For any unit $v$ estimate the quadratic form at $(I_i v_i/p_i)_i$ using the principal matrix on the retained independent set. Its mean has absolute value at most $2^{2+2\Delta}\epsilon'n$. At graph distance greater than two the indicators are independent, so the difference from $v^TMv$ uses only distances at most two. The bound on entries and $2|v_i v_j|\le v_i^2+v_j^2$ make this difference at most $C_\Delta\epsilon'n$. Taking $\epsilon'$ an appropriate multiple of $\epsilon$ proves (1).

## 5. Piecewise choices

Let $I$ be partitioned into at most $D_0 R/H$ consecutive intervals, for a fixed $D_0\ge1$. On each interval select at most $m$ rows and real vectors $v(t),w(t)$ supported on them, constant on that interval and of Euclidean norm at most one. Marks and vectors may change arbitrarily between intervals. Suppose that on each observed date the selected rows have pairwise gaps in $[H,R]$ and intercepts at most $N^C$. Then except on an event of probability at most $\exp(-c_{D_0}\epsilon^2 nH/R)$, simultaneously for all such choices,
$$
 \left|\sum_{t\in G}\sum_{i\ne j} v_i(t)w_j(t)
                                      \sigma_{it}\sigma_{jt}\right|
                               \le \epsilon n .                   \tag{4}
$$
In particular for arbitrary weights from $\{-1,0,1\}$ in the same changing supports the bound is
$$
 \left|\sum_{t\in G}\sum_{i\ne j} v_i(t)w_j(t)
                                      \sigma_{it}\sigma_{jt}\right|
                               \le \epsilon mn.                   \tag{5}
$$

Indeed cut the pieces of §3 further at the partition points. At any date there are at most $O((1+D_0)R/H)$ overlapping expanded pieces. The same proof gives the quadratic estimate for piecewise constant vectors of norm at most one, then polarization gives the bilinear estimate. To make this simultaneous, on each interval take a net of the unit ball of mesh $\epsilon/(20m)$, permissible since $m$ and the maximum number of intervals are fixed. A bilinear form at a single observed date has operator norm at most $m+1$, so this rounding uses only a fraction of the tolerance. All partitions and row choices cost $\exp(o(N))$ in a union bound.

The same result (4)–(5) holds with constants depending also on $\Delta$ when the graph of §1 is allowed separately on each interval. In particular the graph itself may change at the cuts. To justify the near terms of the thinning argument it suffices to bound
$$
        \sum_J\left|\sum_{t\in G\cap J}\chi_{ij,t}\right|
                     \le\epsilon' n                              \tag{6}
$$
with the same form of failure probability, where the pair $i,j$ may be selected separately on each partition interval $J$, with gaps in $[h,R]$ on observed dates there. Empty terms are allowed. Indeed for unit vectors the sum of the absolute products of coefficients on edges of graph distance at most two is bounded solely in terms of $\Delta$ on each interval. Use a maximizing pair on each, and for the independent-set term use (4) with the thinned lists, rescaling the vectors by a constant depending on $\Delta$.

For (6) use the greedy single-pair partition of §4 afresh on each $J$. Skipped dates and omissions cost at most $2N^{9/10}$. Use all the full forward pieces together, since these are disjoint across the intervals too. In estimating $L_\lambda$ allow any of the at most $N^{2C}$ pairs in each bad window. Increasing the fixed exponent $A$ of PC (4) to exceed $100(1+C)$ absorbs this extra cost, with absolute coefficient of $\lambda^2 r$ in the exponential unchanged. Thus the total absolute contribution from complete forward pieces satisfies the same estimate as (3). More explicitly its alternative-law expectation is at most $o(N)+C_2\sqrt{(n+R)D}$ simultaneously for the maximum over all these selections. Here the ordinary errors over the disjoint full pieces are $O(n\sqrt{\log(2+h)/h})$ up to a fixed constant depending on $A$.

There is at most one shortened final piece per interval. For a piece of actual length $l\le r/2$ starting at gap $r$, §2 for two rows at scale $H=R=r$ gives domination by $N^{O_C(1)}$ times the independent product law, imposing the prescribed gap and the intercept bound at its first date. The first date may be unobserved, but we may take a single skipped step at every unobserved date reached by the greedy partition, so each new piece starts on an observed date. A union bound over all lengths, starts, pairs and $r$ and Hoeffding give, except at cost $\exp(-c_{D_0}(\epsilon')^2 nH/R)$, a bound
$$
                \frac{\epsilon'}{4\sqrt{D_0}}\sqrt{l nH/R}
$$
on every such piece sum. The full sum on a piece suffices throughout, since removal of the unobserved terms has already been charged. By Cauchy–Schwarz over at most $D_0 R/H$ shortened pieces this costs at most $\epsilon'n/4$ altogether. This proves (6) and the stated graph extension.

## 6. The intercept cutoff under steering

The restriction on $F_i(t)$ is available at negligible probability cost under the biased steps and successful pauses of [Ordered pauses](CollatzOrderedPauses.md). More precisely, start $F_i(0)=0$, allow single steps with next-sign bias in probability at most $.01$, and allow pauses, each sampled from a fair segment of length at most $N$ with an independent proposed length, conditioned jointly on an event of probability at least $1/2$ given the past. Take pauses of minimum length at least $N^{1/5}$ and at most $N$ decisions. Then with probability tending to one all intercepts on polynomially many paths remain bounded by a fixed power of $N$, including at interior dates of pauses.

In fact the one-step square-root contraction factor is at most $.51\sqrt{3/2}+.49\sqrt{1/2}<.99$, with bounded additive cost. For a whole pause the factor is at most $2(.99)^{N^{1/5}}$ with bounded cost by comparison to the original fair draw. Thus the square-root expectation at every decision, counted only when reached, is $O(1)$ per path. The same fair comparison bounds this expectation at any specified interior date relative to a given decision, counted on the event that date lies in the pause. Markov's inequality and a polynomial union bound prove the assertion. This argument only needs that the next parity on any one path has the stated conditional bias away from pauses, which follows from the common odd-stride construction.
