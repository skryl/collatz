# Uniform local fractions across a band of widths

Use [Moderate probes](CollatzModerateProbes.md), MP, [Window profile](CollatzWindowProfile.md), WP, and [Critical sets](CollatzCriticalSets.md), CS. Keep the notation of MP. In particular $T$ is the shortcut map, $x=\log_2 X$ and $n$ is uniform in $[1,X]$ or $[X,2X)$. A record consists of the exact first visit time $L$ to 1 and odd count $P$ to that visit, or a single failure symbol $\dagger$. The ordinary first visit time is $L+P$.

Fix any $A\ge0$ and two real functions $w_-,w_+$ with
$$
      \sqrt x=o(w_-),\qquad w_-\le w_+,\qquad w_+=o(x).
$$
For each $w\in[w_-,w_+]$ take **every** interval $I$ of consecutive integers inside $[-2^w,2^w]$ with $|I|\ge 2^w/x^A$. Use the empirical distribution of the records of $n+i$ for $i\in I$. Nonpositive inputs may be discarded by omitting anchors $n\le 2^{w_+}+1$, at vanishing cost. For an event $E$ on records put
$$
    F_I(E)=|I|^{-1}\#\{i\in I:\text{record of } n+i\in E\},\qquad
    V_{w,I}(E)=-\frac w x\log_2 F_I(E) ,
$$
allowing $+\infty$ for an empty count. Write $[v]_B=\min(v,B)$.

## 1. The simultaneous comparison

**Theorem 1.** For any fixed $B>0$,
$$
    \sup_{w,I,w',I',E}
     |[V_{w,I}(E)]_B-[V_{w',I'}(E)]_B|\ \longrightarrow\ 0
                              \quad\text{in probability}.        \tag{1}
$$

The event, the widths and the locations may all depend on the full sample. Thus a record event of relative size $2^{-(v+o(1))x/w}$ at one scale has relative size $2^{-(v+o(1))x/w'}$ at every other scale, for bounded $v$. It is essential that all the locations refer to the same anchor.

One example takes the event of meeting any of the three deadlines in MP with scaled threshold tending to $t>-\infty$. By (1) and MP Theorem 2 every choice of these intervals has the same limiting variable $V(t)$, jointly even for widely different widths. The limit is almost surely finite, so in this example clipping can be removed with probability as close to one as desired by taking $B$ large. In particular with high probability every such interval contains a timely visit.

Two issues arise in proving (1). First one needs simultaneous control of exponentially small fractions even when $x/w$ grows too slowly to absorb a polynomial union bound. Second, bringing many lists to a common date requires controlling a population born at many different times. We prove these estimates separately.

## 2. Locations and their abundance

Set
$$
  \alpha=\log_2 3,\qquad d=1-\alpha/2,\qquad
  R(z)=2d^3z^2/\log2,\qquad \Lambda=x/w .
$$
We use integer $w$ from $\lfloor w_-\rfloor$ to $\lceil w_+\rceil$. For each such $w$ partition the integer offsets $[-2^w,2^w]$ from left to right into blocks of length $H_w=\lfloor2^w/(20x^A)\rfloor$ and a possible shorter last block. For that last block use also the full block of length $H_w$ ending at the right endpoint. Thus we have $O(x^{A+1})$ full blocks across all scales. At the end we pass to arbitrary intervals by lower and upper covers.

We first work on a fair binary anchor. A shift always means addition before reading bits, including for negative offsets. Write $q_t(i)$ for the odd count of $n+i$ up to date $t$.
Fix $Z$ large with $R(Z)>B+4$, and take $C>3+\alpha(Z+3)$. Use dates
$$
     s=s_w=\lfloor w/d-C\sqrt x\rfloor,\qquad
     m=m_w=\lceil w/d+C\sqrt x\rceil,\qquad
     z_i(j)=\frac{q_j(i)-j/2}{d\sqrt x}.
$$
They satisfy $s,m\sim w/d$. An offset will be called retained at $w$ if $|z_i(m)|\le Z+1$ and its affine intercept at date $m$ is at most $2^{\sqrt x}$. Here $T^m(n+i)=3^{q_m(i)}2^{-m}(n+i)+F_i$ and the intercept is $F_i$.

Fix finite lists of the indicated parameters and $0<\epsilon<1$. The next assertions hold with probability tending to one in all blocks simultaneously. Each proportion refers to a single block.

* The fraction not retained is at most $2^{-(B+2)\Lambda}$.
* For $0<u\le Z$, the fraction with $|z_i(m)|>u$ is at most $2^{-(\min(R(u),B+2)-\epsilon)\Lambda}$.
* In every fixed open neighborhood of $z\in(-Z,Z)$ the fraction of retained offsets with $z_i(m)$ in that neighborhood is at least $2^{-(R(z)+\epsilon)\Lambda}$.

### 2.1. Every count in the central band

At date $s$ let $p_q=2^{-s}\binom sq$ and let $p_q^*$ be the empirical fraction with count $q$ in a fixed block. Then for any fixed $N$,
$$
    \mathbb E|p_q^*/p_q-1|\ll_N x^{-N}
                \qquad (|q-s/2|\le d(Z+2)\sqrt x).                \tag{2}
$$
Indeed draw geometric gaps as in MP §2 with $\theta=q/s$, uniformly tending to $1/2$. Restrict to exactly $q$ ones in $s$ trials.
This event has probability $\gg s^{-1/2}$ by Stirling, and its conditional law on words is exactly the fair conditional law. The normalized count discrepancy on the left is twice the total variation distance from uniform after smoothing the conditional residue by a uniform arc of length $H_w/2^s$, as in MP (6).

In the notation of MP §2.2,
$$
           H_w 3^q/2^s\ge 2^{d\sqrt x}
$$
for all sufficiently large $x$. The conditional intercept half-moment is at most $O(\sqrt s)$ since the unrestricted positive series with the tilted gaps has bounded half-moment. Thus discarding the real intercept after smoothing has exponentially small cost in $\sqrt x$. Keep $l=\lfloor d\sqrt x/(2\alpha)\rfloor$ low trits. MP (5) holds with any fixed negative power of $l$ on a sufficiently small tilt neighborhood, by replacing 14 in the induction by a sufficiently large exponent. Keeping the total gap sum and restricting as in MP §2.2 to exactly $q$ ones, the error after conditioning costs at most another $O(\sqrt s)$ factor. The final mesh ratio $3^{l-q}2^s/H_w$ is exponentially small in $\sqrt x$. This proves (2). Consequently, by Markov and a polynomial union bound, the empirical proportions in this band match $p_q$ with relative error at most $x^{-N}$ simultaneously, for any prescribed fixed $N$.

### 2.2. Tail bounds

For lower bounds at any fixed $z\in(-Z,Z)$ use a narrow interval centered at $z$ in the $z_i(s)$ coordinate. The sum of $p_q$ there is at least $2^{-(R(z)+o(1))\Lambda}$. Indeed weighting by Bernoulli parameter $\theta=1/2+dz\sqrt x/s$ centers the interval. With probability tending to one the count differs from its tilted mean by at most $\Lambda^{1/10}\sqrt s$. On these counts the log likelihood ratio in bits to fair words is $(R(z)+o(1))\Lambda$ by the same Taylor expansion as MP §2.3.

For an upper bound on $|z_i(s)|>u$, $0<u\le Z$, the expected fraction is at most $2^{-(R(u)-o(1))\Lambda}$ by Hoeffding. This also bounds the actual fraction up to any fixed slack $\epsilon'$ in the exponent, simultaneously in the blocks. Indeed when $\Lambda\ge C_1\log_2 x$ with $C_1$ fixed sufficiently large depending on $A,\epsilon'$, use Markov and the union bound. When $\Lambda<C_1\log_2 x$, sum the estimate (2) with relative error $x^{-N}$ on the complementary band and subtract from one. Take $N>C_1R(Z)+3$. All little-oh terms here tend to zero uniformly over the declared range of widths.

For any fixed $\delta>0$, the expected fraction with $|z_i(m)-z_i(s)|>\delta$ is exponentially small in $\sqrt x$ by Hoeffding on $m-s=O(\sqrt x)$ fresh bits. The same holds for $F_i>2^{\sqrt x}$ by the fair half-moment bound. Since $\Lambda=o(\sqrt x)$ even at the smallest width, these fractions together are smaller than $2^{-(R(Z)+5)\Lambda}$ with high probability simultaneously. Shrink the lower test intervals and decrease the upper thresholds slightly, taking $\delta,\epsilon'$ small enough and using continuity of $R$. This proves the three assertions.

## 3. Bringing all widths to the same date

For each $w$ keep all retained offsets in $[-2^w,2^w]$, regarding the corresponding charged states as born at date $m_w$. At this date the depth $m_w-\alpha q_{m_w}(i)$ is at least $w$. The crossing argument of MP §3.1 therefore gives $O(m_w^2)$ distinct charged states, since doubling the starting width only changes the constant. Their selection uses only bits through date $m_w$. At a later date $t$ write the state as
$$
    3^{q_t(i)}2^{-t} n+\beta_i(t).
$$
At birth $|\beta_i(m_w)|\le1+2^{\sqrt x}$, since the displacement from $i$ costs at most one.
Thereafter $\beta_i$ evolves by halving or by $\beta\mapsto(3\beta+1)/2$ with fair probabilities for each fixed current class on fresh bits. Its absolute square-root moment contracts up to a constant. Therefore, with probability tending to one, every class from birth to the last date
$$
                    M=\max_w m_w=o(x)
$$
has $|\beta_i(t)|\le 2^{2\sqrt x}$ by a polynomial union bound. This controls all mutual normalized offsets as in MP (7) since the anchor terms cancel.

We claim
$$
    \max_{w,i}\max_{m_w\le t\le M}|z_i(t)-z_i(m_w)|
                      \longrightarrow 0\quad\text{in probability}, \tag{3}
$$
where only retained offsets are included. A direct binomial union bound on polynomially many classes need not suffice if $M$ is almost linear in $x$.

### 3.1. Classes of age at least $u$

Put $r=\lceil x^{3/4}\rceil$. At any date $v\le M$ take all classes already born that have $|z_i(v)|\le Z+2$, $|\beta_i(v)|\le 2^{2\sqrt x}$. Condition on the low $v$ bits. The expected number of distinct charged classes among their descendants after $u$ further steps, for $10r\le u\le M-v$, satisfies
$$
                         \mathbb E J_u\ll 1+\sqrt{x/u}.           \tag{4}
$$
To see this there are $O(x^3)$ possible representatives initially, with gaps $O(\sqrt x)$ and normalized offsets $\exp(O(\sqrt x))$. The proof in MP §3.3 works with two more increments. Indeed for $s=r,2r,\ldots,9r$ and $a\ge r$ with $s+a\le M-v$,
$$
     \mathbb E J_{s+a}\ll 1+\sqrt{x/a}
                         +\sqrt{(\log x)/a}\ \mathbb E J_s .
$$
The charge range at those initial dates $s$ follows from the binomial tails. One can use $x^{50}$ as the offset cutoff after $r$ steps, so the union of all exceptional probabilities costs $o(1)$ even multiplied by $O(x^3)$. Eight increments of length $r$ starting from $r$ give $\mathbb E J_{9r}\ll x^{1/8}$, and taking $a=u-9r$ gives (4). All powers here refer to the common ambient parameter $x$.

### 3.2. A grid of ages

The first $20r$ bits after every birth produce maximal centered increments $o_{\Pr}(\sqrt x)$ simultaneously by Hoeffding and the polynomial union bound. To treat larger ages take $u=10r\cdot2^j$, $j\ge0$, $u\le M$. At each multiple $t$ of $u$ with $u\le t\le M$, take the descendants at $t$ of the family specified in §3.1 at $v=t-u$. By (4), the chance that any one of these descendants has an absolute centered increment from $t$ exceeding
$$
                        \delta\sqrt x (u/M)^{1/4}
$$
in the next $3u$ steps, truncated at $M$, is at most
$$
                O\!\left((1+\sqrt{x/u})
                       \exp(-c_0\delta^2 x/\sqrt{uM})\right).
$$
Indeed conditional on the prefix through $t$ one applies the maximal Hoeffding bound to the fresh fair bits of each distinct descendant. For every fixed $\delta>0$ this estimate is summable with total $o(1)$ over the grid. At each $u$ there are at most $M/u$ tests, and the exponential contains $(x/M)\sqrt{M/u}$ with $x/M\to\infty$ and $M/u$ in geometric progression.

For a class born at $b$, cover its ages from $2u$ to $4u$ by this grid. Take $t$ the greatest multiple of $u$ at most $b+2u$, so $t-u\ge b$ and $t+3u\ge b+4u$.
Whenever the class has remained in the stated bounds through $t-u$, the absolute centered increment starting from age $2u$ is at most twice the grid threshold until age $4u$ or the horizon. Sum these bounds from the first age range onward. Their sum is $O(\delta\sqrt x)$ by the geometric series. Starting with $|z_i(b)|\le Z+1$ and the first $20r$ estimate, sufficiently small fixed $\delta$ therefore prevents a first exit from $|z_i|\le Z+2$ by induction, on the high-probability offset event. Sending $\delta$ to zero proves (3).

## 4. A common finite list of records

Pass to the integer anchors on $[X,2X)$. All prefix statements remain valid since $M=o(x)$. Conditional on the prefix through $M$ every selected state has the form in MP §3 at common elapsed time $M$ with a common remaining suffix of rank $x-M$. There are $O(x^3)$ distinct charged states before merging across lists, the offsets satisfy the square-root-scale bound of §3.1, and the locations $z_i(M)$ are bounded with high probability. The finite-list and mesh estimates in MP §§3.2–3.3 apply. Indeed the normalized pair offsets in (7) there need only be $\exp(O(\sqrt x))$, and §3.1 above supplies (4) on the fair suffix starting at $10r$ and up to time $(x-M)/3$ by the same argument. The intercept in the suffix representation can have either sign for a negative offset. Its absolute size is still at most $\exp(O(M))$ by the affine formula and $2^{w_+}=2^{O(M)}$. All starts and projected states in use before final comparisons are positive and large on the actual octave, which suffices for the exact WP record comparisons.

Fix a small desired error $\epsilon>0$ with $\epsilon<1/10$. We construct a **single** finite list of records $a_j$ indexed by a fine net of coordinates $z_j$ in a compact subinterval of $(-Z,Z)$, such that
for every block $H$ in §2 and every $E$ one has, with high probability,
$$
        \left|[V_{w,H}(E)]_B
                   -\left[\min_{j:a_j\in E} R(z_j)\right]_B\right|
                             \le 5\epsilon.                       \tag{5}
$$
Use $+\infty$ as empty minimum. Here high probability means the limsup failure probability can be made arbitrarily small by appropriate choices of finitely many parameters.

Choose a radius $U$ with $R(U)=B+1$ and a net throughout $[-U,U]$ with mesh $\delta$, including both endpoints. For each $z_j$ choose a representative from among the retained offsets with $z_i(m_w)$ within $\gamma$ of $z_j$, using the prefix and a fixed tie rule. The smaller number $\gamma<\delta$ will be chosen after fixing the net. Every block has such offsets with high probability by §2. Write $a_j$ for the final record of this representative.

First ensure that for each $j$ every retained offset on **every** list with $|z_i(m_w)-z_j|<\gamma$ has record $a_j$. By (3) this family lies within $2\gamma$ of $z_j$ at $M$ except with probability tending to zero. The common suffix record comparison shows the limsup failure probability tends to zero as $\gamma$ decreases at fixed net. Indeed use the mesh reduction with a fixed number of cells, and compare each sampled extreme to the chosen representative. The finite-list limit gives disagreement tending to zero as $\gamma\downarrow0$, and the mesh error can be arbitrarily small. This proves the upper bound in (5) with error $\epsilon$ by the third assertion in §2.

In the opposite direction, with arbitrarily high probability every retained offset with $|z_i(m_w)|\le U$ has the same record as a net representative within $R$-cost error $\epsilon$. To see this, apply the mesh comparison to their union using cells of width $\xi$ sufficient for the desired failure probability and for oscillation of $R$ less than $\epsilon/3$.
Each selected extreme has an available net representative within $\delta+2\gamma+o_{\Pr}(1)$ in the common location coordinate by (3). There are boundedly many extremes at fixed $\xi$. Their comparisons therefore succeed with arbitrarily high probability by taking $\delta$ small enough and then $\gamma$ sufficiently small. This is the one-sided inclusion argument of WP (16) with locations retained. The change in location from birth to $M$ adds $o_{\Pr}(1)$ uniformly.

Put $v=[\min_{j:a_j\in E} R(z_j)]_B$. If $v>4\epsilon$ choose an integer multiple $v'$ of $\epsilon$ with $v-3\epsilon\le v'<v-\epsilon$. Any retained offset with record in $E$ then has $R(z_i(m_w))>v'$, including offsets outside the net radius. By the first two assertions in §2 for this fixed finite set of possible costs, the fraction of records in $E$ is at most
$$
              2^{-(v'-\epsilon)\Lambda}+2^{-(B+2)\Lambda}.
$$
This proves the lower bound in (5) uniformly over $E$ since $\min_w\Lambda\to\infty$. Smaller $v$ need no bound.

For a nonintegral $w$ and any allowed interval use the full blocks at $w'=\lceil w\rceil$, which satisfy $H_{w'}\le |I|/10$. The interval contains complete blocks of total length at least $|I|/2$ and can be covered by blocks of total length at most $2|I|$. For the latter use the shifted last block in §2 if needed. These constant factors have vanishing effect on the scaled logarithms. Also $w/w'\to1$ uniformly, which has vanishing effect after clipping. The same proof on finitely many octaves, omitting an arbitrarily small lower tail, gives the claim on $[1,X]$, since the fixed rank changes are $O(1)$. Thus (5) implies (1) by letting the error and the allowed failure probability go to zero.

## 5. A critical window on the same anchor

Let
$$
     c_-=\frac1{2d},\qquad
     c_+=\frac1{\kappa-\alpha}-\frac1{2d},\qquad
     K_a=[-c_-a,c_+a],
$$
where $\kappa$ is the inverse cost in WP. Thus $0<c_-<c_+$. For fixed $a>0$ write $\mathcal R_a$ for the exact records in the forward critical window $0\le i<\lfloor 2^{a\sqrt x}\rfloor$. Fix $\epsilon>0$. With probability tending to one, the following implications hold simultaneously for every event $E$ and all $w,I$ in §1.
$$
  \begin{aligned}
  \mathcal R_a\cap E=\varnothing
      &\quad\Longrightarrow\quad V_{w,I}(E)\ge R(c_-a)-\epsilon,\\
  \mathcal R_a\cap E\ne\varnothing
      &\quad\Longrightarrow\quad V_{w,I}(E)\le R(c_+a)+\epsilon.
  \end{aligned}                                                  \tag{6}
$$

Indeed adjoin all the critical states as one extra population born at their WP prefix date $m_0=O(\sqrt x)$, with high probability $O(x)$ charged states, offsets $\exp(O(\sqrt x))$, and locations converging in Hausdorff probability to $K_a$ by WP §§4.1,4.3. They fit (3), increasing constants in the charge and offset cutoffs for this extra population. Thus they have the same limiting location set when brought to the common date. Apply §4 with $B>R(c_+a)+2$. Every net representative with $R(z_j)\le R(c_-a)-\epsilon/2$ falls strictly inside the critical interval when the small parameters are chosen sufficiently small. Its record is covered by the critical set with high probability by WP (16) on the common suffix. This and (5) give the first implication.
For the second use the mesh argument of §4 on the critical list itself, matching all its records to net representatives within $\epsilon/2$ in cost. Taking the comparison errors to zero proves (6).

For ordinary, shortcut or odd deadlines with scaled limit $t>-\infty$ as in MP, take $E$ to be the timely records and write
$$
    H_X=\inf\{\log_2(i+1)/\sqrt x:i\ge0,\
                              \text{the record at }n+i\in E\}.
$$
In one WP marked Brownian flow on the line let $b_-,b_+$ be the distances from zero to the closest eligible starting coordinates on the negative and positive sides, respectively. Use infima over nonpositive and nonnegative rationals, including zero, with value infinite for an empty set. Eligibility means a successful survivor at time one at or below $t$. Then for any allowed choice of $w,I$,
$$
   (H_X,V_{w,I}(E))
    \ \Longrightarrow\
           \left(\min(b_-/c_-,b_+/c_+),\,R(\min(b_-,b_+))\right). \tag{7}
$$
In fact by (5) it suffices to use the finite net minimum at fixed clipping level. The critical miss and the net miss have the common Brownian law by §3 and WP §§3–4 on the shared suffix. A threshold for $H_X$ at $a$ tests the critical window, up to integer rounding handled by bounding between two nearby fixed positive values of $a$. For positive thresholds of the second coordinate, the net locations converge to the symmetric sublevel intervals of $R$ as the mesh and $\gamma$ decrease to zero. Continuity of the joint miss probability follows by WP from continuity of the individual events under nested interval enlargement. This proves the joint tails at positive finite thresholds, which determine the law. Both limiting coordinates are finite almost surely by considering separated negative starting points as in MP §4.

These results connect avoidance at a critical width to the relative frequency of the same records on every larger subpower scale. They do not force a visit in the critical window itself.
