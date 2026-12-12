# The size of a sampled landing record at all widths

[Ranked landings](CollatzRankedLandings.md) · [Landing variation](CollatzLandingVariation.md) · [Grid coupling](CollatzGrid.md)

Let $H,R\to\infty$ be integers with $H=o(X)$. Sample a uniform integer $M\in[X,2X)$ and then a uniform integer $n\in[M,M+H)$. Use the complete record $\mathcal R(n)$ of [Ranked landings](CollatzRankedLandings.md), namely the first landing site in $[1,R]$, the shortcut time and the odd count $Q$ at that landing. As there, use a single extra symbol on paths never entering and write $\pi_M$ for the conditional record distribution given $M$. Put
$$
        m=\log_2 H,\qquad y=(\log_2(X/R))_+,\qquad a=y-m,\qquad
        P=\pi_M(\mathcal R(n)).
$$
All unmarked logarithms are natural. We use $\alpha=\log_2 3$, $d=1-\alpha/2$, $\sigma_0=1/(2d^{3/2})$. Write $\phi,\Phi$ for the standard normal density and distribution function.

## 1. Statements

For every such regime, with no growth rate assumption on $R$,
$$
      \boxed{\displaystyle
       -\log P=(m-y)_+\log 2+
                \frac12\log\frac{1+y}{1+a_+}+O_{\Pr}(1).}          \tag{1}
$$
When $a\to\infty$ we identify more precise limits.

* If $m/a\to\gamma<\infty$, the decreasing masses converge in distribution in $\ell^1$ to the ranked masses of a centered Gaussian of variance $\gamma$ pushed through the standard coalescing Brownian map at time one. The case $\gamma=0$ gives a single atom. For $0<\gamma<\infty$ the sampled mass has the law in the limit of
$$
            \Phi(G+L_+/\sqrt\gamma)-\Phi(G-L_-/\sqrt\gamma).          \tag{2}
$$
* If $a=o(m)$, the conditional law given $M$ of
$$
                \left(\frac{Q-y/(2d)}{\sigma_0\sqrt y},
                                         \sqrt{m/a}\,P\right)
$$
converges weakly **in probability over $M$** to the fixed law of
$$
                            \big(G,\phi(G)(L_-+L_+)\big).            \tag{3}
$$
Use any fixed convention for the first coordinate at the extra symbol.

Here $G$ is standard normal, independent of the pair $(L_-,L_+)$ with density
$$
                \frac{u+v}{2\sqrt\pi}\exp\left(-\frac{(u+v)^2}{4}\right)
                          \quad(u,v>0).
$$
In the second regime $a\to\infty$ is still required. With $Z=\phi(G)(L_-+L_+)$ we have for every $c>0$
$$
    \sqrt{a/m}\ \#\{z:\pi_M(z)>c\sqrt{a/m}\}
             \longrightarrow \mathbb E[{\bf1}_{\{Z>c\}}/Z]
                         \quad\text{in probability}.                \tag{4}
$$
Indeed the left side integrates the bounded test $\mathbf1_{\{w>c\}}/w$ against the conditional law of the second coordinate, and $Z$ has no atom at $c$.

The calculation for a sampled atom follows the strategy for late endpoints in [Sampled atom](CollatzSampledAtom.md), particularly the local count averaging and the retention of typical atoms under total variation errors. Here the stopping rule is first entry at a growing moving threshold. Averaging over a long set of angular indices gives the conditional conclusion (3). We use RL for [Ranked landings](CollatzRankedLandings.md), LV for [Landing variation](CollatzLandingVariation.md), Grid for [Grid coupling](CollatzGrid.md), and FP for [Fair pairs](CollatzFairPairProof.md).

## 2. Approximation when $a\to\infty$

Put $s=\min(a,m)^{1/4}$ and $v=\lfloor m-s\rfloor$. Use a fair stream independent of $M$ and write $P_j$ for its count of ones through $j$ bits and $L_j=j-\alpha P_j$. Stop at
$$
        J=\min\{j:L_j>v\},\qquad B=P_J,\qquad w_l=\Pr(B=l).
$$
For $b_l=3^l2^{-v-\lfloor\alpha l\rfloor}$ set
$$
              Z_l(U)=\mathcal R(\lfloor b_l U\rfloor;
                                    v+\lfloor\alpha l\rfloor,l).
$$
Enlarge the anchor by a uniform fractional part, writing $U=M+\zeta$ with $0\le\zeta<1$. Then
$$
       \pi'_U=\sum_{l\ge0}w_l\delta_{Z_l(U)},\qquad
              \mathbb E_U\|\pi'_U-\pi_M\|_{\rm TV}\to0 .            \tag{5}
$$

Use Grid with any fixed positive exponent and margin $m-v+1$, drawing the start from its coupling given the fair stream and $M$. Grid stops at the first positive multiple $J'$ of its fixed spacing with $L_{J'}>v$. At this date $v<L_{J'}\le v+O(1)$, and the actual odd count equals $l=P_{J'}$ with probability $1-o(1)$.

Through $J'$ the actual heights are $\gg X2^{-v}\asymp R2^{a+s}$ on the Grid event. By LV §2 the intercept at $J'$ is at most $2^s$ except on additional probability $o(1)$. Consequently the state lies within $O(2^s)$ of $\lfloor 3^l2^{-J'}U\rfloor$. Conditioning only on the fair stream, this latter point has atom bound $O(2^v/X)$ on $O(X2^{-v})$ integers. As in LV §3 use FP §4 on this entire block for $\lfloor a/4\rfloor$ steps. The failure probability is $O((1+s)/\sqrt a)+o(1)$ by counting complete periods, and every compared path stays above $R$.

The record at $\lfloor3^l2^{-J'}U\rfloor$ with costs $J',l$ agrees with $Z_l(U)$ with probability $1-o(1)$. Indeed the latter initial argument differs from $2^{J'-v-\lfloor\alpha l\rfloor}$ times the former by a bounded integer. The exponent is nonnegative and bounded. Exact doubling adds the appropriate number of steps with zero odds, and a bounded shift uses the same fair pair estimate at the higher argument. Likewise, uniformly in deterministic $l$,
$$
                      \Pr_U\{Z_l(U)\ne Z_{l+1}(U)\}=O(1/\sqrt a) . \tag{6}
$$
As in [Record runs](CollatzRecordRuns.md) §4.3, the two real arguments are in ratio $3\cdot2^{-p}$ with $p\in\{1,2\}$. Spending $p$ steps at the first gives the required elapsed costs and allows FP on $\lfloor a/4\rfloor$ more bits.

Finally $0\le J'-J=O_{\Pr}(1)$. After the first fair crossing, failure to cross at a later specified grid date has exponentially small probability in the intervening lag by positive drift, using fresh increments. Hence $|l-B|=O_{\Pr}(1)$. Both indices depend only on the stream and are independent of $U$. Use (6) to change to $B$. This proves (5), including for the enlarged anchor, since the original conditional law given $U$ is still $\pi_M$.

Such approximation in mean total variation preserves sampled masses to multiplicative error tending to zero in probability, without any lower bound on their size. On a label sampled from $\pi_M$ the expected absolute deviation of $\pi'_U(z)/\pi_M(z)$ from one is at most twice the distance at this anchor. Couple the samples to agree except for the total variation discrepancy. The same argument transfers conditional expectations of bounded continuous tests of any commonly rescaled sampled mass on $[0,\infty]$ up to $o(1)$ in mean, using uniform continuity in a compactification such as $w/(1+w)$. Shared marks are preserved on the matching event. For ranked probability vectors the $\ell^1$ change after sorting is at most that before sorting.

## 3. Angular comparison with a variable remaining rank

Write $a'=y-v=a+s+O(1)\sim a$. At any deterministic central index $l\ge0$, consider the records $Z_{l+j_i}(U)$ for a fixed number of signed shifts with $l+j_i\ge 0$ satisfying
$$
                     j_i/(\sigma_0\sqrt a)\to u_i .
$$
Then their equality partition converges to that of a standard coalescing Brownian system from the $u_i$ at time one. The normalized final odd counts
$$
                \frac{Q_i-l-a'/(2d)}{\sigma_0\sqrt a}
$$
converge jointly with that partition to the final positions. In particular all records are finite with probability tending to one. This holds uniformly over the centers $l$.

Here are the changes to RL §3. Use $a'$ as the large parameter for the count process, with the starting variable $U$ scaled down by $b_l$. Its interval length is comparable to $R2^{a'}$. At additional depth $V$ center the angular indices at $l+V/(2d)$ instead of $V/(2d)$ and use the elapsed cost $v+V+\lfloor\alpha k\rfloor$ at absolute index $k$. On any step subtract the least current index from all sites as in RL. The relative delays are still $\alpha$ times the differences plus $O(1)$. The true lower arguments always have the form
$$
                       3^k2^{-v-V-\lfloor\alpha k\rfloor}U .
$$
Their lengths and sizes are comparable to $R2^{a'-V}$. Up to depth $\lfloor(1-\beta)a'\rfloor$ with $0<\beta<1/2$, the angular proof uses steps of nominal duration less than $\beta a'/20$, choosing the finite number of steps large enough. It needs only $c\beta a'$ further fair bits for a sufficiently small constant $c>0$ and all comparisons remain above $R$. Thus RL §3.1, including its equality-partition and rounding argument, applies with bounds independent of the extra rank $\log_2 R$ and of $l$. The variance becomes one per unit of proportionate time in the present spatial units.

For the residual first passage an estimate from Grid replaces the direct fair bits of RL §3.2. Let $h=a'-\lfloor(1-\beta)a'\rfloor$. At any fixed terminal tag the input is the floor of a uniform point on an interval of length and height comparable to $R2^h$. The two incomplete end cells have negligible weight. Apply Grid to this integer interval with margin $\frac12\log_2 R$. With probability $1-o(1)$ its coupling lasts through the first landing in $[1,R]$, since at the grid stop the state is $O(\sqrt R)<R$ by Grid (1).

Up to the landing the actual real depths differ from the fair stream depths by a bounded amount. The first landing therefore takes $h/d+O_{\Pr}(\sqrt h)$ steps and $h/(2d)+O_{\Pr}(\sqrt h)$ additional odd inputs by the maximal inequality for the centered walk through $\lceil2h/d\rceil$ steps, with tightness constants independent of $\beta$. Thus the normalized final positions have $O_{\Pr}(\sqrt\beta)$ error after the angular projection. As in RL §3.2 equal tags give equal records and all additional identifications cost vanishing probability when $\beta\downarrow0$. This proves the angular claim.

## 4. Fair crossing weights and finite ratios

Let
$$
          g_j=\frac{j-v/(2d)}{\sigma_0\sqrt v}.
$$
Then $g_B\Rightarrow G$. Indeed $J=v/d+O_{\Pr}(\sqrt v)$ by the binomial maximal inequality. The centered sum at $J$ differs from that at $\lfloor v/d\rfloor$ by $o_{\Pr}(\sqrt v)$ by the same inequality on short increments. Since $B-J/2=d(B-v/(2d))+O(1)$ the conclusion follows by the central limit theorem.

We also use the local average, for every $h\to\infty$ with $h=o(\sqrt v)$ and fixed $c_1<c_2$,
$$
        \frac{\sigma_0\sqrt v}{h}
          \sum_{j+c_1h\le n<j+c_2h} w_n
                 =(c_2-c_1)\phi(g_j)+o(1)                           \tag{7}
$$
uniformly for $g_j$ in compact sets. We recall the calculation from Sampled atom §3. For $B=j$ the crossing date must be $t_j=\lfloor v+\alpha j\rfloor+1$. Given count $j$ there, the crossing is first precisely when every nonempty partial sum of the reversed depth increments is at least $r_j=t_j-v-\alpha j$.

For any fixed number of initial increments in reverse order, comparison with fair bits has vanishing total variation error by sampling without replacement. The chance of failure at any length beyond that number has an exponentially small bound in the cutoff by Hoeffding's inequality with or without replacement and the positive limiting drift. The conditional probability is thus $F(r_j)+o(1)$, where $F(r)=\Pr(\inf_{k\ge1} L_k\ge r)$. The binomial local limit gives
$$
                 w_j=\frac{\phi(g_j)F(r_j)}{d\sigma_0\sqrt v}
                                                +o(v^{-1/2}) .
$$
The rotation by $\alpha$ is irrational and $F$ is bounded monotone, so its averages over consecutive $r_j$ of growing length tend uniformly to its integral on $[0,1]$. The integral equals $d$ by summing over any fixed normalized central interval, freezing $\phi$ on subintervals and using the preceding normal limit. This proves (7).

Now when $m/a\to\gamma<\infty$, take independent crossing indices of law $w$, at a common anchor $U$ in §2. Their differences from $\lfloor v/(2d)\rfloor$, scaled by $\sigma_0\sqrt a$, converge to independent $N(0,\gamma)$ positions. By §3 the partition is therefore that of the stated coalescing system in the limit, by continuity in initial positions. The ranked conclusion follows from RL §4 and (5).

Around a fixed point the lengths $L_-,L_+$ to the left and right boundaries of its coalescing cluster have joint survival probability
$$
                \Pr(L_->u,L_+>v)=\operatorname{erfc}((u+v)/2).
$$
Indeed this is the chance the two extreme positions distance $u+v$ apart meet by time one, by order and reflection. It gives the stated density. At a random initial point $\sqrt\gamma\,G$ independent of the flow these lengths are independent of $G$ by translation invariance. The Gaussian mass in this interval is exactly (2).

## 5. The conditional histogram when $a=o(m)$ and $a\to\infty$

Put $h=\sigma_0\sqrt a$, $b=\sigma_0\sqrt v/h\sim\sqrt{m/a}$. For fixed $D>0$ let
$$
   A_j(U)=b\sum_{|l-j|\le Dh}w_l\mathbf1_{\{Z_l(U)=Z_j(U)\}} .
$$
Given $U$ the full model chooses an index with law $w$, so this is a truncation of its rescaled sampled mass. We first work with $(g_j,A_j(U))$ and then remove the truncation. Let $L_D(u)$ be the Lebesgue length of the part of $[u-D,u+D]$ belonging to the time-one cluster of $u$ in the standard coalescing system.

### 5.1. A local joint limit

For any fixed number of indices $j_i$ such that $g_j\to g\in\mathbb R$ and $(j_i-j)/h\to u_i$, one has
$$
      \big(A_{j_i}(U)\big)_i\ \Longrightarrow\
                           \big(\phi(g)L_D(u_i)\big)_i .             \tag{8}
$$
Indeed (7) gives weak convergence of the deterministic measures $b w_l$ at $(l-j)/h$ on compact intervals to $\phi(g)$ times Lebesgue measure. It also bounds the restricted masses by a constant on this range. Expand any joint moment as integrals over these measures, one extra index per factor, with an expectation of a finite equality pattern in the integrand. By §3 the expectation converges to the corresponding coalescence probability, uniformly over compact sets of all scaled indices by continuity of the limiting equality law. Moving window endpoints cause no difficulty since the limiting measures are atomless. The resulting moments are those of the displayed lengths by Fubini. Boundedness proves (8).

### 5.2. Averaging inside blocks of indices

For a bounded continuous test $f$ with second argument in $[0,\infty]$ set
$$
                  g_D(t)=\mathbb E f(t,\phi(t)L_D(0)).
$$
It is continuous. We claim
$$
      \sum_j w_j f(g_j,A_j(U))
                   -\sum_j w_j g_D(g_j)\longrightarrow0
                       \quad\text{in }L^1(U).                       \tag{9}
$$
Work first on a compact interval of the $g_j$. Split it into blocks of $\lfloor K h\rfloor$ consecutive indices, with $K>1$ fixed. A partial block at the end has negligible weight by (7).

In any sequence of full blocks with initial $g_j\to g$, use weights $w_l$ normalized by their sum on the block. By (7) these converge in the coordinate $(l-j)/h$ to uniform measure on $[0,K]$. By (8) for one and two indices the expected squared difference of the two **normalized** block averages in (9) tends to
$$
  \frac1{K^2}\int_0^K\int_0^K
       \operatorname{Cov}\big(f(g,\phi(g)L_D(u)),f(g,\phi(g)L_D(v))\big)
                                                        \,du\,dv .
$$
The limit is uniform on compacts in the subsequence sense used for (8). The covariance tends to zero as $|u-v|\to\infty$, uniformly in $g$. Indeed first use finite lists to test the cluster lengths by grids inside each interval of radius $D$. The two systems can be run independently up to their first cross meeting. For $|u-v|>2D$ this probability by time one is at most $\operatorname{erfc}((|u-v|-2D)/2)$ by order and reflection on the nearest two endpoints, including them in the lists. Pass to dense grids by the interval nature of the clusters. This gives the same decaying bound times $4\|f\|_\infty^2$ for the covariance in the display.

The display therefore tends to zero as $K\to\infty$. Take the expectation of the absolute error in (9), bounding it by the sum of the block bounds from Cauchy–Schwarz multiplied by the respective original block weights. These weights sum to at most one. First take $X\to\infty$ then $K\to\infty$, and finally enlarge the compact interval using $g_B\Rightarrow G$. This proves (9), with no independence assumption between successive blocks. The deterministic second term tends to $\mathbb E g_D(G)$.

### 5.3. Removing the index restriction

By §3, for any $\eta>0$ there is a fixed $C_\eta$ such that except for a set of indices of expected $w$-mass at most $\eta$ for large $X$, $Z_j(U)$ is finite and its odd count is within $C_\eta h$ of $j+a'/(2d)$. Call the remaining indices retained. If two retained indices have the same record their distance is at most $2 C_\eta h$. With $D\ge2 C_\eta$ the only matches missing from $A_j(U)$ at a retained index have been discarded. On sampling the index with law $w$, the probability that discarded mass on its label exceeds $\sqrt\eta$ times the whole mass is at most $\sqrt\eta$, by summing over labels. Thus the full mass and its truncation differ by relative error at most $\sqrt\eta$ except with probability at most $\eta+\sqrt\eta$. This argument is over both $U$ and the sampled index, hence controls the conditional test error in mean. On the retained indices the difference between the normalized odd count in (3) and $g_j$ tends to zero in probability, using $a=o(m)$ and tightness of $g_B$.

Send $D\to\infty$ in (9), using $\eta\downarrow0$ for the errors and $L_D(0)\uparrow L_-+L_+$ for the limit. Replacing $b$ by $\sqrt{m/a}$ has vanishing relative effect. Equation (5) and the sampling comparison after it give (3) in the original experiment.

For precision, (9) and the successive error estimates give convergence of the conditional expectations of bounded continuous tests on $\mathbb R\times[0,\infty]$ in mean to the asserted fixed expectation. The comparison through (5) was at the enlarged anchor $U$, but the original conditional expectation depends only on $M$. Taking a countable convergence-determining family, the assertion follows in the weak topology in probability. The limiting second coordinate is finite and strictly positive almost surely.

## 6. Uniform logarithmic tails

Here we prove (1) with a strengthening valid without any growth assumption on $a$. Write
$$
   h=\min(m,y),\qquad
   p_*=2^{-(m-y)_+}\sqrt{\frac{1+a_+}{1+y}},\qquad
   \Delta=\log(P/p_*).
$$
Thus $y=h+a_+$ and $m=h+(m-y)_+$. For every $A>0$ and $t\ge1$,
$$
     \Pr\{\mathcal R(n)\text{ finite},\ |\Delta|>t\}
                                    \ll_A (1+t)^{-A}.               \tag{10}
$$
The estimate is over both anchor and start. In fact the proof of (10) only needs $1\le H\le X$ and $R\ge1$. Under our original assumptions the extra symbol has probability $o(1)$ by LV (9), proving (1) once (10) is established.

We may take $t$ sufficiently large depending on $A$. Throughout use Grid with exponent $\max(16,2A+4)$ and its single fixed spacing $w$. We recall a quantitative consequence of LV (8)–(9). For an intermediate threshold $R'\ge1$ put $y'=(\log_2(X/R'))_+$. If $\log_2\min(X,R')\ge\sqrt t$, then outside probability $O_A(t^{-A})$ we have a finite first landing at $R'$ and
$$
                |n-\widehat n'|\ll 2^{\sqrt t+y'},                   \tag{11}
$$
where the estimate $\widehat n'$ uses just that intermediate record. Indeed LV's proof applies Grid with margin $\frac12\log_2\min(X,R')$ and converts the restricted intercept bound to a tail $O(2^{-\sqrt t})$ by Markov. Our start has marginal atoms at most $1/X$ on $[X,3X)$. The case $R'\ge4X$ is immediate.

### 6.1. A short description
For $h\ge t$, divide each length-$H$ interval into $K=\lceil 2^{m-h}\rceil$ consecutive blocks of lengths differing by at most one. The length $N$ of each block satisfies $\log_2 N=h+O(1)$. Conditional on the block and anchor, couple the start with a fair stream by Grid using margin $s=t/4$. Write $J$ for the grid stop and $l=P_J$. Except for probability $O_A(t^{-A})$,
$$
 \begin{gathered}
       L_J=J-\alpha l=h-s+O_A(1),\qquad
       |l-h/(2d)|\ll_A (1+t)\sqrt h,\\
       T^J n=2^{-L_J}M_0+O_A(2^s),
 \end{gathered}                                                       \tag{12}
$$
where $M_0$ is the block's left endpoint. The actual count at $J$ equals $l$. The first relation follows from the grid spacing bound on overshoot. For the count, $J\ll h$ except on probability exponentially small in $h$ by positive drift. Apply the maximal Hoeffding bound to the centered fair count on that horizon and use $t\le h$. For the last estimate, the linear uncertainty is bounded by $N2^{-L_J}$, and Markov at $2^s$ controls the intercept by LV §2. All actual affine depths through $J$ are at most $h-s+O_A(1)$, so the paths stay above $R$ through this date.

A **retained** sample in the following arguments is one on which the relevant estimates hold. This always defines a subprobability of the full record distribution conditional on the anchor, even when retention depends on the coupling. For a given anchor, (12) leaves at most
$$
                     O_A(K(1+t)\sqrt h\,2^s)
$$
possible retained records. Indeed each possible $l$ gives $O_A(1)$ dates and $O_A(2^s)$ states per date, which determine the remaining trajectory including both clocks.

### 6.2. Small sampled masses

Consider $P<e^{-t}p_*$, without requiring finiteness. If $h<t$ this is impossible since $P\ge2^{-m}$ and $p_*\le 2^{h-m}$. Let $h\ge t$. If $t\ge\log(1+a_+)$ the support bound after (12) controls the probability by
$$
    O_A(t^{-A})+O_A((1+t) 2^{t/4} e^{-t}\sqrt{1+a_+})
                                                  \ll_A t^{-A}.
$$
Indeed each retained label in the event has total mass at most $e^{-t}p_*$.

It remains to handle $a>e^t-1$. When $m\le a^{1/4}$ apply FP §4 to the whole window through $\lfloor a/4\rfloor$ steps. The anchor has enough complete periods, and every path stays above $R$ in these steps by $X/R=2^{a+m}$. The entire window has one record except on probability $O((1+m)/\sqrt a)=O(a^{-1/4})$.

For $m>a^{1/4}$ the approximation (5) has mean error $O(a^{-1/4})$ using a sufficiently large fixed exponent in Grid. Indeed $a^{1/16}\le\min(m,a)^{1/4}\le a^{1/4}$. The intercept and Grid failures are $O(a^{-1})$, the merger failure is $O(a^{-1/4})$ including complete period errors, and the last replacement using (6) costs $O(1/\sqrt a)$ since the grid lag has bounded mean.

Restrict the indices of (5) to $|l-v/(2d)|\le C(1+t)\sqrt m$, losing $O(e^{-ct})$ by the fair maximal bound as in (12). Round to a grid of spacing $\max(1,\lfloor e^{-t/2}\sqrt a\rfloor)$. The expected lost mass from label changes is $O(e^{-t/2})$ by (6). We have now covered all but expected mass $O(e^{-c't})$ by a list of
$$
                      O(1+(1+t)e^{t/2}\sqrt{m/a})
$$
records at the enlarged anchor. The original distribution given this anchor is still $\pi_M$. Multiplying the list size by $e^{-t}p_*$ proves the desired estimate also in this case.

### 6.3. Large sampled masses

Suppose $P>e^t p_*$ and the record is finite. It suffices to consider $t\le m\log 2$ because
$$
       -\log p_*\le (m-h)\log 2+\tfrac12\log(1+h)\le m\log 2 .
$$
We will discard expected mass $O_A(t^{-A})$ such that each finite record has retained mass at most $e^t p_*/2$ at every anchor. This suffices, since on each label in the event more than half the mass must have been discarded.

If $h<t$, then $h=y<m$, and $\log_2\min(R,X)\ge m-y\ge(1/\log 2-1)t$. Use (11) at $R'=R$. Every retained label allows only $O(2^{\sqrt t+y})$ starts. Dividing by $H$, this is at most $O(2^{\sqrt t}\sqrt{1+t}\,p_*)$, as required.

Now $h\ge t$. Take
$$
             R'=\max(R,\lceil2^{\sqrt t}\rceil),\qquad
                            y'=y+O(\sqrt t).
$$
Keep (11) and (12). One finite **final** record allows at most $O(2^{\sqrt t})$ possible **intermediate** records. If $R'=R$ there is just one. Otherwise there are at most $R'$ possible intermediate sites, and each site fixes the additional cost of reaching $[1,R]$, to subtract from both final clocks. This use of an intermediate target avoids any lower bound on the growth of $R$.

For an intermediate record let $Q'$ denote its odd count. We claim we can also keep
$$
             \left|Q'-l-\frac{y'-h+s}{2d}\right|
                          \ll_A (1+t)\sqrt{a_++t}                   \tag{13}
$$
at an additional cost $O_A(t^{-A})$ in expected mass. Apply Grid globally on $[X,3X)$ with the same spacing and with margin $\frac12\log_2R'$. On this event the global stop is after the first landing at $R'$, since the state at that stop is $O(\sqrt{R'})$. By (12) the intermediate landing occurs after $J$, since $s=t/4$ is larger than $y-y'+O_A(1)$. The local and global couplings can be joined over the actual start, using the global kernel conditional on this start. With a given block number and its fixed length the global joint law is dominated by twice the original global law after averaging over $M$, by the marginal atom bound. We estimate global exceptional events under that original law.

On the two successful couplings, $J$ equals the **first global fair grid crossing** of $\log_2 N-s+1$, by exact agreement of grid counts at all those dates. Use this stopping time in the global stream without imposing success conditions. The fresh fair depth needed from there to the intermediate landing is $b+O_A(1)$, $b=y'-h+s\asymp a_++t$. Indeed at first landing the actual depth is $y'+O_A(1)$ and all earlier depths are at most $y'+O_A(1)$ by Grid (1) and $R'/2<T^{\mathrm{landing\ time}}n\le R'$. Fair depths differ by $O_A(1)$ throughout. Outside probability $O_A(e^{-ct})$ the fresh stream exceeds $b$ plus this bounded error by time $C_A b$ and its centered counts through that many steps are $O_A((1+t)\sqrt b)$ by the maximal bound. Thus the landing occurs within that horizon. Solving the depth identity for its fair count increment and using Grid (1) proves (13).

Each retained intermediate label comes from $O(2^{\sqrt t})$ blocks by (11). Indeed when $h=m$ there is just one block, and otherwise $y'\le y=h$. In each block (13) allows $O_A((1+t)\sqrt{a_++t})$ values of $l$. Every such value costs $O_A(1/\sqrt h)$ in the block distribution by the fair binomial atom bound summed over the $O_A(1)$ possible dates $J\gg h$ from (12), before imposing retention. Therefore each final finite label has retained mass at most
$$
   \ll_A \frac{2^{2\sqrt t}}{K}\min\left(1,
                      \frac{(1+t)\sqrt{a_++t}}{\sqrt h}\right)
            \ll_A 2^{2\sqrt t}(1+t)^{3/2}p_* .
$$
Here $1+y=1+a_++h$. This is less than $e^t p_*/2$ for large $t$, completing (10).

## 7. Conditional entropy

For a probability vector $\pi$ write $\mathcal H(\pi)=-\sum_z\pi(z)\log\pi(z)$ in nats. Let $\delta_M=\pi_M(\infty)$. From (10), for every finite $p\ge1$ and all regimes in §1,
$$
          \mathcal H(\pi_M)
            =(1-\delta_M)\log(1/p_*)+O_{L^p(M)}(1).               \tag{14}
$$
Indeed the error is the conditional mean of $-\Delta$ restricted to finite records plus $\delta_M\log(1/\delta_M)$, with the usual convention at zero. Jensen and (10) give the bound. The extra-symbol term itself is $o_{L^p}(1)$ by LV (9).

When $a\to\infty$ the bounded error can be identified. If $m/a\to\gamma<\infty$, the entropy converges in distribution and in all finite positive moments to that of the ranked law of §1. To see this, truncate the entropy by replacing $-\log P$ with $\min(-\log P,C)$ before averaging. This is a continuous functional of the ranked vector in $\ell^1$, by boundedness of the truncated test and tail approximation. Since $\log(1/p_*)$ remains bounded, (10) gives vanishing expected truncation error on finite labels as $C\to\infty$, and the extra-symbol error vanishes as well. Applying the same argument to differences of truncations gives finite mean entropy in the limit. The moment convergence follows by (14) with an arbitrarily large exponent.

If $a\to\infty$ with $a=o(m)$, then
$$
       \mathcal H(\pi_M)=(1-\delta_M)\,\frac12\log(m/a)
                    +\frac12\log(2\pi e)-1+\frac{\gamma_{\rm E}}2
                    +o_{L^p(M)}(1) .                               \tag{15}
$$
Here $\gamma_{\rm E}$ is Euler's constant. Indeed $p_*\sim\sqrt{a/m}$. Apply (3) to bounded two-sided truncations of the logarithm. Removing the extra symbol in these tests has vanishing cost since $\delta_M\to0$ in probability. By (10) the truncation errors on the finite labels tend uniformly to zero in $L^p(M)$. The limiting constant is $-\mathbb E\log(\phi(G)(L_-+L_+))$. The variable $(L_-+L_+)^2/4$ has the gamma distribution of shape $3/2$ and unit scale. Thus $\mathbb E\log(L_-+L_+)=\log 2+\frac12\psi(3/2)=1-\gamma_{\rm E}/2$ by the gamma recurrence and duplication identities.

In (14) and (15) one can drop the factor $1-\delta_M$ with an additional $o_{L^p}(1)$ error whenever $\log R\ge m^\epsilon$ for fixed $\epsilon>0$. For (15) it already suffices that $\log R\ge(\log m)^\epsilon$. Indeed the global Grid argument of LV (9) bounds $\mathbb E\delta_M\ll_B(\log\min(R,X))^{-B}$ for each $B>0$, using just the landing assertion. Use $\delta_M^p\le\delta_M$ and take $B$ sufficiently large.

With the stronger input [Deadline](CollatzDeadline.md) (2), the factor can in particular be dropped in (15) for a given $p$ whenever $(\log m)^p=o(R^{.08103})$. This follows by the same argument from $\mathbb E\delta_M\ll R^{-.08103}$. Without extra hypotheses, normalizing the finite part of each histogram to mass one gives the entropy in (15) with the factor dropped and error $o_{\Pr}(1)$, using any fixed convention if the finite part is empty. Indeed the original entropy equals the binary entropy of $\delta_M$ plus $1-\delta_M$ times that conditional entropy, and $\delta_M\to0$ in probability.
