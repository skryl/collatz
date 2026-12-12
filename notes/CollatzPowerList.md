# A marked law for the normalized powers of three

Use [Window profile](CollatzWindowProfile.md) (WP) and [Fair pairs](CollatzFairPairProof.md) (FP). Write $T(2u)=u$ and $T(2u+1)=3u+2$. On success let $L_1(n)$ be the first shortcut time at one and $P(n)$ the number of odd departures before then. Use $\dagger$ for failure. Denote the natural success density by $h>0$. Set
$$
        \alpha=\log_2 3,\quad d=1-\alpha/2,\quad
        \sigma_0=\frac1{2d^{3/2}},\qquad p_j=\lfloor\alpha j\rfloor .
$$
For integer $L\to\infty$, draw $b$ uniformly on $1,\ldots,2^L$ and put
$$
     Y_j(b)=\left\lfloor4b\,3^j/2^{p_j}\right\rfloor .
$$

## 1. The list test

At each index $0\le j\le J$ choose a positive integer $y_j$ with
$$
     |y_j-Y_j(b)|\le R,\qquad \log(2+R)=o(\sqrt L),\qquad
     J/\sqrt L\to A\in [0,\infty).
$$
In particular one can add $2$ or $3$ to select a unit modulo three. The conclusions hold for **any** selection, even one that uses the actual trajectories. The estimates below explaining this uniformity hold simultaneously over the available choices. Let $K_L$ be a deterministic nonempty subset of the indices, with $K_L/\sqrt L$ tending in Hausdorff distance to a nonempty compact set $K\subset[0,A]$.

Start coalescing Brownian motions of variance rate $\sigma_0^2$ from $K$ through time one. Write $B_u$ for the final position from $u$. Independently mark each distinct survivor successful with probability $h$. One may use a fixed countable dense set in $K$ throughout, including its isolated points and both endpoints, as in WP. Use the closure of its marked graph when taking compact sets.

**Theorem.** For the selected list,
$$
     \Pr\{\text{no success at any }j\in K_L\}
       \ \longrightarrow\ \mathbb E(1-h)^{|\{B_u:u\in K\}|}.       \tag{1}
$$
In particular the full list gives precisely $\Psi_h(A)$, the [miss profile](CollatzOverview.md) for a Brownian interval of length $A$. Any net of $[0,J]$ of mesh $o(\sqrt L)$ gives the same limit, even if the net is chosen after seeing the trajectories.

For any fixed choice of clock $\tau=rL_1+sP$ with $(r,s)=(1,0),(0,1),(1,1)$, put
$$
     c=(r+s/2)/d,\qquad \chi=r\alpha+s.
$$
With a deadline $k$ satisfying $(k-cL)/(\chi\sqrt L)\to t\in[-\infty,\infty]$, replace the limit in (1) by
$$
 \mathbb E(1-h)^{|\{v:\exists u,\ (u,v)\in\mathcal G,\ v-u\le t\}|}, \tag{2}
$$
where $\mathcal G$ is the closure of the graph of $u\mapsto B_u$ on that dense set before marking. As usual $0^0=1$. In particular the score for an individual starting point is the **displacement** $B_u-u$.

The stronger convergence behind (1)–(2) records the exact pairs
$$
                (p_j+L_1(y_j),\ j+P(y_j))                           \tag{3}
$$
on successes and the single symbol $\dagger$ on failures. For each distinct successful pair keep the centered second coordinate, subtracting $L/(2d)$ and dividing by $\sqrt L$. Keep also its nonempty compact set of indices $j/\sqrt L$. The resulting finite collection converges jointly to the distinct successful survivor positions $v$ and their compact sets $\{u:(u,v)\in\mathcal G\}$. Keep the union of the failed index sets as well, with the empty set isolated. We mean convergence of the cardinalities and of the coordinates after sorting by successful score, with Hausdorff distance on the nonempty compact sets. The limiting positions are distinct, so the tie convention for ordering these pairs is immaterial. In probability tending to one, either coordinate in (3) or their sum gives the same equality partition and ordering on successes.

For the full list the normalized counting measures $L^{-1/2}\sum_j\delta_{j/\sqrt L}$ on the separate classes can also be included. Their limits are Lebesgue measure restricted to the indicated subsets. In particular for $A>0$ the probability of at least one success but fewer than $\epsilon_L\sqrt L$ successes tends to zero whenever $\epsilon_L\to0$. Counting also before the deadline has the analogous property.

## 2. An exact alignment

Work first on the octave $[2^x,2^{x+1})$, $x=L-i$ with $i$ a fixed positive integer. The case $[1,2^L]$ follows by summing finitely many such octaves, including the negligible top endpoint and then letting the omitted fraction tend to zero. All choices $Y_j+e$, $|e|\le R$, are then positive. Use all of them at once.

Take $m=\lceil C\sqrt L\rceil$ with $C>\alpha A+3$ and expose the first $m$ low bits of $b$. Put $Z=\lfloor b/2^m\rfloor$, a fresh integer uniform on the octave of rank $z=x-m$. At position $j$ spend $t_j=m+2-p_j$ steps. The lift $b\mapsto b+2^m$ adds exactly $2^{t_j}3^j$ to each $Y_j+e$. Thus for the odd count $q_{j,e}$ on this segment,
$$
        T^{t_j}(Y_j+e)=3^{g_{j,e}}Z+c_{j,e},\qquad
           g_{j,e}=j+q_{j,e},\qquad |c_{j,e}|\le \exp(O(\sqrt L)).    \tag{4}
$$
The counts and constants are prefix-measurable. The bound follows directly from the affine formula. No visit to one occurs by these times since the inputs start above $2^x$ and at most halve per step. The charged pairs are exactly
$$
    (m+2+L_1(w),\ g_{j,e}+P(w)),\qquad w=3^{g_{j,e}}Z+c_{j,e},       \tag{5}
$$
when $w$ succeeds.

For each $j$ with $p_j\ge2$, the integer $Y_j$ modulo $2^{t_j}$ is uniform under this prefix. In fact conditional on the low $p_j-2$ bits of $b$, the other bits in the prefix multiply by the odd stride $3^j$. If $p_j<2$, the law instead has density bounded by four relative to uniform. Adding any fixed offset preserves the density bound. By the parity bijection, binomial concentration, and a union bound over the $\exp(o(\sqrt L))$ possibilities,
$$
           \max_{j,e}\left|\,g_{j,e}-(m+2)/2-dj\,\right|
                                         =o_{\Pr}(\sqrt L).        \tag{6}
$$

For each $j$, FP §4 gives expected number of distinct charge-state pairs in (4) at most
$$
                        O\left(1+\frac{\log(2+R)}{\sqrt{t_j}}\right).
$$
Indeed its estimate depends only on the $t_j$-bit period, here sampled with density at most four. Its minimum time restriction holds since $t_j\gg\sqrt L$. Thus the expected total is $o(L^{3/4})$. With probability tending to one we have at most $z$ distinct states of the form (4), satisfying the size hypotheses of WP Theorem 2 and the growing-family extension. Multiple occurrences of a charge-state pair give identical records (5).

## 3. Limit of the marked graph

By (6), uniformly over the family,
$$
     \frac{g_{j,e}}{d\sqrt z}
         =\frac{m+2}{2d\sqrt z}+\frac j{\sqrt L}+o_{\Pr}(1).
$$
Apply WP Theorem 2 conditionally on the prefix to any fixed list of representatives with limiting $j/\sqrt L$. Its score uses $z/(2d)$ as center. Replacing that center by $L/(2d)$ in (5) subtracts $(m+i)/(2d\sqrt L)$ on our scale, canceling the first term on the right above up to $o(1)$. Translation invariance therefore gives the stated Brownian starts. The shortcut and sum coordinates follow in the same way or by WP (6), giving on any successful representative with limiting score $v$
$$
       \frac{\tau(y_j)-cL}{\chi\sqrt L}
                    \ \Longrightarrow\ v-u,\qquad u=\lim j/\sqrt L,       \tag{7}
$$
jointly with the score, since $rp_j+sj=\chi j+O(1)$. The finite comparison uses exact equality of (5), including its ordering conclusion on every successful coordinate.

Here are the details for passing to the growing list. Divide the range of $u=j/\sqrt L$ into cells of length at most $\xi$, in number $O(1+1/\xi)$, choosing boundaries outside $K$ or not endpoints of complementary gaps or isolated points of $K$. We require no exclusion at the two outer ends. In each occupied cell of $K_L/\sqrt L$, the leftmost and rightmost positions converge to the corresponding extremes of the limiting cell, using its closure. By (6) a least and greatest charge of all the choices (4) in that cell have these same limits. With probability at least $1-O(\xi^2)-o(1)$, **every** record there agrees with a record of one of these two representatives. Indeed use the growing-family assertion after WP Theorem 2. Its proof requires only $O(\xi)$ charge diameter in scaled units in each of $O(1+1/\xi)$ groups, and this holds here. If a common state appears in two cells one can keep it once in each, since the preceding bound used the sum over all $j$. The estimate is uniform after fixing $\xi$.

Moreover on a fixed sequence of positions tending to one limit, even all choices of $e$ over any shrinking neighborhood of this sequence have identical records with probability tending to one. This follows by the same argument with just one group, whose diameter now vanishes, and the finite-list comparison of its two extremes. First bound the diameter by any fixed $\epsilon$ and then send $\epsilon$ to zero. Thus each retained extreme record is realized under every allowed offset policy at the corresponding limiting cell endpoint up to $o(1)$ in position. For the full grid, every adaptive net of a prescribed mesh tending to zero in scaled units has this property too. One uses a shrinking deterministic neighborhood large enough to contain both the random extreme with high probability and at least one net point.

On the Brownian side take a countable dense subset containing these cell extremes for a sequence of meshes tending to zero. Almost surely there are finitely many survivors at time one, and also at time $1/2$, by the finite-grid bound of WP and monotone convergence. The analogous two-extreme approximation has error probability $O(\xi^2)$ by WP, first on finite refinements and then simultaneously on the countable set. No additional fixed countable set of starting points affects the limiting graph, by reflection and approximation of each added point from the original set. Consequently the retained finite records recover the cardinalities except on the stated errors and approximate each index set in Hausdorff distance to $O(\xi)$, on both sides. This proves the joint convergence, including the version for adaptive nets of the full list.

For the counting measures on the full list, cells with two different extreme records cost expected total scaled length $O(\xi)$ in the limit because each Brownian pair at span $\le\xi$ differs with probability at most $2d^{3/2}\xi/\sqrt\pi$. Every other cell is uniform in record off the preceding exceptions, proving the measure assertion. Each Brownian survivor on the full interval of positive length then has positive-length preimage almost surely. In fact each point of the dense countable set shares its survivor with sufficiently close points of that set on both available sides, by reflection and order preservation. This also proves convergence of each record's normalized multiplicity to a strictly positive value on its presence.

## 4. Deadlines and consequences

For any point giving the same charged pair, recovering each actual clock from it requires just subtracting $rp_j+sj$. Therefore (7) holds uniformly over each compact record graph in the sense of distribution of the corresponding graphs. To pass to (2), no surviving class has minimum displacement exactly a prescribed finite $t$, almost surely. Indeed at time $1/2$ condition on the finitely many particles and the starting locations they represent. Drive them thereafter by independent Brownian motions, following one fixed priority driver at each collision. The average of those driving motions is independent of all centered motions and translates the final positions by one common nondegenerate Gaussian. Which drivers merge and the sets of starting positions attached to each final particle are unchanged by this translation.
This proves the continuity needed for (2). For $t=\pm\infty$ use tightness of the extrema on the successful graphs. For an interval $[0,A]$ with $A>0$, a survivor whose minimum displacement is strictly below $t$ has a positive length of positions beating the deadline, by order preservation and closure from the dense set. Its boundary in that preimage at exact displacement $t$ has length zero. Thus the normalized counts before deadline converge by the counting-measure assertion and the probability of positive but $o(\sqrt L)$ counts tends to zero.

For every fixed $A$, even a single sequence of tests as in §1 with vanishing miss probability on a subsequence suffices for the Collatz conjecture. Indeed $h<1$ gives strictly positive probability in (1) because the survivor count is finite. Use the [density criterion](CollatzNaturalDensity.md). Conversely the conjecture gives zero misses without a deadline at every size. With a deadline, any $t\to+\infty$ in the normalized units of (2) still gives the equivalence, as does any fixed clock coefficient larger than the center $c$. At a fixed finite $t$ even $h=1$ leaves strictly positive miss probability, by the same common Gaussian translation. These tests do not establish the vanishing itself.

## 5. Other angles and other labels

The results on an octave extend to $b=2^{x+\theta}$ with $\theta$ distributed according to **any fixed absolutely continuous probability** on $[0,1)$. They also apply on any subinterval of fixed positive relative length there. To see this, first pass from integer to real $b$ uniform on the octave by taking its floor. The change in all $Y_j$ is bounded by eight and is covered by the simultaneous offset version. Any events of probability $o(1)$ remain negligible under uniform angle by the bounded density ratio.

Under the shift $\theta\mapsto\{\theta+\alpha\}$ put $p=\lfloor\theta+\alpha\rfloor$. The new unrounded argument for position $j$ is exactly $2^{p_{j+1}-p_j-p}$ times the old argument for position $j+1$. One may make this relation exact on the rounded inputs too, by doubling the smaller whenever the factor is $2$ or $1/2$ and using identical inputs at factor $1$. This changes a bounded offset only by $O(1)$. Doubling a positive start adds one shortcut step and no odd charge before reaching one. Thus the new charged records agree with the old shifted ones after subtracting the common pair $(p,1)$. The offset uniformity in §3 allows this choice at the level of the whole graph. Precisely, any two permitted policies on the same indices have with probability tending to one identical *sets* of charged records and differences in each record's index sets going to zero in Hausdorff distance in probability. For the full list their counting measures also agree up to vanishing weak error. These statements follow from the same extreme comparison applied jointly to all choices. They hold also for the two index sequences $K_L$ and $K_L+1$ by using their union, since corresponding indices in the two lists differ by one. The common record correction vanishes on the normalized score scale.

Consequently every bounded Lipschitz test of the limiting data changes by $o(1)$ in $L^1$ under this angle shift. Each fixed nonzero Fourier coefficient of the test as a function of $\theta$ tends to zero by irrationality of $\alpha$. Approximate each fixed density by trigonometric polynomials in $L^1$. This transfers the same limit from uniform real $b$, which has angular density $(\log 2)2^\theta$, to every asserted sampling law. The restriction to bounded offsets in the exact doubling argument loses nothing since all permitted policies agree asymptotically with that choice.

For any fixed binary invariant label of natural mean $h$, all the conclusions involving only the labels hold with that parameter. Use the label version in [Critical sets](CollatzCriticalSets.md) §3 and the same preterminal extreme comparison in §3 here.
The fixed-list law of labels follows by applying the joint miss formula on every subcollection and using inclusion-exclusion. At the degenerate means $0,1$ use the one-point law directly. Equal states before any possible visit give identical labels, so the simultaneous and weighted conclusions apply. A failure here means simply label zero, with no arrival-clock assertion.

## 6. The whole list and a single interval on the same sample

There is a coupling stronger than equality of limiting miss probabilities. Write
$$
  U=\frac1{\kappa-\alpha},\qquad u_0=\frac1{2d}
$$
with $\kappa$ the constant of [Full entropy](CollatzFullEntropy.md), so $0<u_0<U$. Fix $A>0$, $J/\sqrt L\to A$, and use
$$
      B=A/U,\qquad \log_2 D\sim B\sqrt L,\qquad
      j_*=\lfloor Bu_0\sqrt L\rfloor .
$$
Replace the list by the **single interval**
$$
                       [Y_{j_*},Y_{j_*}+D).
$$
Charge every member of this interval at $j_*$, meaning that a record $(L_1,P)$ is changed to $(p_{j_*}+L_1,j_*+P)$ as in (3).

With probability tending to one, the two collections have exactly the same **set** of integer charged records, including any failure symbol. This holds simultaneously for every selection in §1 on the full list or a shrinking net. In fact fix any $0<\lambda<1/3$, and define at common date $t=\lfloor\lambda L\rfloor$
$$
       R_t(j,n)=\left(T^{t-p_j}n,\ j+N_{t-p_j}(n)\right),          \tag{8}
$$
where $N_i$ counts odd departures. With probability tending to one,
$$
     \{R_t(j,y_j):0\le j\le J\}
         =\{R_t(j_*,Y_{j_*}+e):0\le e<D\}.                        \tag{9}
$$
There are no multiplicities in (9). The first-visit conclusion follows because no hit was possible before these dates on any of the fixed octaves for large $L$. In particular the same event handles **all** invariant labels simultaneously, with no density assumption. It also permits common charged deadlines without a continuity argument.

More generally take an index subset as in §1 with limiting set $K$, and at **every** such index take all the offsets $0\le e<D$ with $\log_2D/\sqrt L\to B>0$, allowing arbitrary fixed $B$. Associate to the resulting collection the compact sum
$$
                              K+B([-u_0,U-u_0]).                  \tag{10}
$$
For the list with subcritical offsets in §1, associate $K$ itself. Any fixed finite number of collections with the same associated set give exactly the same set in (8) with probability tending to one. One can use a union of a fixed number of collections by taking the union of the associated sets. The common value in (9) follows by checking (10) for $K=\{Bu_0\}$.

To prove this, use the same prefix through (4), increasing $C$ as necessary. Set $w=\log_2 D$. In a window of $D$ offsets at any index, the set of positions
$$
                z_{j,e}=\frac{g_{j,e}-(m+2)/2}{d\sqrt L}
$$
has Hausdorff distance tending to zero in probability from
$$
                     j/\sqrt L + B[-u_0,U-u_0],                  \tag{11}
$$
**uniformly and simultaneously** over these indices. We supply details of the error needed to take this union.

Take $t_j\ge \lceil44\log D\rceil$ by choosing $C$ large, also ensuring the FP §4 class estimate and $t_j\le C'\sqrt L$. For one index use a uniform input modulo $2^{t_j}$, paying at most the density factor four as in §2. At $M=\lceil44\log D\rceil$ the lower inclusion in [Early range](CollatzEarlyRange.md) has failure probability exponentially small in $w$ at every fixed tolerance. For finitely many net points choose witnesses by their prefixes. Continuing to $t_j$ perturbs each centered count $N_i-i/2$ by $o(w)$ in probability with exponentially small tail at each fixed tolerance, by fair binomial increments.

For the upper inclusion, use the identification of $\kappa$ by Full entropy to get an exponential bound as well. Stop each path at the first depth $i-\alpha N_i\ge w$. If all have stopped by $M$, a stop of count $q$ has $i=\lceil w+\alpha q\rceil$. For $q\ge (U+\epsilon)w$, the union bound for observing this count at this time on any path is at most
$$
      D 2^{-i}\binom iq
          \le 2^{q(H(i/q)-\alpha)},\qquad
        H(v)=v\log_2 v-(v-1)\log_2(v-1).
$$
It is exponentially small since $i/q\le \alpha+1/(U+\epsilon)+O(1/w)<\kappa$ by a fixed margin and $H(\kappa)=\alpha$. Sum over $q\le M$. A missing stop at $M$ on any path has exponentially small probability by the binomial estimate at $M$ in Early range §2. At the stopping dates there are only $O(M^2)$ representatives by the record-intercept argument of FP §4, since for each $i$ all stopping values lie in an interval of length $O(1+i)$ at a fixed count. Use each stopping prefix separately when continuing to $t_j$. Binomial concentration on this polynomial number of representatives shows, up to exponentially small probability at each fixed tolerance, that the final centered counts lie within that tolerance times $w$ of
$$
               [-w/2,\ dUw-w/2].
$$
Together the estimates give (11) by the identity $j-p_j/2=dj+O(1)$. The exponentially small probabilities permit a union over all $O(\sqrt L)$ indices. Furthermore FP §4 bounds the expected number of distinct charged pairs at the end of the short prefix by $O(L^{3/4})$ on the whole collection, as in §2.


Now apply the two-extreme approximation of §3 to the union of all collections. This time test equality in (8) instead of equality of final records. Specifically, the proof of WP Theorem 2 following [Critical sets](CollatzCriticalSets.md) §3 gives agreement before (8) with error $O_\lambda(\xi^2)+o(1)$ by using comparison horizon $y'=\lambda L/2$ in the fair-bit estimates there, first through a small fraction of $y'$ then an additional $y'/8$ steps. The hypotheses hold with a changed constant since $y'\asymp L$ and we have $o_{\Pr}(L)$ distinct pairs. All necessary fair bits are available. Equal states with equal charge persist to (8). A fixed finite list of pairs at positions with differences tending to zero also agrees by that date with probability tending to one, directly by FP after a burn of $O(\sqrt L)$ steps as in the proof of WP Theorem 2.

In each cell select a least and greatest charge of the union. Each such position is within $o_{\Pr}(1)$ of a position in each of the individual collections by (10)–(11). These matches may all be chosen **on the prefix**. Thus every selected extreme is represented by every collection in (8) with probability tending to one at fixed mesh. For subcritical offsets or shrinking nets with arbitrary policies, use all choices near each matched position as in §3, since the diameters there vanish. Sending the mesh to zero proves the same-set assertion.


### 6.1 Sharpness for exact sets

Different associated compact sets cannot give (9) with probability tending to one. In fact the joint law of the **sets of successful charged records** of a fixed finite number of collections, retaining their exact coincidence pattern and rescaling their scores, is the marked Brownian survivor rule applied on the union of their associated sets, with each set observing just its own survivors. Include also the common failure symbol when present in the corresponding collection. Indeed (11) gives Hausdorff convergence on the prefix. Use fixed meshes adapted to these finitely many compact sets as in §3, keeping the two extremes separately per collection and comparing their joint law by WP. The same proof gives the assertion for any of the allowed choices in §1.

If a point lies in one compact set and not the other, it has a positive distance from the latter. The Brownian path started at that point can stay separate from the nearest paths of the latter set on either side through time one with positive probability, e.g. by keeping at most three independent paths in disjoint small tubes. Use any dense lists containing the indicated points. By order preservation this separates it from the entire second set. With probability $h>0$ this extra survivor succeeds. The equality of successful charged sets therefore fails with probability bounded away from zero, and the same must be true in (8). If one set strictly contains the other and $h<1$, the joint miss probabilities differ strictly too, since all finitely many survivors of the smaller set can then fail while the extra one succeeds. Thus a full list and a window at a single index with parameters as in (9) have uniquely matched limiting width and center among the choices (10).


## 7. A one-bit test on aligned anchors

Now require $A>0$, $J/\sqrt L\to A$ and use the specific unit adjustment
$$
                 y_j(b)=a(Y_j(b)),\qquad
                 a(y)=
                    \begin{cases}y+2&3\nmid(y+2),\\ y+3&3\mid(y+2).\end{cases}
$$
Let $\mathcal M(b)$ mean **no** success on the full list, either ever or by an ordinary deadline $k_L$ with $(k_L-3L/(2d))/\sqrt L\to+\infty$. This includes $9L$ and the [finite test](CollatzPowerTest.md) at $\lfloor7.23(L+5)\rfloor$. Fix $B>\alpha A$, let $s=\lfloor B\sqrt L\rfloor$, and draw $b$ uniformly from the positive multiples of $2^s$ through $2^L$. Set
$$
       v_L=2^{\max(0,\lfloor\log_2\log_2 L\rfloor-10)}.
$$
Thus $v_L\to\infty$ and $v_L\le(\log_2 L)/1024$ eventually. For large $L$ the two samples $b$ and $b+v_L$ differ in exactly one binary digit. The possible overflow at the last anchor has negligible probability.

**Theorem.** On this sampling law
$$
     \Pr(\mathcal M(b))\to\Psi_h(A),\qquad
     \Pr(\mathcal M(b+v_L)\setminus\mathcal M(b))\to0.             \tag{12}
$$
If there is any counterexample to Collatz, then
$$
 \liminf\Pr(\mathcal M(b)\setminus\mathcal M(b+v_L))
   \ \ge\ \Psi_h(A)h\operatorname{erf}\left(
           \sqrt d\left(\frac1{\log_2(10/3)}-\frac12\right)
                                                  (B-\alpha A)\right)>0 .   \tag{13}
$$
Consequently equality of the two miss probabilities up to $o(1)$, even along one subsequence, is equivalent to the conjecture. So is a vanishing probability of different test outcomes. The general stability in §§1–3 for unrestricted anchors does not give this estimate on the aligned anchors.


### 7.1. Sampling every small root

Write $v=v_L$. The list of small roots $a(Y_j(v))$ attains each value in
$$
                 E_v=\{a(r):4v\le r<8v,\ r\in\mathbb Z\}
$$
in every interval of $\lceil L^{1/4}\rceil$ consecutive indices for all sufficiently large $L$. Indeed the set giving a fixed floor $r$ is a half-open angular interval of length $\log_2((r+1)/r)>1/(10v)$. By the pigeonhole principle choose $1\le q\le100v$ with $0<\|q\alpha\|\le1/(100v)$. Also $\|q\alpha\|\gg 3^{-q}$ by comparing the distinct integers $3^q$ and $2^{\operatorname{round}(q\alpha)}$. A run of $O(v3^{100v})=o(L^{1/4})$ consecutive rotations suffices to hit every interval, by using just the steps spaced $q$ apart. This proves the claim.

In particular the power of two $8v$ occurs, using $r=8v-2$. If $h<1$, some failing root $z\in E_v$ occurs as well. To see this use any failed odd integer $n$ with
$$
                         4v+2\le 3n+1\le8v+1.
$$
Such $n$ exist for large $v$ since the failed odd starts have natural density $(1-h)/2$ by doubling. Now $z=3n+1$ fails and belongs to $E_v$ by the floor $r=z-2$.

### 7.2. The aligned prefix

Write $b=2^s Z$. Since $s>\alpha J$ eventually, the unadjusted $Y_j(b)$ is a multiple of $3$ for every $j\ge1$. Thus on the unshifted list the added offset is $2$, and on the shifted list the initial input is exactly
$$
        y_j(b+v)=2^{s+2-p_j}3^j Z+a(Y_j(v)) \quad (j\ge1).        \tag{14}
$$

At $j=0$ use both possible offsets $2,3$ on the baseline. Both reach one. For the shifted list only the entries at $j\ge1$ are needed to prove the bounds. The counterpart of (4) with $m=s$ holds deterministically, with the charge for an input of the form (14) given by
$$
    g=j+N_{s+2-p_j}(a(Y_j(v))).
$$
For the baseline the charge uses the added offset instead as the small root. The constants in the final states in (4) are bounded by $\exp(O(\sqrt L))$ by the affine formula. All arguments may again be made on fixed octaves, with $Z$ uniform. No assumption about convergence is needed to obtain the alignment.

Use the positions
$$
                    u=\frac{g-(s+2)/2}{d\sqrt L}
$$
as in (11). On the baseline these are $j/\sqrt L+o(1)$ uniformly, since from either $2$ or $3$ the count after $l$ steps is $l/2+O(1)$. Both choices at $j=0$ have the same charged record with probability tending to one by FP. For the shifted entries with small root $8v$ the count error relative to half the length is $O(\log(2+v))$, hence those entries alone also give a dense net of $[0,A]$ in positions. Apply the common-suffix comparison of §§3 and 6 to these deterministic charges. Thus the baseline and that sublist have the same charged record sets up to probability $o(1)$, and their common eventual miss probability tends to $\Psi_h(A)$. This proves (12) for eventual misses.

For a failing small root $z$, every odd input on its trajectory is at least three. At an odd step the size multiplier is therefore at most $(10/3)/2$, and at an even step exactly $1/2$. Positivity at time $t$ implies
$$
                    N_t(z)\ge\frac{t-\log_2 z}{\log_2(10/3)} .
$$
Take this root on the shifted list with $J-\lceil L^{1/4}\rceil\le j\le J$. Its corresponding position is at least
$$
    A+\Delta-o(1),\qquad
    \Delta=\left(\frac{1}{\log_2(10/3)}-\frac12\right)
                                      \frac{B-\alpha A}{d}>0.
$$
Indeed $j/\sqrt L\to A$, and $s+2-p_j=(B-\alpha A+o(1))\sqrt L$. The position is bounded, so pass to a subsequential limit $u_*\ge A+\Delta$. The probability of a miss at the baseline sublist **and** the additional point converges along this subsequence to the Brownian miss probability for $[0,A]\cup\{u_*\}$, by the same comparison.

This last probability is at most
$$
                     \Psi_h(A)\big(1-h\operatorname{erf}
                                         (d^{3/2}\Delta)\big).
$$
Indeed on a finite grid in $[0,A]$ containing $A$, the conditional chance that all marks fail equals $1-h$ times a product of factors $1-hI$ for the successive gaps, where $I$ indicates that the two endpoints have not coalesced. The [negative association](CollatzNegativeGaps.md) of the indicators bounds the contribution of the last factor by its unconditional mean, which has the stated bound by reflection. Pass to dense grids. Subtracting from the baseline miss probability proves (13).

For the indicated deadlines, every collection used here has bounded positions and $O(\sqrt L)$ labels. Thus all successful records have ordinary arrival times at most $cL+O_{\Pr}(\sqrt L)$ simultaneously, by the two-extreme argument of §3 and WP on a fixed finite list. Here $c=3/(2d)<7.23$. Include if desired both possibilities for the shifted $j=0$ root, whose charge is also bounded on the same scale. This proves the same statements at the finite deadline. In the absence of counterexamples both deadline miss probabilities tend to zero, which completes the equivalences.

## 8. Sharp depth for a fixed bit

Keep the adjustment $a$, the aligned sampling law and $A>0$ from §7. Now $B\ge0$ is arbitrary, $s=\lfloor B\sqrt L\rfloor$, and $v=2^k$ is fixed, $k\ge0$. We use the lists **from $j=1$ through $J$**, so every index has the factor $3$ in (14) when that formula applies. Write $\mathcal M_+$ for missing on this list, ever or by an ordinary deadline as in §7. Put
$$
 \rho_v=\max_{z\in E_v}\limsup_{l\to\infty}\frac{N_l(z)}l,
 \qquad
 B_c(v)=
 \begin{cases}
     +\infty &\text{if every }z\in E_v\text{ visits one},\\
     \min\{\alpha A,\,dA/(\rho_v-1/2)\}&\text{otherwise}.
 \end{cases}
$$
The denominator in the second case is strictly positive by §7.2.

**Theorem.** The following are equivalent.

* $B\le B_c(v)$.
* With probability tending to one the two lists at $b$ and $b+v$ give identical sets in (8) for a given $0<\lambda<1/3$.
* With probability tending to one the sets of charged records (3), including any failure symbol, are identical.
* $\Pr(\mathcal M_+(b)\mathbin{\triangle}\mathcal M_+(b+v))\to0$.
* $\Pr(\mathcal M_+(b+v))\to\Psi_h(A)$.

For every $B$, with probability tending to one each baseline set in the second and third conditions is contained in its shifted counterpart. We have
$$
 \Pr(\mathcal M_+(b))\to\Psi_h(A),\qquad
 \Pr(\mathcal M_+(b+v)\setminus\mathcal M_+(b))\to0.
$$
When $B>B_c(v)$, put
$$
    \Delta_v(B)=
    \frac{B(\rho_v-1/2)+(1-\alpha\rho_v)_+\min(A,B/\alpha)}{d}-A .
$$
Then $\Delta_v(B)>0$ and
$$
 \limsup_{L\to\infty}\Pr(\mathcal M_+(b)\setminus\mathcal M_+(b+v))
   \ge \Psi_h(A)h\operatorname{erf}(d^{3/2}\Delta_v(B))>0.       \tag{15}
$$
For $B>\alpha A$ and at least one failing root in $E_v$, the lower bound (13) on the **liminf** holds too.

### 8.1. Partial alignment

Use the octaves of §2 and expose the $m$ low bits of $b$, where $m=\lceil C\sqrt L\rceil$ for $C>B+\alpha A+3$. After $m+2-p_j$ steps the two lists have the common form (4). Indeed each further unit of $Z=\lfloor b/2^m\rfloor$ adds $2^{m+2-p_j}3^j$ to the input before adjustment, preserving the adjustment rule since $j\ge1$. We use the corresponding positions $(g-(m+2)/2)/(d\sqrt L)$.

For $p_j\le s+2$ use (14), with $z_j=a(Y_j(v))$ on the shifted list and $z_j=2$ on the baseline. After $l_j=s+2-p_j$ steps we have the integer
$$
                3^{j+N_{l_j}(z_j)}(b/2^s)+T^{l_j}z_j.
$$
The next $m-s$ steps have a fair binomial count at each site, since $b/2^s$ has that many free low bits and the stride is odd. Thus the positions, up to a uniform $o_{\Pr}(1)$, are
$$
        u_j=\frac j{\sqrt L}+
                    \frac{N_{l_j}(z_j)-l_j/2}{d\sqrt L}.          \tag{16}
$$
For $p_j>s+2$, condition on the low $p_j-s-2$ bits of $b/2^s$. The remaining $m+2-p_j$ free bits add odd multiples in stride $3^j$ to the floor before adjustment. Even the adjustment is fixed by the conditioning. Hence at each such index we have the corresponding binomial law for the full initial segment, giving positions $u_j=j/\sqrt L$ up to the same errors. In both ranges a binomial tail bound and a union over $O(\sqrt L)$ indices suffice.

The baseline positions therefore converge in Hausdorff distance to $[0,A]$. The shifted positions include a net of the same interval up to vanishing errors. Indeed use $z_j=8v$ in (16), available at bounded gaps by §7.1 for fixed $v$, and use all the remaining indices with $p_j>s+2$. If the first range has bounded length, omitting all of it costs $o(1)$ in scaled mesh. The deterministic shifted approximants $u_j$ are bounded, with minimum at least $-o(1)$ since $2N_l(z)\ge l-\log_2 z$ by positivity and the odd-step multiplier bound $2$.

The comparison of §§3 and 6 now gives the claimed inclusions and baseline miss limit. Indeed the indicated shifted sublist has the same set in (8) as the baseline up to probability $o(1)$. For both lists every success meets the ordinary deadline with probability tending to one by §7.2.

### 8.2. Extremal positions

For any $\epsilon>0$, uniformly in the finite root set $E_v$,
$$
     N_l(z)\le(\rho_v+\epsilon)l+O_{\epsilon,v}(1).
$$
Use this in (16) and maximize the resulting affine upper bound on $0\le j/\sqrt L\le\min(A,B/\alpha)+o(1)$. Sending $\epsilon$ to zero gives
$$
  \limsup_{L\to\infty}\max_{1\le j\le J}u_j
      \le \max\left\{A,\,
      \frac{B(\rho_v-1/2)+(1-\alpha\rho_v)_+\min(A,B/\alpha)}d\right\}. \tag{17}
$$
The right side equals $A$ exactly for $B\le B_c(v)$, including the all-success case where $\rho_v=1/2$. Then the shifted positions converge to $[0,A]$, so agreement in (8) follows by §6.

Otherwise take a maximizing root $z$ and lengths $r_i\to\infty$ along which $N_{r_i}(z)/r_i\to\rho_v$. When $\rho_v\ge1/\alpha$, take a fixed index $j\ge1$ with $z_j=z$ and choose $L$ nearest to $(r_i/B)^2$. This makes $l_j=r_i+O(1)$ and attains the upper bound in (17) along this subsequence. For $\rho_v<1/\alpha$ the strict excess requires $B>\alpha A$. Choose $L$ nearest to $(r_i/(B-\alpha A))^2$ and take $j=J-O_v(1)$ with $z_j=z$. Now $l_j=r_i+o(r_i)$, again attaining (17), since counts change by at most one per step.

Consequently the baseline and this one shifted point give the bound (15) by exactly the negative association argument in §7.2, using the shifted sublist representing the baseline. Here $h<1$ since a failing root exists. In particular agreement of sets in (3) or (8) cannot hold in probability. For $B>\alpha A$ with any failing root, the last-index argument of §7.2 applies at every $L$ as well, proving the stated liminf bound. This completes the proof.

## 9. A growth interpretation of the boundary

Let
$$
    \Lambda=\sup_{n\ge1}\limsup_{l\to\infty}
                                \frac{\log_2 T^l n}{l}.
$$
Then the boundary for agreement at **each fixed bit** is
$$
  \inf_{k\ge0} B_c(2^k)=
      \begin{cases}
       +\infty & \text{if all starts reach one},\\[2pt]
       \displaystyle\frac{\alpha A}{1+\Lambda/d}&\text{otherwise}.
      \end{cases}                                            \tag{18}
$$
In particular at $B=\alpha A$ the agreement for every fixed bit, in any of the senses of §8, is equivalent to **subexponential growth of every positive orbit**. The limit in probability is taken for each bit separately. This does not assert uniformity over varying bit positions.

To prove (18), use the identity
$$
  \log_2 T^l n=\log_2 n+\alpha N_l(n)-l+
  \sum_{\substack{0\le i<l\\T^i n\text{ odd}}}
                   \log_2\left(1+\frac1{3T^i n}\right).
$$
For a nonrepeating orbit the sum is $O(\log(2+l))$ by distinctness of the summands' positive integer arguments $T^i n$. For an eventually periodic orbit the growth rate is zero and the limiting odd frequency is strictly below $1/\alpha$ by the strictly positive correction on the period. In particular $0\le\Lambda\le\alpha-1$.

The sets $E_{2^k}$ cover every integer $\ge6$ prime to three by taking the floor argument $r=z-2$. All smaller starts reach one. Every orbit eventually visits a number prime to three, by stripping any even factors and taking one shortcut step at the resulting odd input. Growth rates and upper odd frequencies are unchanged by deleting a finite prefix. Thus if $\Lambda>0$ we have $\sup_k\rho_{2^k}=(1+\Lambda)/\alpha$, and if $\Lambda=0$ all $\rho_{2^k}$ are at most $1/\alpha$. On failure at least one root set contains a failing start. Substituting these facts in the formula for $B_c(v)$ gives (18).
