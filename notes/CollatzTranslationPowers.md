# Sharp agreement for every power width and arbitrary clock tests

[One-step bound](CollatzAllShifts.md) · [Conditional count law](CollatzCountReset.md) · [Local fractions](CollatzLocalFractions.md) · [Plan 029](../plans/029-translation-patterns-at-all-powers.md)

Fix an integer $R\ge1$. For each $X$ take any test $g=g_X$ on triples $(n,l,q)$ of nonnegative integers, with values in $[0,1]$, satisfying
$$
     g(n,l,q)=g(Tn,l+1,q+(n\bmod 2))\qquad(n>R),                  \tag{1}
$$
where $T$ is the shortcut Collatz map. Put $f(n)=g(n,0,0)$. This includes an invariant label, a finite deadline, or an arbitrary selection of successful **exact** first-visit times. For the last example continue from $n$ to 1 if possible and apply the selection to the sums of $l,q$ and the remaining shortcut and odd costs respectively. The total ordinary cost is the sum of those two coordinates. One can also select failures.

## 1. The comparison

Let $X,H$ be positive integers tending to infinity with $\log H/\log X\to\lambda\in(0,1)$. Take $M$ uniform among integers in $[X,2X)$, a fixed $m\ge1$ and any integer offsets $|D_i|\le CH$, fixed before sampling $M$. Write
$$
    A(M)=\frac1H\sum_{n=0}^{H-1} f(M+n),\qquad
    B(M)=\frac1H\sum_{n=0}^{H-1}\prod_{i=1}^m f(M+n+D_i).
$$
**Theorem.** Uniformly over these tests and shifts, for every such $\lambda$,
$$
                  \mathbb E_M(A(M)^m-B(M))_+=o(1).                 \tag{2}
$$
Consequently
$$
      \min_{0=D_1<D_2<\cdots<D_m<H}
            \frac1X\sum_{X\le n<2X}\prod_i f(n+D_i)
                 = \mathbb E_M A(M)^m+o(1).                       \tag{3}
$$
The lower bound holds even with repetitions or negative shifts. For binary $f$ it applies to both monochromatic patterns by taking the complement in (1).

In particular take a fixed binary invariant label with natural mean $h$. By the [local fraction law](CollatzLocalFractions.md) the right side of (3) tends to the $m$th moment of $P_{\lambda,h}$, and
$$
        \max_{0\le D<H}\Pr(f(M)\ne f(M+D))
              \longrightarrow \frac4\pi h(1-h)\arcsin\sqrt\lambda. \tag{4}
$$
For the label of reaching 1, (4) gives an equivalent test for Collatz at any fixed power. A liminf of zero suffices by the [density theorem](CollatzNaturalDensity.md). It has not been shown.

**A simultaneous version.** Section 6 proves (2) with the supremum over the shifts and tests **inside** the expectation. On almost every interval, the least local product over shifts in $[0,H)$ is $A(M)^m+o(1)$ at once for every test. The invariance threshold may even grow up to $X^{1-\lambda-\epsilon}$ for any fixed $\epsilon>0$. This also gives total variation control of the complete first-landing records in neighboring windows.

The one-step proof of (2) for invariant labels reaches $\lambda\le d$ with $d=1-\alpha/2$, $\alpha=\log_2 3$. To go further we keep the actual joint count laws through several descents. An inequality on products alone would be hard to iterate here. At intermediate heights different shifts can still have different terminal tests. We apply the product inequality **backwards** once all sites can use the same test.

## 2. A single transition with the elapsed costs

Set $x=\log_2 X$ and fix $0<\tau<\lambda$. Take integer depths
$$
      0=V_0<V_1<\cdots<V_s=\lfloor\tau x\rfloor
$$
by rounding equal subdivisions. Choose the fixed $s$ large enough that for each step, with $V=V_r$ and $v=V_{r+1}-V_r$, we have
$$
                v/d<(1-\tau)x/10.
$$
For each nonnegative index $j$ set
$$
      P(V,j)=V+\lfloor\alpha j\rfloor,\qquad
      b(V,j)=3^j2^{-P(V,j)}\in[2^{-V},2^{1-V}).
$$
Given a vector $\mathbf j$, use the product
$$
     F_{V,\mathbf j}(u)=
       \prod_i g\big(\lfloor b(V,j_i)(u+D_i)\rfloor,
                                     P(V,j_i),j_i\big).           \tag{5}
$$
The normalized position at $i$ is $a_i=(j_i-V/(2d))/\sqrt x$. Start at $V=0$ with all indices zero. At positive depths consider only positions in fixed compact sets for now.

Use the measure $\mu$ of the real variable $u=M+w$, with $w$ uniform real on $[0,H]$ independent of $M$, weighted by an arbitrary $W(M)\in[0,1]$. This is a subprobability. Its density is bounded by $1/X$ on $[X,2X+H]$. Shifting it by $z$ costs at most $2|z|/H$ in integrated absolute density difference. All the estimates for nonnegative errors under the uniform real octave therefore transfer up to $O(H/X)$ for bounded errors.

### 2.1. Probabilities for one step

Let $T_*=\lfloor v/d\rfloor$. For an input $u$ let $q_i(t)$ be the additional odd count in $t$ steps from the floor in (5). Put
$$
             Y_i(u)=a_i+\frac{q_i(T_*)-T_*/2}{d\sqrt x}.
$$
Take a single auxiliary real shift $z$ uniform on $[0,2^{V+v-(\log x)^2}]$. For any rectangle $I$ in $\mathbb R^m$ put
$$
        K_{V,\mathbf j}(I)=\Pr\{Y(u+z)\in I\}
$$
using $u$ uniform real on the **unweighted** octave. By [the conditional count law](CollatzCountReset.md), CR (1),
$$
   \int |\Pr_z\{Y(u+z)\in I\}-K_{V,\mathbf j}(I)|\,d\mu(u)=o(1).   \tag{6}
$$
Indeed with $J=\min_i j_i$ set $U=b(V,J)u$, rescale $z,D_i$ by the same factor and use delays $P(V,j_i)-P(V,J)$ and initial charges $j_i-J$. The real interval for $U$ has length at least $2^{x-V}$ and the rescaled auxiliary shift has length comparable to $2^{v-(\log x)^2}$. This gives the stated margins of CR. Add back the common normalized displacement $(J-V/(2d))/\sqrt x$.

Write $Z$ for a centered normal of variance $\tau/(4d^3s)$. By CR (2), for any common step function $\psi$ with values in $[0,1]$ on a fixed finite partition of the line into intervals,
$$
        \int\prod_i\psi(y_i)\,dK_{V,\mathbf j}(\mathbf y)
                   \ \ge\ \prod_i\mathbb E\psi(a_i+Z)-o(1).        \tag{7}
$$
We use $K$ also for its probability measure on all of $\mathbb R^m$. The errors are uniform for bounded $a_i$ and all choices of step heights. Indeed take convergent subsequences of the starting positions and heights, using continuity of the marginal Gaussian limits at the shifted endpoints when undoing the common displacement. For $m=1$ there is equality up to $o(1)$. In general each marginal satisfies the same one-coordinate result.

### 2.2. Binning the next positions

At stage $r+1$ use a finite mesh on $[-(r+1)B,(r+1)B]$ with half-open intervals of width at most $\delta<1$ and discard its exterior. Here $B>3$ is fixed and endpoint conventions have no effect on the limiting estimates. For each bin $I$ with upper endpoint $e$ take
$$
         k(I)=\left\lceil (V+v)/(2d)+\sqrt x\,e+x^{.45}\right\rceil .
$$
Use products of bins $\mathbf I$ and coordinatewise indices $\mathbf k(\mathbf I)$. We claim
$$
 \begin{aligned}
   \int F_{V,\mathbf j}\,d\mu
      =\sum_{\mathbf I} K_{V,\mathbf j}(\mathbf I)
                    \int F_{V+v,\mathbf k(\mathbf I)}\,d\mu
           +O_{\tau,m,s}(\delta+\Pr(|Z|>B-2))+o(1).
 \end{aligned}                                                     \tag{8}
$$
Starting positions here are outputs of the preceding bins, hence have sizes at most $rB+1$ for large $x$. The $o(1)$ can depend on the fixed mesh and $B$.

We justify (8) with both elapsed costs included. Work first on the full real octave. At a coordinate put $U_i=b(V,j_i)(u+D_i)$. At the first crossing of binary depth $v$, meaning the first $t$ with $t-\alpha q_i(t)\ge v$, the count $q$ satisfies
$$
     t=t_q,\qquad t_l=\lceil v+\alpha l\rceil,\qquad
     q=T_*/2+(q_i(T_*)-T_*/2)/d+O_{\Pr}(x^{2/5})
$$
by [Rotation profile](CollatzRotationProfile.md) (7). Its proof needs only fair bits through $T_*+O(x^{3/5})$. We have these up to exponentially small endpoint error by the length of the real interval for $U_i$. Thus on the selected bin except on a marginal event of probability $o(1)$,
$$
            q\le l=k(I)-j_i\le q+\delta\sqrt x+O(x^{.45}).
$$

At count $q$ compare the actual state to $\lfloor3^q2^{-t_q}U_i\rfloor$ at the same elapsed costs. The record intercept gives error $O(x)$ in the input. Given the stopped prefix and fractional part, the two states on the fresh suffix differ by a fixed integer with that bound and have the same odd stride. They merge with equal added counts outside probability $o(1)$ by [Fair pairs](CollatzFairPairProof.md). At adjacent values of $l$ the floors $\lfloor3^l2^{-t_l}U_i\rfloor$ carry additional costs $(t_l,l)$. Spending $t_{l+1}-t_l$ steps at the first gives strides with ternary exponents differing by at most one and bounded normalized offset, exactly as in [Window profile](CollatzWindowProfile.md), WP §2.2. The extra cost $O_{\tau,s}(x^{-1/2})$ per comparison uses a small fixed fraction of $(1-\tau)x$ fresh bits. These comparisons hold simultaneously through the entire range above with error $O_{\tau,s}(\delta)+o(1)$ by starting at the stopping count and using the fresh bits at each subsequent date. Only the required prefix up to each date is conditioned on. In particular there is no factor counting bins.

For the desired input in (5) at the next depth the change of the first cost is
$$
         P(V+v,j_i+l)-P(V,j_i)\in\{t_l,t_l-1\}.
$$
For $t_l-1$ the new integer is twice the previous linear floor plus zero or one. It has one fewer elapsed step. Apply that step and use the same bounded-gap comparison. The resulting states have the same or adjacent ternary exponents on the suffix and the charges account for their difference. The argument uses a fixed positive proportion of fresh bits and applies to each $l$ as above, or just to the finitely many deterministic bin representatives.

At every such comparison the intermediate input is above $R$ for large $x$. Indeed its initial size is comparable to $2^{x-V}$ and the combined length of the descent and subsequent comparison is smaller than $(x-V)/2$ by the chosen margins, shortening the fresh comparison length if necessary. Since the steps can at most halve the input and the two elapsed costs agree at a charged merger, (1) preserves $g$ exactly through the comparison. This proves the replacement on each selected bin with the claimed total error. The tail loss follows from the marginal binomial limit.

Finally average after shifting $u$ by $z$. This costs $o(1)$ on the weighted measure because $2^{V+v}=o(H)$. For any deterministic bin tuple the lower arguments move by $O(2^{-(\log x)^2})$ before flooring, so restoring $u$ in (5) costs $o(1)$ by the bounded real densities on scale $2^{x-V-v}$. There are only finitely many bin tuples at fixed mesh. Apply (6) to remove the bin indicators against the lower product. This proves (8).

## 3. Backwards comparison and the local average

Iterate (8) for $s$ steps. This gives a sum over bin histories with nonnegative weights, the product of the corresponding $K$ probabilities. They have total mass at most one. The law and every bin choice are independent of the weighted measure $\mu$. The only occurrence of $u$ left inside the integral is the terminal product. The total error is bounded by $O_{\tau,m,s}(\delta+\Pr(|Z|>B-2))+o(1)$.

At the terminal depth $V_s$ each translated argument in (5) can now be replaced by the one with $D_i=0$, at an integrated cost at most
$$
       C_m\sqrt{\frac{1+\log_2(1+H2^{-V_s})}{x-V_s}}+o(1).         \tag{9}
$$
The constant can be taken independent of $\tau,B,\delta,s$. Indeed the signed integer displacement has at most two values and is $O_C(1+H2^{-V_s})$. For each possible value apply the equal-slope pair estimate on $\lfloor(x-V_s)/3\rfloor$ fresh bits with atom domination by $O(2^{V_s-x})$ on $O(2^{x-V_s})$ integers, just as in [the one-step argument](CollatzAllShifts.md) (12). The charged merger again implies equality of the tests. Summing over the histories costs at most the same bound.

For fixed $u$ this leaves a product of one common function of the terminal bin evaluated at each site. Its value at a bin $I$ is
$$
             p_s(I,u)=g(\lfloor b(V_s,k(I))u\rfloor,
                                             P(V_s,k(I)),k(I)).
$$
Define functions $p_r$ backwards for $r=s-1,\ldots,0$. At stage $r$ let $a(I)$ be the normalized position of its representative, taking $a=0$ at the single initial state. Put
$$
        p_r(I,u)=\sum_{I'}\Pr(a(I)+Z\in I')\,p_{r+1}(I',u) .       \tag{10}
$$
These functions take values in $[0,1]$. The total weighted product over all future histories from any vector of stage-$r$ representatives is bounded below by $\prod_i p_r(I_i,u)-o(1)$, uniformly in $u$. This follows by backwards induction. Use the lower bound for each next state, then apply (7) with the **same** step function $p_{r+1}(\cdot,u)$ on the next bins, extended by zero off the mesh. Its step heights are allowed to depend on $u$ since the kernel is already deterministic. There are only finitely many choices of current representative at fixed mesh, and the errors enter additively because the weights sum to at most one. In the one-coordinate unshifted calculation this is equality to $o(1)$.

Write $\bar p(M)=\mathbb E_w p_0(M+w)$, dropping the initial bin index. Equations (8)–(10) and Jensen now give uniformly in $0\le W\le1$
$$
 \begin{aligned}
 \mathbb E_M W(M)B(M)
     &\ge\mathbb E_M W(M)\bar p(M)^m-E_1-E_2-o(1),\\
 \big|\mathbb E_M W(M)(A(M)-\bar p(M))\big|
     &\le E_1+o(1),
 \end{aligned}
$$
where $E_1=O_{\tau,m,s}(\delta+\Pr(|Z|>B-2))$ and $E_2$ is the leading term in (9). Here averaging over real $w$ exactly recovers the discrete means at depth zero. In the second inequality (9) is unnecessary.

The second bound implies $\mathbb E|A-\bar p|\le2E_1+o(1)$ by choosing the two signs of the error as indicator weights. Use $|a^m-b^m|\le m|a-b|$ on $[0,1]$ and take $W=\mathbf1_{\{A^m>B\}}$ in the first bound. Let $X\to\infty$, then refine the mesh and send $B\to\infty$. The remaining upper bound for the limsup in (2) is at most
$$
                   C_m\sqrt{\frac{\lambda-\tau}{1-\tau}}.
$$
Taking $\tau\uparrow\lambda$ proves (2).

Averaging over $M$ costs only $O(H/X)$ at the endpoints for (3). For sharpness take $m$ independent uniform shifts in $[0,H)$, with expected global product $\mathbb E A(M)^m$. Events of a tie cost $O_m(1/H)$. Subtract the minimum shift and sort, costing $O(H/X)$ at the boundary. This proves (3). For (4), write the disagreement as the sum of the two means minus twice the product mean and use
$$
      \mathbb E P_{\lambda,h}^2
              =h^2+h(1-h)\frac2\pi\arcsin\sqrt{1-\lambda}
$$
from Local fractions (20).

## 4. A common power of two in the differences

For a fixed binary invariant label suppose $2^k$ divides all pairwise differences, $k/x\to\gamma$, $0\le\gamma\le\lambda$. In the **global** lower bound of (3) and upper bound of (4) replace $\lambda$ by
$$
                  \lambda'=\frac{\lambda-d\gamma}{1-d\gamma}.
$$
These bounds are sharp if $\gamma<\lambda$, taking the extrema over shifts in the specified range divisible by $2^k$.

For $\gamma>0$ subtract the first shift at negligible boundary cost. Use [All shifts, §5](CollatzAllShifts.md) through the shared depth $\lfloor dk-x^{3/4}\rfloor$. All the counts are identical before the separation. For each fixed bin the reduced translations are integers and the logarithmic width ratio tends to $\lambda'$. Apply (2) at that ratio in place of the one-step inequality in that proof. The remaining argument of §5, taking global expectations at the reduced scale and averaging random permitted shifts for sharpness via [Prefix patterns](CollatzPrefixPatterns.md), is unchanged. In particular it permits every $\lambda'<1$. For $\gamma=0$ the direct bound already applies, and the sharpness proof of §5 using cells of width $X^{\lambda_0}$, $0<\lambda_0<\lambda$, still works at $\gamma=0$.

## 5. Consequences for coverage

For the central and other finite normalized deadlines in [Clock pairs](CollatzClockPairs.md), the local mean of the indicator of a hit at a single start has a limit in law strictly between zero and one almost surely. This holds for sliding intervals of length $H$ as well. Partition the octave into cells of length $H$ with a uniformly random integer phase as in All shifts §5. The left cell endpoints sample the sliding starts up to $O(H/X)$ in total variation. For $H=X^{\lambda+o(1)}$ the proof of Clock pairs §§3–4 uses $-\log_2(H/X)/x\to1-\lambda$ in the scale comparison of [Smooth curves](CollatzCurves.md) (5). All earlier margins are strict for fixed terminal fraction $\Delta>1-\lambda$, so this version follows by the same limits. A bounded number of end cells has vanishing weight.

Thus for any fixed $m$ and prescribed list of offsets of size $O(H)$, in a fraction tending to one of the sliding intervals there are at least $\eta_X H$ translations giving simultaneous hits, for **any** $\eta_X\downarrow0$. The same holds for simultaneous misses. Indeed apply (2) to either test using the absence of atoms at zero for its limiting local mean. For eventual convergence without a deadline, the same conclusions hold if there is a counterexample by Local fractions (21) and $0<h<1$.

The simultaneous estimate below gives a single set of typical intervals on which all lists work at once. It leaves open the upper bound on completely missed windows of growing length needed to prove Collatz.

## 6. Choosing the test and every offset after observing the interval

Write $A_g(M)$ and $B_{g,\mathbf D}(M)$ to show the data in (2). Fix $0<\epsilon<1-\lambda$. We allow all $g$ satisfying (1) with threshold $R=\lfloor X^{1-\lambda-\epsilon}\rfloor$. Then
$$
     \mathbb E_M\sup_{g,\ |D_i|\le CH}
            \left(A_g(M)^m-B_{g,\mathbf D}(M)\right)_+
                                   \longrightarrow0.              \tag{11}
$$
Even the local extremum is sharp. With the minimum over $0=D_1<D_2<\cdots<D_m<H$,
$$
      \mathbb E_M\sup_g
            \left|A_g(M)^m-\min_{\mathbf D}B_{g,\mathbf D}(M)\right|
                                      \longrightarrow0.            \tag{12}
$$

### 6.1. Transitions inside a single interval

Repeat §2 with $M$ **fixed** and the measure of $u=M+w$, $w$ uniform real on $[0,H]$. We no longer need a weight. In $K_{V,\mathbf j}$ use this same measure of $u$, so the kernels may depend on the anchor and every shift chosen there. Increase the fixed $s$ so that, on every step,
$$
               v/d<\min(\lambda-\tau,\epsilon)x/20 .
$$
At each coordinate the real source before flooring now has length comparable to $H2^{-V}\ge 2^{(\lambda-\tau)x+o(x)}$. This suffices for the uniform empirical and heat estimates (6)–(7) by the interval-length hypothesis of CR. The marginal count on the whole interval is binomial up to exponentially small error. In particular for every coordinate of every current vector the next-bin probabilities, **summed over all other coordinates including tails**, approach the one-dimensional normal transition in (10) uniformly.

The crossing, adjacency and rounding comparisons in §2.2 work on this shorter interval with the new strict margins. Use at most $\lfloor\min(\lambda-\tau,\epsilon)x/10\rfloor$ fresh bits in the comparisons. Their real inputs before this step have sizes comparable to $2^{x-V}$, uniformly since $H=o(X)$. Thus all intermediate states used for (1) still exceed $R$, by the bound on the number of steps and $T(n)\ge n/2$. Freezing the lower arguments under $z$ costs $o(1)$ on the new interval because even the lower source has length tending to infinity exponentially. The law of $u$ itself changes by $o(1)$ since $2^{V+v}=o(H)$. This proves (8) pointwise in $M$ with uniform errors, now allowed to depend on $\lambda-\tau,\epsilon$.

At fixed mesh let $\pi$ be the subprobability distribution of the last bin after the scalar transitions (10) from the initial point, killing any path leaving the mesh. For the vector of last bins in the iteration of (8), each marginal is **dominated by** $\pi$ up to $o(1)$ in total positive excess, uniformly in $M$ and all shifts. Indeed in one step summing over the retained bins at the other sites can only decrease a marginal bin probability, which before truncation differs from its scalar normal transition by $o(1)$. Iterate this comparison through the fixed finite mesh. This observation is needed because the joint weights may now depend on $M$.

### 6.2. Using a common independent location at the terminal depth

Take $w'$ independent uniform real on $[0,H]$ and set $u'=M+w'$. In all factors at the last depth replace $u+D_i$ by **the same** $u'$. For a fixed last bin with representative $k$ write $b=b(V_s,k)$ and consider the integer pair
$$
            n=\lfloor b u'\rfloor,\qquad
            n+j=\lfloor b(u+D_i)\rfloor .
$$
Put $Y=x-V_s$ and $L=H2^{-V_s}$. Under the uniform $M,w',w$ the first integer ranges over $O(2^Y)$ integers with atom bound $O(2^{-Y})$. Given $M,w'$, the difference $j$ is $O_C(L)$ and has atom bound $O(1/L)$, also when $D_i$ was chosen using $M$. Thus the joint weight at $(n,j)$ is $O(2^{-Y}/L)$. No part of this estimate requires a density bound for the anchor chosen by the shifted argument alone.

Call a pair bad if it fails to merge with equal costs within $\lfloor\epsilon x/4\rfloor$ steps. This definition is independent of $g$. Both paths stay above $R$ during the test. For each fixed $j$ apply the equal-slope bound on the full $O(2^Y)$ range, discarding at most two incomplete binary periods. Summing over $j$ bounds the bad probability at **each fixed last bin** by
$$
                  O_C\left(\sqrt{\frac{1+\log(1+L)}{\epsilon x}}\right)+o(1).
                                                                    \tag{13}
$$
The leading constant is uniform in $\tau,s$ and the mesh. To get the cost in the actual iteration, bound the product error at each history by the sum of bad-pair indicators over coordinates. For a given coordinate its indicator depends only on its own last bin and the sampled locations, with shifts fixed at $M$. Apply the preceding marginal domination **at each $M$** before averaging the indicators. The weights $\pi$ are independent of $M$ and sum to at most one. Hence (13) costs only $m$ times its stated bound over all histories, without any mesh-size factor. Apply the same argument to the one-coordinate unshifted test.

For the resulting product at $u'$ use (7) backwards as in §3, separately for each $M,w'$. The terminal function on bins may depend arbitrarily on $g_M$ and $u'$. It is common to all sites. Jensen in $w'$ gives the lower bound in terms of the $m$th power of the corresponding one-coordinate average. This average approximates $A_{g_M}(M)$ in mean absolute error by the one-coordinate calculation just made. Thus for any choice $M\mapsto(g_M,\mathbf D_M)$ the mean of the positive part in (11) is at most
$$
      O_{m,C}\left(\sqrt{\frac{\lambda-\tau}{\epsilon}}\right)
$$
in the limsup after the mesh and tail limits. All other errors are removed at fixed $\tau<\lambda$. Take $\tau\uparrow\lambda$. Since $M$ has finite support we may choose data at each $M$ within $1/X$ of the supremum. This proves (11).

### 6.3. Local sharpness and consequences

For $m=1$ the complement $1-g$ also satisfies (1), so (11) implies
$$
   \mathbb E_M\sup_{g,\ |D|\le CH}
                  |A_g(M+D)-A_g(M)|=o(1),                         \tag{14}
$$
with the same test at both locations. For fixed $M,g$ take $D_1=0$ and average independently over $D_2,\ldots,D_m$ uniform in $[0,H)$. The expected local product is
$$
         \frac1H\sum_{n<H} f(M+n) A_g(M+n)^{m-1}.
$$
It differs from $A_g(M)^m$ by at most $m-1$ times the supremum in (14) at $C=1$. Excluding coincidences and sorting costs $O_m(1/H)$. This gives the reverse side of (12), with the other side from (11).

For example stop each path on first entry into $[1,R]$. Record the landing site and the two costs, using a single extra symbol for paths that never enter. Any subset of these records can be tested by (1), adding the two elapsed costs on a later start. Thus the empirical distributions of these **complete records** in two windows of width $H$ at distance at most $CH$ have total variation tending to zero in mean, uniformly even under adaptive choice of that distance. This is (14) applied to all subsets at once. For any fixed $\delta>0$, on a set of intervals of probability tending to one, **every** subset with local mass at least $\delta$ admits at least $\delta^m H/2$ translations of **each** prescribed list of $m$ offsets into that subset, simultaneously for all $|D_i|\le CH$. This follows from (11) and Markov's inequality. Both conclusions allow the same growing threshold. The [sharp scale for landing records](CollatzLandingVariation.md) extends the first conclusion to $RH=o(X)$ at all widths $H=o(X)$, with a converse for growing $H$.
