# The distance between two random subwindows

[Landing sizes](CollatzLandingSizes.md) · [Prescribed shifts](CollatzLandingShifts.md) · [Translation powers](CollatzTranslationPowers.md)

Let $M$ be uniform among integers in $[X,2X)$. Let $\pi_M^H$ denote the probability distribution of the complete record on starts in $[M,M+H)$, namely the first site at most $R$ under the shortcut map, the time and the number of odd inputs to arrival, or one failure symbol. Put
$$
   V_H(M,D)=\|\pi_M^H-\pi_{M+D}^H\|_{\rm TV},\qquad
   m=\log_2 H,\qquad a=\log_2(X/(RH)).
$$
Assume $H,R,a\to\infty$ and let $B$ be an integer distance satisfying
$$
       \log_2(B/H)/a\longrightarrow c\in(0,1),\qquad
                  m/a\longrightarrow\gamma\in[0,\infty].
$$
In particular $H=o(B)$ and $B=o(X)$. Sample an integer $D$ uniformly in $[0,B)$ independently of the anchor.

## 1. The two flows

Use three independent coalescing Brownian maps $F_1,F_2,C$, of durations $c,c,s=1-c$ respectively. Each map starts a standard Brownian motion from every point of the line, with independent motion up to meeting and common motion thereafter. Only the positions at the specified durations are used. As usual take the monotone right limits of the paths from a countable dense set. These have the usual finite point laws by order and the continuous dependence of the marginals on the starting positions.

When $0\le\gamma<\infty$, write $\nu_\gamma$ for centered Gaussian probability of variance $\gamma$, with $\nu_0=\delta_0$. Then
$$
       V_H(M,D)\ \Longrightarrow\
         \|(C\circ F_1)_*\nu_\gamma-
                         (C\circ F_2)_*\nu_\gamma\|_{\rm TV}.        \tag{1}
$$
When $\gamma=\infty$, the distance instead converges in probability to the constant
$$
                    \frac2\pi\arctan\sqrt{\frac c{2(1-c)}}.         \tag{2}
$$
These limits hold also when $D$ is uniform on any fixed nondegenerate interval in units of $B$ (with integer endpoints rounded). One may take both subwindow anchors $M+D_1,M+D_2$ with $D_1,D_2$ independent uniform shifts on such intervals. They may coincide in distribution.

Write $\mathcal T_\gamma(c)$ for the limiting mean distance. This decreases strictly with $\gamma$ and has endpoints
$$
     \mathcal T_0(c)=\frac2\pi\arctan\sqrt{\frac c{1-c}},\qquad
     \mathcal T_\infty(c)=\frac2\pi\arctan\sqrt{\frac c{2(1-c)}} .   \tag{3}
$$
In particular the maximal distance in mean over separately prescribed deterministic shifts has the bounds
$$
 \mathcal T_\gamma(c)\le
  \liminf\max_{|D|\le B}\mathbb E_M V_H(M,D)
       \le\limsup\max_{|D|\le B}\mathbb E_M V_H(M,D)
                                     \le \mathcal T_0(c).
                                                                    \tag{4}
$$
The upper bound is proved in §5. A weaker bound of $2\mathcal T_\gamma(c)$ follows by comparison with the extra subwindow at $M+D'$ with $D'$ independently uniform in $[0,B)$. For the second comparison use $M+D$, at total variation cost $O(B/X)$ in the anchor law, and shift $D'-D$. Along subsequences with $D/B$ convergent its law is within $o(1)$ in total variation of one of the allowed shifts. The lower bound follows by averaging. In particular the square-root order in [Prescribed shifts](CollatzLandingShifts.md), (1), cannot be improved even in the successive limits $X\to\infty$ and $c\downarrow0$.

## 2. Angular records with a common anchor

Write LS for [Landing sizes](CollatzLandingSizes.md), RL for [Ranked landings](CollatzRankedLandings.md), TP for [Translation powers](CollatzTranslationPowers.md) and FP for [Fair pairs](CollatzFairPairProof.md). Set $\alpha=\log_2 3$, $d=1-\alpha/2$, $\sigma_0=1/(2d^{3/2})$.

It suffices to treat two independent shifts $D_1,D_2$ in the statement. Indeed one may insert a first shift uniform on $[0,\epsilon B)$ independently of the second, change the anchor to $M+D_1$ and subtract $D_1$ from the second shift. This changes the law of anchor and relative shift compared to the single-shift experiment by $O(\epsilon)+o(1)$ in total variation. Finally send $\epsilon\downarrow0$.

Use LS §2 at both anchors with
$$
 v=\lfloor m-\min(a,m)^{1/4}\rfloor,\qquad
 U_i=M+D_i+\zeta_i ,
$$
where the $\zeta_i$ are independent uniform real fractional parts. The conditional laws are approximated in mean total variation by
$$
          \pi_i=\sum_{l\ge0} w_l\delta_{Z_l(U_i)},
 \quad Z_l(u)=\mathcal R\left(\lfloor 3^l2^{-v-\lfloor\alpha l\rfloor}u\rfloor;
                                     v+\lfloor\alpha l\rfloor,l\right). \tag{5}
$$
Here $\mathcal R(n;t,q)$ adds the charged costs $t,q$ to a finite landing record, and $w_l$ are the fair first crossing weights of LS. The approximation holds since the shifted anchors have total variation error $O(B/X)$ from a uniform anchor. Given $M$, each $U_i$ is uniform on a real interval of length comparable to $B$, independently across the two groups.

**Angular comparison.** Take any central integer $l\ge0$ and in each group a fixed finite list of shifts $j_{ik}$, possibly signed, with $l+j_{ik}\ge0$ and
$$
               j_{ik}/(\sigma_0\sqrt a)\to z_{ik}.
$$
Then the partition of the full list of records $Z_{l+j_{ik}}(U_i)$ into equality classes converges in law to the equality partition of
$$
                             C(F_i(z_{ik})).                        \tag{6}
$$
The result is uniform in $l$ in the sense of arbitrary sequences.

### 2.1. Projection inside each subwindow family

Fix $0<\epsilon<c/2$ and use additional depth $W=\lfloor(c-\epsilon)a\rfloor$. For each $M$ and group separately apply the angular projection of RL §3.1 and LS §3 to this depth. We give the changes, since the real source length here differs from its scale. At intermediate depth $0\le V\le W$ use the indices $q$ centered about $l+V/(2d)$ and scaled by $\sigma_0\sqrt a$. The argument of a site is
$$
               \lfloor b(V,q)U_i\rfloor,\qquad
               b(V,q)=3^q 2^{-v-V-\lfloor\alpha q\rfloor}.
$$
The two charged costs are $v+V+\lfloor\alpha q\rfloor,q$. The real argument has size comparable to $R2^{a+m-v-V}$, and **length** comparable to
$$
       2^{\log_2 B-v-V}\ \ge\ 2^{\epsilon a+o(a)} .
$$
Thus on each step one can use the pointwise-in-anchor version of TP (8), §6.1. Choose the fixed number of steps large enough that the nominal duration of each is less than $\min(\epsilon,1-c)a/40$. The comparisons may use $\min(\epsilon,1-c)a/10$ further bits, keeping all states above $R$.

Explicitly, subtract the least current index from all indices in the group, rescaling the source by its multiplier as in LS §3. This leaves only $O(\sqrt a)$ relative delays with the same bounded rounding errors. The length above supplies the required common binary suffix, with exponentially small period errors uniformly in $M$. All sites in one group use a single real input, so the one-copy convergence in RL §3.1 replaces each fixed-mesh transition by the coalescing Brownian kernel. Its positions start at the scaled indices and have variance rate one in units of $a$ additional depth. The shifts used to project the bins in TP §2.2 are negligible relative to this interval length since each depth increment is smaller than $\epsilon a/40$. The projected lower arguments have exponentially growing interval length, giving the same rounding and freezing estimates. These comparisons preserve all records and their costs, so the error bound holds simultaneously for any event of the group vector as in RL.

Consequently through depth $W$, up to errors vanishing as in RL with fixed $\epsilon$, generate the new indices by the deterministic binned transition probabilities, independently of $M,U_1,U_2$. At the selected indices evaluate the records on the original $U_i$ with the new depths and charges. The two groups use independent transitions since the real intervals are independently sampled at fixed $M$. The scaled terminal indices converge in the successive limits to independent systems at time $c-\epsilon$. No assertion of independence of their final records is made.

### 2.2. Returning to a common input

For the lower arguments at $W$ replace $U_i$ by a common $U=M+\zeta$ with one fresh uniform fractional part. For a fixed selected index $q$, condition on all shifts and fractional parts and average over $M$. The input $\lfloor b(W,q)U\rfloor$ has atoms $O(1/L)$ on $O(L)$ consecutive integers with
$$
              L=R2^{a+m-v-W}.
$$
The other input at that same index differs by one of two fixed integers of magnitude at most $2^{\epsilon a+o(a)}$. By FP (4), using $\lfloor(1-c)a/4\rfloor$ steps, the probability the two records fail to agree is $O_c(\sqrt\epsilon)+o(1)$.
Indeed the period is negligible compared with $L$ and no path can land at $R$ in these comparisons. This cost is per site, since the replacement holds after fixing the independently selected indices. It is not multiplied by a number of mesh cells.

Now LS §3 applies with initial integer depth $v+W$ and remaining depth $a+m-v-W\sim(1-c+\epsilon)a$. Use center $\lfloor l+W/(2d)\rfloor$. The proof there depends only on the remaining depth tending to infinity, $R\to\infty$, and uniformity of the real source. Rescaling by $\sqrt a$ in place of the square root of the remaining depth runs the common system for time $1-c+\epsilon$. This gives the desired composition with the switch at $c-\epsilon$.

At the fixed meshes the common comparison is valid at every tuple of tags. Refine the meshes and enlarge the boxes as in RL §3.1. The equality-partition probabilities for a common coalescing system after positive time depend continuously on the initial positions and duration. In fact one may place nearby initial lists in a single system with added sites, with failure of each paired merger bounded by a constant times their initial separation divided by the square root of the duration, by reflection. Use Brownian scaling for time. Finally take $\epsilon\downarrow0$, using continuity of the independent systems in time and the vanishing common-input error. This proves (6).

## 3. Passing from partitions to total variation

For two probability vectors on the same alphabet,
$$
       \|p_1-p_2\|_{\rm TV}
           =\mathbb E_{z\sim p_1} \big(1-p_2(z)/p_1(z)\big)_+.      \tag{7}
$$
Use this for (5). The errors of the approximations in mean total variation do not affect the distance in law.

### 3.1. Finite $\gamma$

Draw any fixed number of labels from each of the two laws, independently given the inputs. Equivalently draw the indices independently with weights $w$. Centering at $\lfloor v/(2d)\rfloor$ and scaling by $\sigma_0\sqrt a$ gives independent positions of law $\nu_\gamma$ in the limit by LS §4. Thus (6) gives the full equality partition for samples from the two limiting pushforwards in (1), by coupling the scaled indices to converge almost surely and applying the comparison to each converging list.

To verify the implication for (7), sample $k$ labels from the first arm. The joint law of the $2k$ masses in the two vectors at these labels converges to the corresponding law in (1). Indeed every mixed nonnegative integer moment is the probability of specified matches with additional independent draws, and the cube is compact. The mass on the sampled arm is positive almost surely in the limit. Each positive-time coalescing map has countable range almost surely. For example the expected number of distinct images on a fixed bounded interval on nested dyadic grids is bounded by one plus a constant times interval length divided by the square root of time, by adjacent reflection. Pass to right limits and exhaust the line.

It follows that the expectation of the product of the $k$ bounded tests in (7) converges as well. This is convergence of all moments of the distance, proving (1).

### 3.2. Infinite $\gamma$

For $u\in\mathbb R$ define
$$
     A_i(u)=\{z:C(F_i(z))=C(F_1(u))\},\quad
        L_i^D(u)=|A_i(u)\cap[u-D,u+D]|
$$
with $D>0$ now a truncation radius and $|\cdot|$ denoting length. Write $L_i(u)=|A_i(u)|$. These lengths are finite almost surely for fixed $u$, by order and Gaussian tails at integer locations. We have $L_1^D(u)>0$ almost surely, since the first map on arm one is locally constant at a given point almost surely by reflection. We prove convergence in probability of the distance to
$$
                       \mathbb E(1-L_2(0)/L_1(0))_+ .             \tag{8}
$$

Here are the modifications of LS §5 for the pair. Write $h=\sigma_0\sqrt a$, $b=\sqrt{v/a}$ and $g_j=(j-v/(2d))/(\sigma_0\sqrt v)$. At an index $j$ sampled on arm one, the two truncated masses, both multiplied by $b$, are
$$
    P_{i,j}^D=b\sum_{|l-j|\le Dh} w_l\,
                  \mathbf1_{\{Z_l(U_i)=Z_j(U_1)\}}.
$$
For any finite list of central indices $j'$ with $g_{j'}\to g$ and $(j'-j)/h\to u$ around a common center $j$, these pairs converge jointly to
$$
                  \phi(g)(L_1^D(u),L_2^D(u)),
$$
where $\phi$ is the standard normal density. Indeed the rescaled weights in intervals of $h$ units converge locally to $\phi(g)$ times Lebesgue measure by LS (7). Mixed moments thus reduce to (6), sampling finitely many indices within the intervals. Total rescaled masses there are bounded and the moments determine the law.

Apply $(1-P_{2,j}^D/P_{1,j}^D)_+$ with value zero if the denominator is zero. For sampled $j$ with $w_j>0$ the denominator includes the own-label term, and in the limit the test is almost surely continuous. At fixed $D$ the average with weights $w_j$ tends in probability to $\mathbb E(1-L_2^D(0)/L_1^D(0))_+$. To justify concentration, split a compact $g_j$ interval into blocks of $\lfloor Kh\rfloor$ indices with $K$ fixed, as in LS §5.2. Within any such full block the normalized weights converge to the uniform law on $[0,K]$ in the coordinate measured in $h$ units. One and two sampled indices give respectively the limiting mean and variance of its normalized average. The variance is
$$
 K^{-2}\int_0^K\!\int_0^K
                   {\rm Cov}(Y(u),Y(w))\,du\,dw,\qquad
              Y(u)=(1-L_2^D(u)/L_1^D(u))_+ .
$$
The covariance tends to zero with $|w-u|$. In fact finite systems in the two neighborhoods may be run independently up to the first cross contact in a shared flow. When $|w-u|>2D$, a crossing requires one of the two endpoints of one neighborhood in one of the arms to travel at least $(|w-u|-2D)/2$ toward the other neighborhood at some date, by order in each arm through both phases. Include these endpoints in each system and use the Brownian maximal tail for each. Passing to finer grids inside each neighborhood gives the same vanishing bound by the interval nature of the sets. Thus the variance goes to zero as $K\to\infty$. As in LS take weighted means of the block mean absolute errors. The compact restriction gives uniformity by subsequences, the last incomplete block has negligible weight, and the total mass off the compact can be made arbitrarily small by the fair central limit theorem.

To remove the cutoff keep on each arm the finite records whose final odd counts are within $Dh/2$ of their predicted values $j+(a+m-v)/(2d)$. The expected discarded masses tend to zero as $D\to\infty$ after the limit of the sizes, by LS §3 and the single-anchor marginal comparison. Two retained indices with a common record must be within $Dh$. At any retained index of arm one with label $z$, the errors in the two unscaled masses are therefore at most the discarded masses on label $z$ from the two arms. If $p_1>0$ is the full mass at $z$ in arm one and $p_2$ that in arm two, decreasing the two masses by $e_1,e_2$ changes the test in (7) by at most $(2e_1+e_2)/p_1$. This follows by multiplying by $p_1$ and using the Lipschitz bound for the positive part. Average over the sampled first index to cancel the denominator, paying also the discarded mass on arm one. This proves (8) by bounded convergence as $D\to\infty$.

## 4. Computing the two extremes

The case $\gamma=0$ uses the two random images of zero. At the switching time their difference is normal of variance $2c$. They are distinct at the end with probability
$$
      \Pr\{ \sqrt c\,|G_1|>\sqrt s\,|G_2|\}
               =\frac2\pi\arctan\sqrt{c/s}
$$
for independent standard normals $G_i$, by reflection on the remaining motion of duration $s$. This proves the first identity of (3).

### 4.1. Lengths before and after the switch

The intervals of constancy of $C$ form a stationary partition up to endpoints. Their expected number on any compact interval is finite by the adjacent argument of §3.1. They have finite lengths by Gaussian tails. Thus the mean counting measure on pairs (left endpoint, length) is $dx\,\mu_s(dL)$ by translation invariance. For $r>0$,
$$
     \int (L-r)_+\,\mu_s(dL)=\Pr(C(0)=C(r))
                              =\operatorname{erfc}(r/(2\sqrt s)).
$$
The first equality counts covering intervals. Differentiating twice gives
$$
         \mu_s(dL)=-2p_{2s}'(L)\,dL,\qquad
              p_v(u)=(2\pi v)^{-1/2}e^{-u^2/(2v)}.                 \tag{9}
$$

For a fixed interval of length $L$, let $D_L$ be its preimage length under one of the independent maps $F_i$. Its mean is $L$ by translation and Fubini. Its survival probabilities are
$$
      S_c(L,z)=\Pr(D_L>z)
                =\int_{-L}^L p_{2c}(z-w)\,dw\qquad (z>0).          \tag{10}
$$
For a direct check, let $W_z$ be the distance at time $c$ between two coalescing standard motions at initial separation $z>0$. Integrate the chance that both images from $u,u+z$ belong to the interval over all $u$. Order and translation give
$$
                    \mathbb E(D_L-z)_+=\mathbb E(L-W_z)_+.
$$
By reflection $\Pr(W_z>w)=\int_{-z}^z p_{2c}(w-v)\,dv$ for $w>0$. Write the right side of the previous identity as $L-\int_0^L\Pr(W_z>w)\,dw$ and differentiate in $z$ to obtain (10).

### 4.2. The overlap in the long-index regime

Expand the complementary expectation to (8) by the interval of $C$ containing $F_1(0)$. For a fixed length $L$ write $I_1,I_2$ for the preimages of $[0,L)$ under the two independent maps, and $D_1,D_2$ for their lengths. These have independent laws as in (10). By stationarity, the two preimages for $[x,x+L)$ have the law of $x+I_1,x+I_2$. Integrating the indicator of $0\in x+I_1$ over $x$ gives $D_1$. Therefore (9), independence of $C$, and (10) give
$$
 \begin{aligned}
     1-\mathcal T_\infty(c)
       &=\int\mu_s(dL)\,\mathbb E\min(D_1,D_2)\\
       &=\int_{L,z>0}-2p_{2s}'(L)\,S_c(L,z)^2\,dz\,dL\\
       &=4\int_{L>0,z\in\mathbb R}p_{2s}(L)\,
                             S_c(L,z)p_{2c}(L-z)\,dz\,dL .
 \end{aligned}
$$
For the last step integrate by parts first in $L$ and extend (10)'s expression evenly to all real $z$. The two terms in the derivative are $p_{2c}(L-z)+p_{2c}(L+z)$. For independent $U\sim N(0,2s)$ and $V_1,V_2\sim N(0,2c)$ the last integral with the factor four is
$$
           4\Pr\{U>0,\ |U+V_1+V_2|<U\}
                        =\frac2\pi\arctan\sqrt{2s/c}
$$
by rotational symmetry after standardizing $U$ and $V_1+V_2$. This proves (2).

### 4.3. Monotonicity

For $0\le\gamma<\infty$, the same interval argument applied to (1) gives
$$
    \mathcal T_\gamma(c)=\frac12\int\mu_s(dL)
          \mathbb E\left\| \nu_\gamma*
                          (\mathbf 1_{I_1}-\mathbf 1_{I_2})\right\|_1 .
$$
Indeed each common interval contributes the absolute difference of the masses of its two preimages, integrated over its possible left endpoints. This is a decreasing function of $\gamma$ by Gaussian convolution. It is strictly decreasing. For every $L>0$ there is positive probability that the two preimage intervals have positive lengths and are disjoint with a positive gap. For example require $F_1(-1)\in(0,L)$, $F_1(0)>L$, $F_2(0)<0$, $F_2(1)\in(0,L)$. These events have positive joint probability by the positive density of two ordered Brownian motions before meeting, and the maps are locally constant at the prescribed input points almost surely. On this event the difference retains both signs after any fixed finite Gaussian smoothing, as seen at the two tails. Convolution by a further Gaussian of positive variance then strictly decreases its $L^1$ norm by the strict triangle inequality for opposite signs.

Finally as $\gamma\to\infty$ the integrand norm converges to $|D_1-D_2|$. This follows by replacing each translated Gaussian under the integral over $I_i$ by the centered one, with vanishing $L^1$ error since the intervals are almost surely bounded when nonempty. Dominate the norm by $D_1+D_2$, whose expectation $2L$ is integrable by (9). The resulting integral is exactly (8) by §4.2. This proves the remaining assertions of (3).

## 5. Sharp worst shifts for the one-atom regime

In fact the upper bound in (4) can be replaced by $\mathcal T_0(c)$. Thus for $\gamma=0$ the maximum in (4) has a limit and equals the random-shift mean asymptotically.

More generally take any fixed $r\ge2$ and integers $D_i$ chosen before the anchor, $|D_i|\le B$. With independent $G_i\sim N(0,1)$, also independent of $C$, we have
$$
       \liminf\mathbb E_M\sum_z\min_i\pi^H_{M+D_i}(z)
             \ \ge\
      \Pr\{ C(\sqrt c\,G_i)\text{ all equal}\}.                     \tag{11}
$$
For $r=2$ the left side is the lower limit of the expected overlap, and the probability on the right equals $1-\mathcal T_0(c)$. For $\gamma=0$ the bound is sharp for every fixed $r$ by choosing independent uniform shifts and applying §§2–3 to $r$ groups, with the same proof. Indeed (6) uses each group separately until the switch, then one common finite list. The limiting single-record laws in each group have overlap exactly the event on the right. To see convergence directly, the overlap of any finite list of discrete laws is at most the probability of equality under independent draws plus the sum of their distances to their respective largest point masses, since either all modes coincide or two laws have distinct modes. In the first case a union bound suffices. In the second the overlap is at most the sum of the two off-mode masses. Independent equality is always bounded by overlap.

To prove (11) couple all approximations (5) using the same fractional part $\zeta$ and the same index $l$ of law $w$. Their overlap is at least the probability all sampled records agree. It suffices to bound that probability from below for each deterministic $l$, uniformly, since the mean errors in (5) vanish also for fixed shifts $D_i=O(B)$. Start all groups at this common index and use the common real input $U=M+\zeta$ translated by $D_i$.

Fix $c<\tau<1$. Project all records jointly to additional depth $W=\lfloor\tau a\rfloor$ by the steps of §2.1, with the full octave as source, and with nominal durations less than $(1-\tau)a/40$. This time use the actual deterministic count kernels on bins as in TP (8). The [count reset](CollatzCountReset.md) (1)–(2) applies with parameter $a$ and arbitrary translated sites. At depth $V$, subtract the least current index $q_0$ and rescale $U,D_i$ by $b(V,q_0)$, leaving only $O(\sqrt a)$ relative indices. The argument length is at least $R2^{a+m-v-V}$, so it supplies the required periods. The auxiliary shift for an increment $w'$ can use length $2^{v+V+w'-(\log a)^2}$ at the original scale as in TP §2.1. Its effect on the source law is negligible, its rescaled length is comparable to $2^{w'-(\log a)^2}$ and the lower freezing error vanishes. The same steps as TP §2.2 are therefore valid, keeping the full record equality event as in RL §3.1. We obtain (in the units of §2) TP (7) at each step for any **common** step test in $[0,1]$, with comparison to an independent normal increment of variance the step's proportion of $a$.

At depth $W$ the shifts change the floor arguments by $O(2^{(c-\tau)a+o(a)})$ before rounding. With the selected indices fixed, drop all shifts at cost $o(1)$ in probability, by uniformity on a long real interval. The selected indices are independent of $U$ in the projected law. Each terminal bin now has a single record given $U$, common across the sites using that bin. For this fixed $U$, express the equality indicator as a sum over its distinct bin records of products of the common indicator of that record. The number of terms is bounded by the fixed number of terminal bins. Propagate each product backwards by TP (7), using zero test values outside the retained bins. At each step the lower test is the product of one and the same univariate function on the preceding bins, obtained by averaging over the independent normal increment. This gives, up to $o(1)$ at fixed mesh, the equality probability with independent Gaussian transitions. The original projection errors are paid once, before this comparison.

By LS §3 and the same mesh limits as in §2.2, the resulting lower bound is the probability of common survival from independent $N(0,\tau)$ positions run in one coalescing flow for time $1-\tau$. Let $\tau\downarrow c$ to prove (11).
