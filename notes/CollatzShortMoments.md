# Local fractions in windows of subpower width

As in the [short window estimate](CollatzShortWindows.md), let $f$ be an invariant binary label of natural mean $h$ for the shortcut map, $x=\log_2 X$, $a=\log_2D$ and $d=1-(\log_2 3)/2$. Now take
$$
                  a\longrightarrow\infty,\qquad a=o(x).
$$
For $n$ uniform on the integers from 1 through $X$ let
$$
 Z_X=\frac1D\sum_{i=0}^{D-1} f(n+i),\qquad H_X=\mathbb E f(n),\qquad
 \sigma=\sqrt{a/x},\qquad A=\frac{h(1-h)}{\sqrt\pi}.
$$
Let $\phi,\Phi$ be the standard normal density and distribution function. We will prove, for every continuous $F$ on $[0,1]$,
$$
 \lim_{X\to\infty}\frac{\mathbb E[Z_X(1-Z_X)F(Z_X)]}{\sigma}
       =2A\int_{\mathbb R}\Phi(u)(1-\Phi(u))F(\Phi(u))\,du .         \tag{1}
$$
In particular for $0<b<c<1$,
$$
 \begin{aligned}
 \Pr\{b<Z_X<c\}&=\big(2A(\Phi^{-1}(c)-\Phi^{-1}(b))+o(1)\big)\sigma,\\
 \operatorname{Var} Z_X
     &=H_X(1-H_X)-\left(\frac2\pi h(1-h)+o(1)\right)\sigma .
 \end{aligned}                                                       \tag{2}
$$

The variance agrees to first order with the small-exponent expansion of the [fixed power law](CollatzLocalFractions.md), with centering adjusted for the actual sample mean. The first line gives the probability of any fixed range of local fractions bounded away from the two extremes. It does not apply at the endpoints. When $a=o(\sqrt x)$ and $0<h<1$, seeing both labels has order $a/\sqrt x$ by the short window estimate, larger by a factor of order $\sqrt a$.

For each fixed integer $m\ge2$ let $R_m$ be the range of $m$ independent standard normals. We also obtain
$$
               H_X-\mathbb E Z_X^m
                =\big(A\,\mathbb E R_m+o(1)\big)\sigma.             \tag{3}
$$
The following proof identifies which members have each label in windows with a substantial proportion of each.

## 1. A sample at the time of contraction

Choose $m$ indices $i_1,\ldots,i_m$ independently and uniformly in $[0,D)$ with replacement, independently of the fair binary anchor. Define
$$
 t=\lceil(a+a^{3/4})/d\rceil,\qquad
 Y_i=2\sqrt{d/a}\,(q_i(t)-t/2),
$$
where $q_i(t)$ is the odd count from $n+i$. Then the pairs $(i_j/D,Y_{i_j})$ converge jointly to independent pairs each consisting of a uniform $[0,1]$ variable and an independent standard normal. Moreover the maximum absolute $Y_{i_j}$ has bounded second moment.

We detail the independence argument. Constrain each $i_j/D$ to any fixed interval of positive length in $[0,1]$. This leaves independent indices with atoms $O(1/D)$ and each path still has fair successive parities over the anchor. Expose the indices at the start and the anchor bits one at a time. Each centered count is a martingale with conditional step variance $1/4$. The product of two parity signs is predictable since switching the next bit reverses both signs.

Apply the [record argument between independently chosen offsets, §2.2](CollatzRotationProfile.md) with block length $b=\lfloor a^{3/4}\rfloor$. For precision, use full blocks starting at $s=b,2b,\ldots$ with $ds\le a-b-1$ and $s+2b\le t$. Only $O(b)$ other positions remain. For each path take its first crossing of depth $ds$ by $l-\alpha q_i(l)$, where $\alpha=\log_2 3$. With probability $1-o(1)$ every crossing is within $O(\sqrt a\log a)$ of $s$, by the binomial bounds simultaneously over $l\le t$. At a fixed anchor and prescribed crossing time $l\le t$ the count is fixed, the slope is in $(2^{-ds-1},2^{-ds}]$ and the affine intercept is in $[0,l/2]$. Thus the endpoint ranges over an interval of length $O(D2^{-ds})$ and each value has $O(a2^{ds})$ preimages. A prescribed next word of $b$ parities fixes one residue modulo $2^b$. Consequently the mass of the joint test of that time and that word is $O(a2^{-b})$ at a fixed anchor.

The tests for two indices are independent at this fixed anchor. For independent uniform words the products of signs on the time overlap with each other and the nominal block are independent fair signs. The mass with absolute sum above $\sqrt b\log a$ there is therefore $O(a^2\exp(-(\log a)^2/2))$ at prescribed times. Sum over all time pairs and blocks before imposing the good crossing event. The overlap losses per block are $O(\sqrt a\log a)$, giving a total sign product sum $o_{\Pr}(a)$ for every pair. Hence the scaled predictable covariance matrix tends to the identity. The bounded-step martingale central limit theorem as in [the rotation profile, §3](CollatzRotationProfile.md) proves the normal limit. Removing the fixed interval restrictions gives the joint assertion with positions. The second moment bound follows from the single binomial marginals.

## 2. The cost of later ties

For any two fixed indices let $g_l=|q_i(l)-q_j(l)|$. Uniformly in the indices and $v\ge t$,
$$
                  0\le\mathbb E g_v-\mathbb E g_t\ll1 .             \tag{4}
$$
In fact at $t$ the normalized offset $z$ of the ordered pair satisfies
$$
       |z|\le F_i(t)+F_j(t)+2^{a-t+\alpha\min(q_i(t),q_j(t))},
$$
where $F_i,F_j$ are the affine intercepts. This follows by cancellation after dividing the higher state by the power of three for the count gap. Each intercept has bounded square-root moment by contraction. The last term is at most one except on a set of probability $\exp(-\Omega(\sqrt a))$ by the binomial tail, and at most $\exp(O(a))$ always. Thus $\mathbb E\log(2+|z|)\ll1$.

Conditionally at $t$, spend $\lceil C\log(2+|z|)\rceil$ further steps reducing the square-root moment of the normalized offset to a bounded quantity, using the [pair contraction](CollatzFairPairProof.md). During those steps the expected change of the absolute gap is bounded by the square root of the number of steps, by the signed gap martingale. If the horizon is shorter, stop there. The subsequent expected gain is bounded by the visit estimate of that same proof. Averaging gives (4).

For any fixed number of samples the same conclusion holds for their range, with constant depending only on their number. Sort by count at $t$ and bound the later span by the sum of later adjacent absolute gaps in this order. The conditional increases are nonnegative and can be bounded in sum by taking all pairs. Consequently
$$
   \mathbb E_{i_1,\ldots,i_m} L(\{i_1,\ldots,i_m\})
       =\sqrt{\frac{a}{4d}}\big(\mathbb E R_m+o(1)\big)              \tag{5}
$$
by §1 and uniform integrability. Here $L$ is the limiting expected fair span from the short window estimate.

## 3. All moments

Return to the actual sample through $X$. Conditional on $n$, drawing the $m$ offsets gives independent label tests with success probability $Z_X$. The chance of a one in the first draw and at least one zero in the others is $\mathbb E(Z_X-Z_X^m)$. Also $\mathbb E Z_X=H_X+O(D/X)$ by translation. Use [the uniform gain estimate, (2)](CollatzShortWindows.md) with the colors reversed for each realized offset set. Its error after averaging is $o(\sigma)$ by (5), and this proves (3), since $2\sqrt{d/\pi}\,h(1-h)/(2\sqrt d)=A$.

For $m\ge1$,
$$
  \mathbb E R_m
    =\int_{\mathbb R}\!\left(1-\Phi(u)^m-(1-\Phi(u))^m\right)du
    =2\int_{\mathbb R}(\Phi(u)-\Phi(u)^m)\,du .
$$
The first integral counts points between the sample extremes, and the second equality uses symmetry. Subtract consecutive versions of (3), including $m=1$ with zero main term. This proves (1) for each monomial $F(z)=z^{m-1}$. The total limiting mass is $A\mathbb E R_2=2A/\sqrt\pi$ by the absolute first moment of a normal of variance two. Polynomial approximation now proves (1). Subtracting $\mathbb E[Z_X(1-Z_X)]$ from $(\mathbb E Z_X)(1-\mathbb E Z_X)$ gives the variance in (2). For the interval probability divide the limiting weighted measure by $z(1-z)$ on $[b,c]$ and use the absence of atoms at the two boundaries.

## 4. Which members have each label

Suppose $0<h<1$ and condition on $b<Z_X<c$ for fixed $0<b<c<1$. Form the empirical probability measure
$$
             \nu_X=\frac1D\sum_{i=0}^{D-1}
                    \delta_{(i/D,\,Y_i,\, f(n+i))}.
$$
In this conditional law $\nu_X$ converges in distribution for the weak topology to the following random probability measure.

1. Draw $V$ uniformly on $[\Phi^{-1}(b),\Phi^{-1}(c)]$ and independently choose one of two orientations with equal probabilities.
2. For the given $V$ and orientation take the law of $(U,Y,B)$ with $U$ uniform on $[0,1]$ and $Y$ independently standard normal. In the first orientation set $B=\mathbf1_{\{Y<V\}}$. In the other set $B=\mathbf1_{\{Y>-V\}}$.

Thus $Z_X$ in this experiment converges to $\Phi(V)$. The locations in the original interval become independent of the two other coordinates in each limiting measure. In particular, on windows with a fixed positive proportion of each label, every subinterval of length at least $\eta D$ for fixed $\eta>0$ has fraction $Z_X+o_{\Pr}(1)$ simultaneously. This follows by approximating both endpoints on a finite grid, since the location marginal is uniform.

**Conditional pair calculation.** For fixed offsets $i,j$ the arguments of [the short window estimate, §§2–3](CollatzShortWindows.md) give
$$
 \Pr\{f(n+i)=0,\ f(n+j)=1\mid n\bmod2^t\}
           = A\sigma |Y_i-Y_j|+o_{L^1}(\sigma),                      \tag{6}
$$
uniformly over both offsets. Indeed at $N=\lfloor\delta x\rfloor$ the conditional error in (8) of that note is bounded in $L^1$ by $(O(\delta)+o_\delta(1))\sigma$ since $L(\{i,j\})\ll\sqrt a$. Take conditional expectation down to $t<N$. By the submartingale sign and (4), replacing the conditional expectation of $g_N$ by $g_t$ costs $O(1/\sqrt x)=o(\sigma)$. Pass through the same octaves as in that proof and let $\delta$ decrease to zero. The statement includes repeated indices with both sides zero.

**From pairs to a threshold.** Draw a fixed number $k\ge2$ of offsets with replacement. At the $t$-prefix sort them by $Y_i$. Formula (6) applies to any pair in this ordering, by summing the errors over the finitely many original pairs. The sum of the adjacent absolute gaps in $Y$ equals the extreme gap. Hence the expected number of label changes minus the chance of opposite extreme labels is $o(\sigma)$. This difference bounds the probability of two or more changes. Conditionally on the prefix and offsets, each single change at a particular edge in a particular direction consequently has probability $A\sigma$ times its $Y$-gap, up to $o_{L^1}(\sigma)$.

For $s\in\{0,1\}$ and $u\in\mathbb R$, let $\nu_{s,u}$ be the law of $(U,Y,\mathbf1_{\{Y<u\}})$ for $s=1$ and $(U,Y,\mathbf1_{\{Y>u\}})$ for $s=0$, with $U,Y$ as above. The gap of an edge is the integral of $du$ over thresholds giving precisely that edge. It follows for every bounded continuous test $P$ on $k$ triples, vanishing when all labels coincide, that
$$
 \lim_{X\to\infty}\sigma^{-1}\mathbb E
            \int P\,d\nu_X^{\otimes k}
       = A\sum_{s=0}^1\int_{\mathbb R}
                   \int P\,d\nu_{s,u}^{\otimes k}\,du.               \tag{7}
$$
Indeed §1 provides convergence in the unweighted prefix experiment. It applies here since the deviation of the low $t$ bits from fair sampling is $O(2^t/X)$, negligible even after multiplication by $O(\sqrt a)$ for the largest possible normalized span. Integration in the threshold gives a continuous test away from ties, bounded by a constant times the span, so the second moment bound in §1 justifies taking the limit.

Use two extra draws of opposite prescribed labels in (7), with an arbitrary bounded continuous test of the original draws. Thus the finite measures on probability measures
$$
  \sigma^{-1}\mathbb E\big[Z_X(1-Z_X)\delta_{\nu_X}\big]
     \ \Longrightarrow\
  A\sum_{s=0}^1\int_{\mathbb R}
     \Phi(u)(1-\Phi(u))\,\delta_{\nu_{s,u}}\,du .                     \tag{8}
$$
For clarity, compactify the real coordinate by adding $\pm\infty$. Products of integrals of continuous functions separate probability measures on the resulting compact space. Their span is uniformly dense in the continuous functions of a probability measure by Stone–Weierstrass. Equation (7) gives convergence on this algebra, and (1) bounds the masses. This proves (8) on the compactification and hence on the original space, since the limit gives full mass to measures supported on finite real coordinates.

The label-one proportion $z$ is a continuous function of the measure. Restrict to $b<z<c$ and divide by $z(1-z)$ in (8), which is permitted just as in (2). For $s=1$ use $V=u$, and for $s=0$ use $V=-u$. Normalizing gives exactly the law asserted in §4.
