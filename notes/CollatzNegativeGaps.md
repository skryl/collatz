# Negative association and missed Collatz windows

Let $T$ be the shortcut Collatz map and let $f$ be an invariant binary label of positive natural density $h$. For $n$ uniform through $X$ let $M_X(D)$ be the chance of missing that label on $n,\ldots,n+D-1$. Put
$$
 \alpha=\log_2 3,\qquad d=1-\alpha/2,\qquad
 \kappa=1.64179412077\ldots,\qquad \lambda=2d^{3/2}/\sqrt\pi,
$$
where $\kappa>1$ is specified by $\kappa\log\kappa-(\kappa-1)\log(\kappa-1)=\log3$. The following bounds use [the critical sets theorem](CollatzCriticalSets.md) and [the inverse cost theorem](CollatzFullEntropy.md). If
$\log_2 D/\sqrt{\log_2 X}\to A\in(0,\infty)$ and $B=A/(\kappa-\alpha)$ then
$$
   (1-h)^{1+\lambda B}\ \le\ \lim M_X(D)\
                \le\ (1-h)\exp(-\lambda h B).                      \tag{1}
$$
Here $\lambda/(\kappa-\alpha)>1.87$. See the [finite checks](../checks/results/angular.txt) for a lattice test of the gap inequality.

For $0<h<1$ let $\rho_h$ be the limiting rate of [the rotation profile](CollatzRotationProfile.md), §7.1. At **every** $B>0$ we also have
$$
         (1-h)e^{-\rho_h B}\ \le\ \lim M_X(D)\ \le\ e^{-\rho_h B}.
                                                                      \tag{2}
$$
Thus the limiting rate alone determines the finite-window probability within a factor $1/(1-h)$.

## 1. The gaps of finitely many coalescing motions

Take ordered coalescing Brownian motions $X_0,\ldots,X_m$ with fixed starting points and a common variance rate $\sigma^2>0$. Distinct motions run independently and any two that meet stay together. Write
$$
          G_i=X_i(1)-X_{i-1}(1),\qquad I_i=\mathbf1_{\{G_i>0\}}
                        \qquad (1\le i\le m).
$$
For disjoint index sets $J,K$ the indicators are negatively associated, in the sense that for any two coordinatewise nondecreasing real functions $F,H$ on the corresponding binary cubes,
$$
          \mathbb E F(I_J)H(I_K)\le
                            \mathbb E F(I_J)\,\mathbb E H(I_K).    \tag{3}
$$
The same holds for two nonincreasing functions by negating both.

We give a lattice proof. Start ordered walks at positions of the same parity in $\mathbb Z$. On each integer step, independently for each occupied site, choose one fair sign and move all particles there together by that sign. Equivalently put independent arrows on all space-time sites. The update preserves order, since distinct occupied sites are at least two units apart. Once two particles coincide they remain together.

We prove the analogue of (3) for the final gaps themselves, with any bounded nondecreasing functions of their coordinates. Induct on the number of steps. At zero steps the claim is immediate. Given the first signs, the inductive inequality applies to the remaining steps. It suffices to bound the covariance, over the first signs, between the two conditional expectations of the final tests.

For a given occupied site the particles there form a consecutive block of indices $a,\ldots,b$. Change its first sign from negative to positive, fixing all other first signs **and all later arrows**. Then all particles outside that block have unchanged positions at every time. Those inside it have a common final position which can only increase. Only the gaps indexed by $a$ and $b+1$ can change, omitting indices outside $1,\ldots,m$. The first can only increase and the second can only decrease.

Thus each first sign either affects only one conditional expectation, or affects both in opposite monotonic directions since $J,K$ are disjoint. These directions do not depend on the other signs. Average away all signs affecting only one expectation, separately in the two factors, and reverse the other signs if needed. We are left with an increasing and a decreasing function on independent signs, whose covariance is nonpositive by the product correlation inequality. One can also prove this by conditioning on one sign at a time, since the covariance on a single sign is a quarter of the product of the two increments. This completes the induction.

Scale the space lattice by $\sigma/\sqrt N$, use $N$ steps and choose even starting sites approximating the given points. The joint terminal gaps converge in law to the Brownian gaps. Indeed both systems can be formed from independent labeled drivers by retaining the lowest surviving index at each meeting. Use Donsker's theorem on the finite list of independent drivers. Almost surely the first meeting strictly before the horizon is unique, and the relevant independent Brownian difference changes sign arbitrarily soon after that meeting. Uniqueness follows since three independent paths cannot meet simultaneously, by polarity of a point for planar Brownian motion, and the same argument handles simultaneous independent pairs. A meeting at the fixed horizon has probability zero. The lattice paths cannot cross without meeting, so the first meeting times converge under uniform convergence of the independent drivers. Apply the same argument successively after deleting a driver, using the strong Markov property. Equal initial points can be merged before starting. This proves the assertion on convergence. For bounded continuous nondecreasing tests the inequality now passes to the Brownian gaps. To obtain (3), replace each indicator by $\min(1,rG_i)$, extending each test to the full cube by multilinear interpolation. These extensions are continuous and nondecreasing, as is seen by taking the expectation of the test on independent Bernoulli variables of the prescribed means. Let $r\to\infty$.

## 2. Exponential bounds and convex order

Use $\sigma=1/(2d^{3/2})$. If the consecutive initial gaps are $u_i$, put $p_i=\operatorname{erf}(d^{3/2}u_i)$, the nonmeeting probabilities by reflection. The number of survivors at time one is $1+S$ with $S=\sum I_i$. Give each survivor an independent success mark of probability $h$. The chance of no success satisfies
$$
      (1-h)\,\mathbb E\prod_i(1-hI_i)
             \le (1-h)\prod_i(1-h p_i),                            \tag{4}
$$
where the first expression is the exact probability and the inequality follows by repeated use of (3) on nonnegative decreasing products. By Jensen its lower bound is $(1-h)^{1+\sum p_i}$.

More generally $S$ is bounded above in convex order by a sum of independent Bernoulli variables with the same probabilities. Indeed write the last contribution to any convex test $\phi(S)$ as
$$
 \phi(S-I_m)+I_m\{\phi(S-I_m+1)-\phi(S-I_m)\}.
$$
The expression in braces is increasing in all other indicators, so replacing $I_m$ by an independent copy can only increase the expectation by (3). Iterate on the other indices. In turn the independent sum is bounded above in convex order by a Poisson variable of mean $\sum p_i$. Each Bernoulli variable is so bounded by the corresponding Poisson variable by the supporting line through 0 and 1 on the nonnegative integers, and independent convolution preserves this comparison.

Refine a grid on $[0,B]$ with endpoints included. Then $\sum p_i\to\lambda B$ and the product in (4) tends to $\exp(-\lambda h B)$. By the critical sets theorem the limiting probability of no success is both $\Psi_h(B)$ of the rotation profile and $\lim M_X(D)$ in the stated regime. This proves (1). The case $h=1$ follows already from testing a single point. The inequality $\lambda/(\kappa-\alpha)>1.87$ follows for example from $1.58496<\alpha<1.58497$, $\kappa<1.6418$, $\pi<22/7$. If one uses only the upper estimate (13) of the rotation profile, (1)'s upper bound holds for the limsup with $B=A/d$ independently of the optimal inverse cost.

## 3. Joining two intervals

Let $0<h<1$. On two adjacent grids sharing one point, $S$ on the joined grid is the sum of the two counts of surviving gaps. By (3) the factors $(1-h)^{S}$ for the separate counts have nonpositive covariance. Their marginal laws are unchanged when the other grid is inserted by consistency of coalescing motions. Thus
$$
 \Psi_h(B)\Psi_h(C)\ \le\ \Psi_h(B+C)\
             \le\ \Psi_h(B)\Psi_h(C)/(1-h).                        \tag{5}
$$
The right inequality follows by refining both grids. The left is §7.1 of the rotation profile, by coupling the joined and independent grids. Iterate (5) on $r$ adjacent copies of length $B$, take $r$th roots and let $r\to\infty$ to obtain (2). No formula for the rate or infinite point process input is needed.

## 4. Conditional gains under doubling, with a revealed prefix

Here is a direct estimate for the cumulative elimination in [the research plan](../plans/001-full-collatz-conjecture.md), Phase 3B. Assume $0<h<1$. Write $x=\log_2 X$, $c=\kappa-\alpha$ and
$$
 F_X(j\mid\omega)=\Pr\{\text{miss on the first }2^j
                      \text{ offsets}\mid\omega\},\qquad
 \omega=n\bmod 2^{\lceil C\sqrt{x}\rceil}
$$
for any fixed $C\ge0$. Take any fixed $T>0$. Uniformly and simultaneously in $0\le i\le j\le T\sqrt{x}$, set $z=(j-i)/(c\sqrt{x})$. Then
$$
 \Psi_h(z)-o_{\Pr}(1)\le
        \frac{F_X(j\mid\omega)}{F_X(i\mid\omega)}
       \le\frac{\Psi_h(z)}{1-h}+o_{\Pr}(1)
       \le e^{-\lambda h z}+o_{\Pr}(1).                         \tag{6}
$$
The probability here concerns the revealed prefix. Except on a set of prefixes of probability tending to zero all denominators exceed a positive constant depending only on $T,h$. Thus the errors can also be taken in mean absolute value with, for example, zero assigned to undefined ratios. The bounds allow both indices to be chosen adaptively from the prefix.

Indeed,
$$
 \max_{0\le j\le T\sqrt x}
  \left|F_X(j\mid\omega)-\Psi_h(j/(c\sqrt x))\right|
             \longrightarrow 0\quad\text{in }L^1.               \tag{7}
$$
For $j=\lfloor t\sqrt x\rfloor$ with fixed $0<t\le T$, start with the prefix length $m=\lceil44\log(2^j)\rceil$ of the critical sets theorem. For a shorter revealed prefix apply conditional expectation to its estimate (1). For a longer prefix one can proceed as follows.

At length $m$ all but a vanishing proportion of prefixes yield $O(m^2)$ distinct states with their counts, by §4 of the critical sets theorem. For each surviving state, the additional inputs are individually fair bits in law under full periods, since its stride on the fresh integer is odd. There are only $O(\sqrt{x})$ additional bits. Hoeffding and the union bound show that all centered count increments are $o_{\Pr}(\sqrt x)$ simultaneously. The replacement of full periods by sampling through $X$ has a vanishing error. The extended states still number $O_T(x)$ including their counts. Their offsets have size at most $\exp(O_{C,T}(\sqrt{x}))$ by the affine formula. The conditional comparison (5) there thus applies on the longer prefix exactly as in its §4. The normalized Brownian starting set has changed only by a common translation and a vanishing Hausdorff error in probability, so gives the same limit. For $j=0$ use that same comparison with a single point. Finally a fixed finite mesh in $[0,T]$, monotonicity and continuity of $\Psi_h$, with $\Psi_h(0)=1-h$, prove (7). The lower bound in (1) gives the denominator bound and (5) proves (6).

In particular define the conditional gain $r_j(\omega)=1-F_X(j+1\mid\omega)/F_X(j\mid\omega)$ whenever this is defined. Uniformly over the same ranges,
$$
   \sum_{l=i}^{j-1} r_l(\omega)
             \ge \frac{\lambda h}{c}\frac{j-i}{\sqrt{x}}
                                  -o_{\Pr}(1).                     \tag{8}
$$
To see this first use logarithms in (6) to bound $\sum -\log(1-r_l)$. By (7) the largest $r_l$ tends to zero in probability and the total logarithmic loss stays bounded in probability, so the difference of the two sums tends to zero. This is a lower bound over many consecutive scales. It gives neither a positive gain at each doubling nor an unbounded cumulative gain through fixed critical width.
