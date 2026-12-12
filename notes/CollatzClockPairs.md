# Sums of two early starts and joint deadline laws

[Two starts in Lean for almost every sum](CollatzTwoTerms.md) · [Three starts in Lean](CollatzAdditive.md) · [Window clocks on paper](CollatzWindowProfile.md) · [Smooth curves](CollatzCurves.md) · [Conditioning on digits](CollatzPrefixPatterns.md)

**Every sufficiently large integer is a sum of two positive starts that both reach 1 early.** The proof in this chapter is on paper. It gives the asymptotic count at every large sum, the distribution in shorter intervals and an explicit correction when we condition on a long initial parity word.

Let $h$ be the density of starts reaching 1 and write
$$
 \alpha=\log_2 3,\qquad d=1-\alpha/2,\qquad
 \sigma_0^2=1/(4d^3),\qquad x=\log_2 X.
$$
A clock has cost $aL+bP$, where $L$ counts shortcut steps and $P$ counts odd inputs before the first visit to 1. Use $(a,b)=(1,1),(1,0),(0,1)$ for ordinary, shortcut and odd costs respectively. In particular the last two clocks refer to the shortcut path. Define
$$
        c=(a+b/2)/d,\qquad \chi=a\alpha+b,\qquad
        z_X=\frac{k-cx}{\chi\sqrt x}.
$$
A hit means a visit by cost $k$, including time zero. A start that never reaches 1 always misses. We allow $k=+\infty$ for a test of eventual convergence. Let $\Phi$ denote the standard normal distribution function.

## 1. Two summands

Take $X=N$. For each of two clocks and deadlines let $z_{i,N}\to z_i$ in the extended real line. Among the $N-1$ ordered pairs of positive integers $u+v=N$ the fraction of double hits tends to
$$
           h^2\Phi(z_1/\sigma_0)\Phi(z_2/\sigma_0).                \tag{1}
$$
One may also prescribe a miss at either or both places, replacing the indicated factor $h\Phi(z_i/\sigma_0)$ by its complement. The centering $x$ can be changed by $O(1)$ throughout.

For example use $x=1+\lfloor\log_2(N+1)\rfloor$, $c=3/(2-\alpha)$ and ordinary steps. Both summands reach 1 by $\lfloor cx+t\sqrt x\rfloor$ for a positive limiting proportion of the pairs, for **every fixed real $t$**. In the other direction put
$$
 R_N=\#\{1\le u<N:\ u\text{ hits by }\lfloor cx\rfloor,\
                    N-u\text{ misses by }\lfloor723x/100\rfloor\}.
$$
Then $R_N/N\to h(1-h)/2$, since $7.23>c$. By the [density theorem](CollatzNaturalDensity.md),
$$
 \boxed{\quad\text{Collatz}\quad\Longleftrightarrow\quad
    \forall m,J\in\mathbb N\ \exists N\ge\max(2,J),\quad mR_N<N .\quad} \tag{2}
$$
Both deadlines are computable by integer comparisons as in [the three-summand proof](CollatzAdditive.md). This test takes $N-1$ pairs per sum. The required small counts for arbitrarily large $m,J$ remain open.

## 2. A joint law for windows

We write WP for [Window profile](CollatzWindowProfile.md), SC for [Smooth curves](CollatzCurves.md) and PP for [Prefix patterns](CollatzPrefixPatterns.md). We use their paper inputs, including the [rotation profile](CollatzRotationProfile.md) and, for the general modulus result, the Subspace Theorem.

Take a uniform integer $n$ in $XI$ for a fixed compact interval $I$ of positive length. Use a fixed finite list $N_i=\lfloor X\phi_i(n/X)\rfloor$, with the hypotheses of SC (1). Thus the positive curves have Hölder continuous first derivatives bounded away from zero in absolute value. Almost everywhere the derivative ratios avoid both $2^{\mathbb Z}3^{\mathbb Z}$ and the exceptional set of [Resonance, §5](CollatzResonance.md). Signs may differ. At each $i$ choose either a single start $N_i$ or the block $N_i,\ldots,N_i+D_i-1$ with
$$
               \log_2 D_i/\sqrt x\to A_i\in(0,\infty).
$$
For singletons set $A_i=0$. Test for a hit somewhere in this list with the clock and deadline of index $i$, where $z_{i,X}\to z_i$.

**Joint law.** The hit events become independent. The limiting probability at index $i$ is the chance of at least one successful survivor at position $\le z_i$ in the following experiment. Use variance rate $\sigma_0^2$. Start coalescing Brownian motions on the interval
$$
         I_i=\left[-\frac{A_i}{2d},\
                 \frac{A_i}{\kappa-\alpha}-\frac{A_i}{2d}\right]   \tag{3}
$$
with $\kappa$ the [inverse cost](CollatzEarlyRange.md). Run for one unit of time. Mark the distinct final positions independently with success probability $h$. Use nested dyadic grids with both endpoints and take the limit, as in WP. A singleton gives $h\Phi(z_i/\sigma_0)$.

For (1) apply this to $\phi_1(w)=w,\ \phi_2(w)=1-w$ on $[\eta,1-\eta]$ with $X=N$. Their derivative ratio is negative. Let $\eta\downarrow0$ since the deleted pairs have proportion at most $2\eta+o(1)$.

### Conditional frequencies

For $0<\rho<1$ partition $XI$ into cells of comparable lengths $X^{1-\rho}$ and reveal the cell of $n$. For $\rho=0$ use just one cell. In the affine setting $N_i=a_i n+c_i$ of PP §1, with the same size and slope restrictions there, we can **also** reveal $n\bmod M$ with
$$
        M\le X^{1-\rho-\epsilon},\qquad
        \nu_2(M)/x\to\gamma
$$
for fixed $\epsilon>0$ and primes from a fixed finite set. In the curves setting take $M=1,\gamma=0$. Write $\mathcal D$ for the revealed data, $Y_i$ for the hit indicators and $H_i=\mathbb E[Y_i\mid\mathcal D]$. Then
$$
 \begin{aligned}
    \mathbb E\left|\mathbb E\left[\prod_i Y_i\mid\mathcal D\right]
                                  -\prod_i H_i\right|&\to0,\\
           (H_i)_i&\Longrightarrow (H_i^*)_i
                         \quad\text{independently}.
 \end{aligned}                                                    \tag{4}
$$
The same conclusion holds on sublists and with complementary tests. The $r$th moment of $H_i^*$ is the probability of a hit in **each** of $r$ replicas of (3). Give them one common coalescing evolution for time $d\gamma$. From those positions run a separate coalescing system in each replica for time $1-\rho-d\gamma$. Combine all positions in one system for the remaining time $\rho$, then mark distinct survivors just once. In each replica use only the positions descended from that replica when testing its deadline.

For $\rho=0$ and a single start this becomes
$$
 H_i^*\ \stackrel{\rm law}{=}\
 h\,\Phi\!\left(\frac{z_i-\sigma_0\sqrt{d\gamma}\,G}
                         {\sigma_0\sqrt{1-d\gamma}}\right),
                     \qquad G\sim\mathcal N(0,1).                 \tag{5}
$$
Indeed the first displacement is shared, then the continuations, including marks, are independent because the separate endpoints have continuous distributions. In particular a positive fraction of low bits can cause a nonvanishing bias for a finite deadline, even though it causes none in the limit for the event of ever hitting 1.

## 3. Retaining the scores

We give the changes to the proofs of SC and PP. It is essential to retain the **absolute** displacement of every Brownian site. Translating an entire list does affect a deadline.

### 3.1. Score comparisons

At a current height $y$ and angle $s$ put
$$
     U_{y,j}=2^{y+\{s+\alpha j\}},\qquad
     S_{y,j}=j+P(\lfloor U_{y,j}\rfloor).
$$
Use an isolated symbol $\dagger$ on failure, fixed by all additions. At depth $V=x-y$ use the successful score
$$
       (S_{y,j}-x/(2d))/\sqrt x
       =\frac{j-V/(2d)}{\sqrt x}
                 +\frac{P(\lfloor U_{y,j}\rfloor)-y/(2d)}{\sqrt x}. \tag{6}
$$
Equivalently, writing $j=J+l$ and adding $\alpha J$ to the angle replaces the index by $l$ and adds $J$ to $S$. In all applications the limiting centered index on the right is tracked before any such change of coordinates.

At the start of an angular experiment of height $x$ one can take arbitrary lists $j/\sqrt x\to u$ as in SC §3, including any common phase. Use bounded continuous tests of (6) on the compactified line with isolated failure. We claim that the joint law of the scores is the independently marked law of SC §3 with successful values equal to their **final positions**. For a projection down to $Y=x-\lfloor(1-\Delta)x\rfloor$ the version of SC (4), (6) for these tests uses
$$
            j=\left\lfloor\frac{x-Y}{2d}+\sqrt x\,W(1-\Delta)
                                                    \right\rfloor ,
$$
at the original angle, where $W$ starts at $u$. The second term of (6) is still included at height $Y$.

Here is the comparison step. The parity counts and the two-copy estimate in SC §§1,3 do not involve the terminal tests. Stop at the first crossing of depth $v$ in a step, with actual odd count $q$. For the upper box endpoint choose the count $l$ of WP §2.2, satisfying
$$
               q\le l\le q+\delta\sqrt x+O(x^{.45})
$$
outside negligible tails, with mesh $\delta$. Equations (2)–(3) of WP and the comparisons there give, simultaneously over this range, equality of $S_{y,j}$ and $S_{y-v,j+l}$ except on probability $O(\delta)+o(1)$. The comparison starts at the actual count, then uses bounded index increments on the entire range, before any restriction by the joint count box. It applies on the selected cells of SC §1.2 as well. The proof there leaves a positive fraction of $x$ fresh bits after the crossing prefix. The pair bounds used for labels therefore give exactly the same error for odd charges by WP §2.1. For clarity, a comparison of bounded shifts at equal charge needs equality of the subsequent odd counts as well as the states. The fair merger has both properties, and prefixes and comparison paths are still above 1 before merging. One can shorten each fresh comparison to a sufficiently small fixed fraction of the remaining height for this last condition, since $T(m)\ge m/2$.

At a fixed box the lower test is constant between the very same floor jumps as in SC. Hence freezing it under the auxiliary translation and integrating out the box proceeds with the same error. Adjusting the new index by $O(\delta\sqrt x+x^{.45})$ to the rounded Brownian index costs $O(\delta)+o(1)$ by WP adjacency on these marginals. In particular the guard term $x^{.45}$ can be discarded. The common index addition used to ensure nonnegative delays in the local torus proof is undone for **both** indices before comparison of scores. Rounding the total depth by a bounded integer can be avoided by setting the final decrement to reach $Y$ exactly as in SC §1.3. This proves the claimed projection by finite iteration, using Brownian scaling and the continuity and truncation argument of WP §2.3. The same proof works at any fixed starting height comparable to $x$ after the corresponding rescaling.

### 3.2. Ending the projection on curves

To see the unconditional limit use SC §3 with the cell parameter $\Delta/2$, then send $\Delta$ to zero. The second term of (6) at $Y$ is negligible on success in these successive limits by tightness in the [one-start law](CollatzGaussianClocks.md). Indeed the Brownian indices are integrated independently of the sampling variable and the angular marginal densities remain bounded under every deterministic shift. For each attachment pattern the Brownian endpoint subprobability density converges in $L^1$ as in WP §2.3. Incorporate the continuous test of the surviving positions into that density, with the unsuccessful coordinates fixed at $\dagger$ for each prescribed choice of marks. The product-box approximation and rotation average in SC §3 then give independent marks, since the ratio of the rotation length to $\sqrt Y$ becomes arbitrarily large. This proves the unconditional claim. It also applies to the families of affine curves used at the end of PP §6, by the uniform derivative bounds there.

For cells with $\rho>0$, take $\Delta>\rho$ and compare two real samples from the same cell at the final height. For each fixed terminal index the cost of changing the sample in (6) is bounded by SC (5) for equality of the scores, by the equal-charge observation in §3.1. The same index is used on the two samples. Thus for finite lists the cost tends to zero as $x\to\infty$ and then $\Delta\downarrow\rho$. This proves the conditional factorization by telescoping as in SC §2. For moments, independent replicas of the first motions are now evaluated at the common sample. Apply the unconditional angular result just proved to their combined finite lists at height $Y$. Subtract the common integer part of $(x-Y)/(2d)$ from the indices and shift the angle accordingly. At this height the centered starting positions in its own units tend to $W(1-\Delta)/\sqrt\Delta$. Multiplying the resulting scores by $\sqrt{Y/x}$ recovers (6) up to $O(x^{-1/2})$. This gives the common continuation of length $\Delta$ by Brownian scaling. Integrate in the positions by bounded convergence and let $\Delta\downarrow\rho$. This proves the two-stage assertion for real cells.

### 3.3. Also revealing a residue

For affine inputs and replicas from PP §4 use the index $J_i'$ of PP (4) in place of $j$ in (6). The replacement of the octave by (4) there changes no odd charge with high probability. At bounded dyadic factors the larger integer is an exact power-of-two multiple up to a bounded shift. The multiple adds zero odd steps and bounded shifts use the same equal-charge comparison on the full marginal. The estimates are made before conditioning on a cell or residue.

The count calculation of PP §§5.1–5.3 therefore applies unchanged. In PP §5.4 the rounding and bin comparison to (7) there preserves $S$ with the errors of §3.1 above. Equivalently restore the angular form at a fixed input index, compare across the depth change by WP, and restore PP (4) at the deterministic box representative. The latter change is between bounded dyadic multiples up to rounding, for each fixed bin, so it has vanishing cost before refining the bins. The common shift and freezing argument has unchanged jump bounds. The update thus gives precisely (6) with the centered indices of PP (7).

Follow PP §6. Resampling the continuous residue independently at terminal depth changes no floor with high probability. For $\rho=0$ apply §3.2 separately in the different replicas. For $\rho>0$ change to one common cell sample as there, then apply §3.2 to the combined list. In both cases keep the factor $\sqrt{Y/x}$ when returning to (6). This gives the three stated durations. Products of the conditionally sampled tests determine the moments of the conditional frequencies. Factorization in mean square follows by expanding the square as in PP §2, since each curve has the same number of tested replicas in all three terms and distinct curves have independent limits. Compactness and polynomial approximation give the joint convergence in (4).

## 4. Transferring to actual integer windows

Take $m=\max_i\lceil44\log D_i\rceil$ with $D_i=1$ for a singleton. We can enlarge $m$ by a fixed amount so all the reference delays below are nonnegative on the compact ranges. At height $y=x-m$ a dyadic grid on $[0,A_i/(\kappa-\alpha)]$ uses the indices from SC §5,
$$
         j_u=\left\lfloor\frac{m-\log_2 D_i}{2d}
                                              +\sqrt x\,u\right\rfloor .
$$
For singletons take just $u=0$. The centered index $(j_u-m/(2d))/\sqrt x$ tends to $u-A_i/(2d)$, giving precisely (3). In §3.2 this same conclusion follows by using $y$ as initial height, then subtracting $m/(2d\sqrt x)$ from the scaled scores and using $y/x\to1$. In §3.3 the initial depth in PP is $V_0=m$ and the centering in (6) already includes this change.

For each fixed grid, with probability tending to one we can select one actual block member per grid point by its prefix as in SC §5. After $m$ steps its charge $q$ satisfies $q=dj_u+o_{\Pr}(\sqrt x)$. The comparison there with the corresponding angular start gives **exact equality** of the total odd charge at a successful first visit or common failure, up to probability $o(1)$. Indeed the selected state has the form $3^q V+c'$ on the common suffix $V$. Spend $p=\lfloor\log_2\phi_i(w)+\alpha j_u\rfloor$ more steps, then apply the charged merger of WP §3 with initial gap $q+\operatorname{Bin}(p,1/2)-j_u=o_{\Pr}(\sqrt x)$ on the fair bits, as in SC. Before the comparison ends fewer than $x/2$ steps have been used and all original starts are comparable to $X$. The reference with index $j_u$ carries that odd charge at the start. For a singleton the same comparison works with $q$ the ordinary binomial prefix count. Continuous sampling and integer rounding are interchangeable here as in SC §5 or PP §4. In particular a bounded change to a growing block's anchor changes the deadline test at $O(1+X/D_i)$ locations by counting long runs of deadline misses. For singletons use equality of the charged pairs for bounded shifts. These marginal bounds suffice jointly in each fixed number of replicas.

On successful selected paths the original score is now (6). Formula (6) of WP gives
$$
 \frac{aL+bP-cx}{\chi\sqrt x}=\frac{P-x/(2d)}{\sqrt x}+o_{\Pr}(1)
$$
there, since $\log_2(N_i+j)=x+O(1)$ and the successful odd counts are $O_{\Pr}(x)$ by the finite-grid law. The limiting successful positions have continuous marginals, so bounded continuous tests can be replaced by the deadline indicators, also for limiting thresholds $\pm\infty$ by tightness. Thus a grid hit implies a real block hit outside a set of probability $o(1)$.

The marginal **whole** block hit probability has the grid limit by WP (1). Indeed pass from prefixes of length comparable to $X$ to subintervals by subtraction and then to the bounded continuous input density by step approximation, as in SC §5. This remains valid when $h=1$. Consequently the grid test approximates the block test in mean absolute error as $X\to\infty$ and then the grid mesh goes to zero. For singletons we already have the full comparison. The same bounds work inside (4) by conditional expectation and telescoping. The grid probabilities in the stated experiment have limits by consistency and monotonicity of the hit events. This finishes (1) and (4).

## 5. What remains possible after conditioning?

For every finite $z_i$, one has
$$
                         0<H_i^*<1\qquad\text{almost surely}.       \tag{7}
$$
For $z_i=+\infty$ this also holds when $h<1$. Thus, with these restrictions on each threshold, for **every** sequence $\eta_X\downarrow0$, the fraction realizing each prescribed pattern of hits and misses is at least $\eta_X$ with probability tending to one over the revealed data. This follows by (4) for complemented sublists and testing the product limit against fixed closed intervals near zero. In particular selecting any positive proportion of those data cannot make the pattern have vanishing conditional probability.

Here is a justification of strict positivity. Condition in the experiment on the common first stage on countable nested grids. For the shared final stage of duration $\rho>0$ use a coalescing flow on the line with independent marks at its distinct terminal points as in [Local fractions](CollatzLocalFractions.md). It gives a nondecreasing terminal-position map and a mark at every starting point up to a null set, sufficient for inputs with continuous densities independent of this flow. At $\rho=0$ simply use the probabilities of fresh independent marks after each middle stage. The middle stages are independent given the common stages. Their conditional hit probability on the nested grids increases to a variable with all the moments of $H_i^*$.

For $\rho>0$ there are almost surely intervals of positive length whose common terminal point is below the finite threshold and marked success. Indeed take negative integer initial positions tending to $-\infty$. Their images tend to $-\infty$ by the Gaussian tail bound and Borel–Cantelli, giving infinitely many distinct such candidates. The marks are independent with $h>0$. Each fixed integer almost surely lies inside a constant interval of the position map by the two-path meeting formula as its neighbors approach it. The same reasoning gives intervals above any finite threshold, and intervals marked failure if $h<1$. For an infinite threshold use only the marks.

After the first stage the extreme positions are finite. The strictly positive middle duration allows both extremes to meet and land in **any** given open interval with positive probability. For example require meeting before half the duration and then use the positive Gaussian transition density. Order puts the whole list at the same point, uniformly in the refinement. For $\rho>0$ use the intervals just exhibited to force a hit or to force a miss. For $\rho=0$ use an interval below or above the threshold and the fresh mark as appropriate. This proves (7).

In particular for each fixed $0<\lambda<1$, each fixed interior fraction of $[1,N]$ and each fixed finite pair of normalized deadlines, almost every cell of length comparable to $N^\lambda$ contains at least $\eta_N N^\lambda$ representations with both summands early, for any $\eta_N\downarrow0$. The statement also holds with either deadline test reversed. If a counterexample existed, the same conclusion would hold for the mixed test in (2). We have no upper bound contradicting that conclusion.

## 6. A finite check

The [pair verifier](../checks/verify_clock_pairs.py) and [its output](../checks/results/clock_pairs.txt) use the bit length of $N+1$ for $x$. Within each bit length, form the indicator polynomials $A,B$ of positive central hits and positive misses at the later deadline. The coefficients of $A^2$ and $AB$ count respectively the ordered double hits and $R_N$. Packing coefficients into base $256^w$ with $256^w$ greater than the number of coefficient slots in either factor prevents carries. The verifier uses ordinary steps for the convolution and counts pairs directly with a separate shortcut calculation through 1024 and at six larger sums.

For $2\le N\le262144$ the smallest double-hit fraction is $46376/130898$ at $N=130899$. The first mixed pair is $(1,27)$ at $N=28$. At 35 bits the deadlines first differ. In the pair $(2^{34},243204096)$ the second start reaches 1 at ordinary step 253, so this pair contributes to neither count. These are finite checks only. A mixed pair at a finite deadline can consist of two convergent starts.
