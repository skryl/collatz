# Partial mergers and a subquadratic coverage test

Use [Critical law](CollatzCriticalLaw.md) (CL), [Early range](CollatzEarlyRange.md) (ER), [Fair pairs](CollatzFairPairProof.md) (FP), [Rotation profile](CollatzRotationProfile.md) (RP), [Every residue](CollatzUniformResidue.md) (UR) and [Prefix coverage](CollatzPrefixCoverage.md) (PC). Write $T(2n)=n$, $T(2n+1)=3n+2$, and keep counting odd inputs even after visits to one. Let
$$
       a=\log_2 D,\qquad \alpha=\log_2 3,\qquad d=1-\alpha/2,\qquad
       \Gamma_0=\frac d{\kappa-\alpha}=3.65\ldots
$$
with $\kappa$ from [Full entropy](CollatzFullEntropy.md). Unmarked logarithms are natural.

## 1. Two results

**Partial merger theorem.** For a uniform binary anchor run the $D$ consecutive starts for $N$ shortcut steps. Let $K_N$ be the number of distinct pairs consisting of final state and odd count. This statistic is determined by the low $N$ bits. Suppose
$$
             a/\sqrt N\longrightarrow\infty,\qquad
             a/N\longrightarrow0.
$$
For each fixed positive integer $k$,
$$
       \lim\frac N{a^2}\log\Pr(K_N\le k)
                        = -\frac{\Gamma_0^2}{k}.                 \tag{1}
$$
One can additionally require every count to lie within $C_k a$ of $N/2$, and every pair of surviving states, in increasing count order, to have the form $W,3^gW+c$ with $g$ the count difference and $|c|/3^g\le N^{50}$. The answer is unchanged for exactly $k$ classes. At $k=1$ this recovers ER §5.

**Coverage theorem.** Put $x=\log_2 X$ and suppose
$$
                a/\sqrt x\longrightarrow\infty,\qquad
                a/x\longrightarrow0 .
$$
Take a binary label $f$ satisfying $f(Tn)=f(n)$ with natural mean $h<1$. Sample $n$ on $[X,2X)$ or $[1,X]$, optionally conditioning on one prescribed class modulo an odd integer $b\le X^{1-\eta}$ supported on a fixed finite set of primes, with fixed $\eta>0$. Then uniformly over those classes
$$
        -\log\Pr\{f(n+i)=0\text{ for all }0\le i<D\}
                                    =o(a^2/x).                      \tag{2}
$$
This replaces the positive upper coefficient from PC (4) by zero in the stated range. For $f$ the indicator of a visit to one, a bound by $\exp(-c a^2/x)$ on this missed fraction with **any** fixed $c>0$ along even one such sequence would prove the conjecture, by the [density equivalence](CollatzNaturalDensity.md). We do not prove that upper bound.

The idea is to drive $k$ pairs of extremes at the same time. The single fresh bit can steer them all because the signs have negligible average cross products over their common active steps. After reducing to $k$ classes we need only a positive probability of missing in all of them. The number $k$ is fixed while taking the large-scale limit and can be sent to infinity afterward.

We first prove the lower bound in (1) for $a\log N=o(N)$ in §§2–4. Sections 5–6 deduce (2) from a lower bound of this kind. Section 7 proves the matching upper bound in the same preliminary range. Sections 8–9 extend both bounds to the full range stated above.

## 2. Simultaneous steering

Use CL §§2,6 and ER §2, as in [Merger counts](CollatzMergerCounts.md) §3. At $M=\lceil44\log D\rceil$ with probability tending to one the slope of each path has already reached $1/D$ or less, and the span of the counts is $\Gamma_0 a+o(a)$.
Keep fair bits through
$$
          t_1=11M+8\lfloor N/(\log N)^2\rfloor=o(N).
$$
With high probability $m=O((a/\sqrt N)\log^2 N)$ classes remain there, all normalized offsets $|c|/3^g$ between representatives are at most $N^{30}$ and the counts centered by subtracting $t_1/2$ are $O(a)$ with span $\Gamma_0 a+o(a)$. Work conditionally on any such prefix.

Divide the count interval at $t_1$ into $k$ equal subintervals, assigning each representative to one bin with boundary cases resolved deterministically. Keep this assignment fixed. Whenever two representatives coincide in count and state delete one, even across bins. We need track only the undeleted representatives since a balanced merger persists. Call a bin live if it has at least two representatives. If there is no live bin, use fair bits from then on.

While there is a live bin use CL §3's pauses. At any tie of counts among distinct remaining representatives start a fair pause of $\lceil C\log N\rceil$ steps before checking again, truncated at $N$, with $C$ sufficiently large. Deletions still apply during pauses. At a step with all counts distinct and a live bin, called active, use the minimum and maximum count representatives in each live bin. A role $i$ is one of these two positions in one named bin, regardless of which representative fills it. Set $v_i=1$ for a minimum and $v_i=-1$ for a maximum.

At an active step the next odd indicator in role $i$ is $(1+\sigma_i e)/2$, where $e\in\{\pm1\}$ encodes the next anchor bit and each $\sigma_i=\pm1$ is predictable. This follows since all current odd strides are powers of three. At fixed $0<\delta<1$ use the law
$$
       \theta=\frac{(\Gamma_0+\delta)a}{kN},\qquad
       S=\sum_i v_i\sigma_i,\qquad
       \Pr(e=1\mid\text{past})=\frac{1+\theta S}2 .                 \tag{3}
$$
Only the current roles in live bins enter this sum. At inactive steps set $S=0$.

Let $J$ count started pauses and $P$ the number of paused steps. Just as in CL §3,
$$
        \mathbb E J=O(m),\qquad
        \mathbb E P=O(m\log N)=o(a).
$$
Indeed the conditional probability bias at every bit is bounded by $u=k\theta=o(1)$. Thus the FP square-root contraction coefficient increases by $O(u)$ and stays bounded strictly below one. All original $m$ representatives can be tracked through $N$, and the probability any pair's normalized offset ever exceeds $N^{50}$ is $O(N^{-7})$ by Markov and the union bound as in CL. At a pause starting with tied pair offset at most this cutoff, FP gives probability at least $3/4$ of balanced merger during the pause, including a fair continuation beyond the horizon if needed. Each such success removes at least one representative. This proves the estimates.

## 3. Sign products with an arbitrary small drift

For any distinct roles $i,j$ we claim
$$
           \sum_{\text{active with both roles}}\sigma_i\sigma_j
                                             =o_{\Pr}(N).          \tag{4}
$$
This argument uses only the bound $u$ on the bias and the expected number of pauses. Split the indicated steps into consecutive stretches following the same two representatives in these roles. Their absolute count difference $g$ is positive at the start of each such step. It changes by at most one, so it cannot cross zero inside a stretch. The two extrema in a bin persist through one active step before deletions, possibly tied at the end. Thus the number $R$ of stretches is $O(1+m+J)$, with expectation $O(m)$.

A move is a step at which $g$ changes, known before revealing the bit. Equivalently $\sigma_i\sigma_j=-1$. At a move the conditional probability of each direction differs from $1/2$ by at most $u$. At other steps of the stretch the gap stays put. Include in the change of the gap the last step of a stretch, following its two actual representatives before any deletion.

For every integer $L\ge1$,
$$
 \mathbb E\#\{\text{moves on these stretches from }g\equiv0\bmod L\}
                   \ \le\ N/L+O(uN+\sqrt{Nm}).                     \tag{5}
$$
To see this take an $L$-periodic potential on the integers satisfying
$$
         \frac{V(g+1)+V(g-1)}{2}-V(g)=\mathbf1_{L\mid g}-1/L .
$$
Its successive differences can be bounded by two, by taking partial sums of twice the right side and subtracting their average. A move contributes the right side plus $O(u)$ in expected increment. In telescoping over the stretches it is essential to bound the boundary terms **independently** of $L$. The total absolute net change of the gaps from start to end of each stretch has expectation at most $2uN+\sqrt{N\mathbb E R}$. Indeed remove the predictable drift, then the sum over stretches of expected squared martingale displacements is at most $N$. This follows by martingale orthogonality for each numbered stretch, as membership of a step in that stretch is known before the bit. Cauchy–Schwarz gives the assertion. Lipschitz continuity of $V$ now proves (5).

A stay at gap $g$ starting just after a move or at the start of a stretch has conditional expected duration, including the next move if present, at most $6+\nu_2(g)$ as in Merger counts §3. Indeed write the offset as $c$ in the increasing count orientation. On a hold it updates to $c/2$ or $(3c-(3^g-1))/2$. At or above valuation $\nu_2(3^g-1)$ one of these branches reaches valuation $\nu_2(3^g-1)-1$, with probability at least $1/3$ eventually. Below the threshold the valuation drops by one per hold until the next step must be a move.

Apply this estimate starting each stay, paying for at most $R$ unfinished stays by their weights $O(\log N)$. By (5) with $L=2^j$,
$$
 \begin{aligned}
 &\frac1N\mathbb E\#\{\text{stretch steps from }g\equiv0\bmod 2^h\}\\
 &\qquad\ll (1+h)2^{-h}+
           (u+\sqrt{m/N})\log N+m(\log N)/N .
 \end{aligned} \tag{6}
$$
Indeed at each positive $g\le N$ expand $(6+\nu_2(g))\mathbf1_{2^h\mid g}$ as $(6+h)\mathbf1_{2^h\mid g}+\sum_{j>h}\mathbf1_{2^j\mid g}$. Only logarithmically many terms occur, and the error in (6) tends to zero.

Use the raw-pair kernel of CL §4 on $\mathbb Z_2^2$, in positive gap orientation, recording each pre-step $(g,c)$ on these stretches. Its conditional transition differs from the fair one on bounded tests by $O(u)$ times the supremum norm. The empirical measure divided by $N$ therefore has asymptotically stationary limits. In detail, on any continuous test the sum of the output minus the fair conditional prediction is $O_{\Pr}(\sqrt N+uN)$ by the bounded martingale variance. The output minus the input telescopes with error $O(R)$ over all stretches. Using compactness and a countable dense family of tests shows that every limit in distribution of the empirical measures is almost surely stationary. By (6), passing to each fixed clopen set first and then sending $h$ to infinity, the limit gives zero mass at gap zero almost surely. Thus by the stationary classification in CL §4 it is a random multiple of product Haar. The sign product is $1-2\mathbf1_{\{c\text{ odd}\}}$, a continuous test of Haar mean zero, proving (4).

## 4. Probability cost

At an active step the conditional expectation of the centered odd indicator in role $i$ is
$$
       \frac{\theta}2\left(v_i+\sum_{j\ne i}v_j\sigma_i\sigma_j\right).
$$
The sum of the centered indicators over this role's $H_i$ active steps therefore equals
$$
                         \theta v_i H_i/2+o_{\Pr}(a),
$$
by (4) and bounded martingale fluctuations $O_{\Pr}(\sqrt N)$. At active steps each live range follows its selected extrema before deletions, and deletions only decrease the range, counting an empty range as zero. The total possible upward change from pauses is at most $P=o_{\Pr}(a)$.

A bin still live at $N$ would have $H_i=N-o_{\Pr}(N)$ for both roles, so its final range would be bounded above by
$$
                    (\Gamma_0+o(1))a/k-\theta N+o_{\Pr}(a).
$$
This is strictly negative with high probability. Hence $K_N\le k$ with probability tending to one. The centered counts of all survivors are still $O_k(a)$ with high probability. For the upper bound follow the maximum of each nonempty bin even while it is a singleton. At all distinct-count steps it follows a predictable representative with centered increment of conditional mean bounded above by $u$, possibly followed by a decrease from deletions. Pauses cost $o_{\Pr}(a)$ and the martingale fluctuations are $O_{\Pr}(\sqrt N)$ for each of the fixed number of bins. The minimum works in reverse. This gives a bound with constant independent of $\delta\in(0,1)$.

The conditional log likelihood increments relative to fair sampling have mean $\theta^2 S^2/2+O_k(\theta^4)$ and variance $O_k(\theta^2)$. By (4),
$$
                         \sum S^2\le 2kN+o_{\Pr}(N)
$$
since all distinct-role cross terms are negligible. The log likelihood is at most
$$
        \big((\Gamma_0+\delta)^2/k+o_{\Pr}(1)\big)a^2/N
$$
using $\theta\sqrt N=o(a^2/N)$. Restricting to the high probability events proved above and transferring back to fair sampling proves (1) as $\delta\downarrow0$.

## 5. Sparse rotation indices

For a fixed binary invariant label $f$ and $y\to\infty$, write
$$
            g_y(s)=f(\lfloor 2^{y+\{s\}}\rfloor).
$$
For a fixed number $l$ of deterministic integers $j_i$ with $\max_i|j_i|=o(y)$,
$$
      \liminf\int_0^1\prod_i(1-g_y(s+j_i\alpha))\,ds
                                       \ \ge\ (1-h)^l .             \tag{7}
$$
We record why the finite-dimensional RP proof extends when some separations are much larger than $\sqrt y$. By subsequences and reordering, take all differences divided by $\sqrt y$ to converge in the extended reals. Form groups of indices whose differences stay bounded on that scale. Subtract a common integer from all indices so the smallest is zero. Let $b_r$ be the smallest index in group $r$, and $a_i$ the limit of $(j_i-b_r)/\sqrt y$ for its members. The limiting joint law is the RP law **independently for each group**, with Brownian starts $a_i$. This proves (7) since at most $l$ colors are drawn.

Here are details of the extension. Use RP §§2–3 with rank $y$ and its fixed step fraction $\vartheta=1/100$. For each group subtract the additional $b_r/\sqrt y$ in the rescaled positions, both during the common evolution and at the individual horizons. The maximal initial delay $p_*=\max_i\lfloor s+\alpha j_i\rfloor$ is $o(y)$, so this still leaves the indicated initial positions up to $o_{\Pr}(1)$ by individual binomial variance. The missing end increments cost $o_{\Pr}(1)$ on this scale too. The parity sampling period through the whole experiment is still exponentially smaller than $2^{y/2}$.

Across groups in one copy the uncentered charge gaps stay much larger than $\sqrt y$ throughout with high probability by the martingale maximal estimate. In the lattice estimate of RP §2.1, replace the upper bound on absolute gaps by $C(p_*+\sqrt y\log y+1)=o(y)$ and omit a sufficiently large constant times $p_*+y^{2/3}$ initial dates, ensuring $2^{t_i}\ge3^{|\mathrm{gap}|}$ at every retained comparison. This gives the same vanishing cross brackets, and works also within a group up to the near-contact cutoff. In RP §2.2 additionally discard $O(p_*)$ initial and final dates. The shifted inputs still have real multipliers between $1/2$ and $2$, so all cross-copy estimates persist. Thus the driving Brownian motions in RP §3 are independent across groups and the approximation by sticking after near contact applies within each group. In particular RP (6) applies to boxes in the re-centered coordinates.

In RP §4 add $b_r$ to the representative rotation for each such box in that group. Then the range of additional comparisons after the depth crossing is unchanged, because the original index also includes $b_r$. The number of boxes and all error bounds are unchanged. The resulting one-step transition for the integral on the left of (7), using RP (5) for the complementary label, has new rank $y-\lfloor\vartheta y\rfloor$ and new indices
$$
                  b_r+\lfloor\sqrt y\,B_i(\vartheta)\rfloor,
$$
where $B_i$ are the indicated independent groups of coalescing Brownian motions. This holds up to $o(1)$ in the expected integral. A repeated starting position within a group is handled by RP (4), and common translations do not affect the integral.

Iterate for any fixed number of steps, retaining the same integer centers $b_r$, just as in RP §5. At every fixed stage the $b_r$ remain sublinear and the distinct group separations remain large on the square-root scale. On compact sets of re-centered positions the statement holds uniformly by subsequences and continuity of the finite Brownian transition, as in RP. In the final integration over boxes of survivor positions the $b_r$ merely translate individual rotation averages. The long-rotation estimate RP (3) is uniform under these translations in $L^2$. Thus sending the number of stages to infinity gives RP (9) with the total number of survivors over all groups. Applying the argument to every subcollection yields the claimed law.

## 6. Prefix transfer

Take $0<\eta\le1$, $N=\lfloor\eta x/2\rfloor$ and fix any prefix as in (1) including both additional restrictions. Write $p$ for the smallest odd count at $N$ and $W$ for one state attaining it. The remaining representatives including that one have states
$$
              3^{g_i}W+c_i,\quad 0\le g_i=O_k(a)=o(x),
                   \quad |c_i|/3^{g_i}\le N^{50}.
$$
Put $Y=3^p2^{-N}X$ and $y=\log_2Y\asymp x$. On the octave and prescribed odd residue, $W$ is uniform on a progression of stride $3^p b$. Its first term and span are each $(1+o(1))Y$, uniformly. Indeed $W$ comes from a start at distance at most $D$ from the anchor. After dividing by $3^p$ its intercept is at most $1$ by the affine formula, and the length of the progression is $(1+o(1))X/(b2^N)\ge 2^{\eta x/2-O(1)}$.

Apply UR (10) to the joint list on this progression. The slopes $3^{p+g_i}b$ are odd, supported on a fixed finite set of primes and at most a fixed power of the progression length. Take the observation times arbitrarily large compared with $x$, say $\lceil100 x/d\rceil$, and read the labels at the resulting states by invariance. Thus at cost $o(1)$ in joint law replace $W$ by real uniform on $[Y,2Y)$ and floor each expression. Here changing endpoints costs $o(1)$, and UR is applied with nonnegative forms throughout, since $Y$ grows exponentially faster than the normalized offsets. In this step the Subspace Theorem enters through UR.

Write $W=2^{y+s}$. Its angle has density $2^s\log 2$ on $[0,1)$, at least $\log 2$. We show under uniform angular measure that, with probability tending to one for the fixed list,
$$
       f(\lfloor3^{g_i}W+c_i\rfloor)
            =g_y(s+\alpha j_i),\qquad
            j_i=\lfloor g_i/d\rfloor .                             \tag{8}
$$
For a fixed member suppress the subscript, and consider both possible $p'=\lfloor s+\alpha j\rfloor$ without conditioning on which applies. Work on the whole octave under real uniform sampling, which dominates uniform angular sampling up to an absolute constant. Compare the first argument in (8) after $p'$ steps with $\lfloor 3^j2^{-p'}W\rfloor$. Expose the fractional part and low $p'$ bits of $\lfloor W\rfloor$, discarding incomplete periods at negligible cost. The first path has a fair parity prefix since its stride is odd. With $q$ its odd count, the two resulting integer forms in the common remaining suffix have odd strides $3^{g+q},3^j$, respectively. Their absolute count difference is $o_{\Pr}(\sqrt x)$ since $g+p'/2-j=O(1)$ and $p'=o(x)$.

The pair's normalized offset is at most $2^{o(x)}$ uniformly, by the bounded fractional parts and direct evaluation on the low-bit representative, of size at most $2^{p'}$. Spend a deterministic $o(x)$ further bits contracting the square-root moment of this offset to a constant by FP. The expected absolute change in the signed count gap during this period is $o(\sqrt x)$ by martingale variance. Now FP over $\lfloor y/4\rfloor$ additional bits yields agreement with probability $1-o(1)$, by the pair bound on typical initial gaps. All bits used are available by complete periods since $p'=o(x)$. This proves (8) by invariance.

Applying (7) shows that conditional on **each** retained prefix the chance all representatives have label zero is at least
$$
                       (\log 2)(1-h)^k-o(1).
$$
Uniformity follows along every sequence of those prefixes by taking subsequences of fixed list length. The same holds for all the original starts by invariance. The conditional weight of each prefix on the prescribed odd class is $(1+o(1))2^{-N}$ by elementary counting. Thus (1) gives an upper limit of $2\Gamma_0^2/(\eta k)$ for the negative log miss probability divided by $a^2/x$. Letting $k\to\infty$ proves (2) on the octave. Restricting to the top octave proves it on $[1,X]$ as well.

## 7. The matching upper bound on partial mergers

In fact
$$
                \lim\frac N{a^2}\log\Pr(K_N\le k)
                           =-\frac{\Gamma_0^2}k.                    \tag{9}
$$
Consequently the same exponent holds with the two additional restrictions in (1) or for **exactly** $k$ classes, by subtracting the exponentially smaller probability at $k-1$ when $k>1$.

### 7.1. Products after conditioning on a rare event

Condition the original binary experiment on any event $E$ determined through time $N$ and of probability at least $\exp(-C a^2/N)$ with fixed $C$. Use $\mathbb E_*$ for this law and write $\beta_t$ for the conditional mean of the next anchor sign $e$, given the first $t$ bits under this law. The entropy chain rule gives
$$
 \tfrac12\mathbb E_*\sum_{t<N}\beta_t^2
         \le-\log\Pr(E),\qquad
                  \mathbb E_*\sum_{t<N}|\beta_t|=O(a).             \tag{10}
$$
Indeed the binary entropy loss at mean $\beta$ is at least $\beta^2/2$ in nats by its second derivative. Apply Cauchy–Schwarz for the last bound.

Select two representatives on the $M$-bit prefix, following them through $N$ even if they merge. Let $\chi_t$ be their predictable sign product at steps $t=M,\ldots,N-1$. Then
$$
 \liminf\frac1N\mathbb E_*\sum_{t=M}^{N-1}\chi_t\ge0.
                                                                    \tag{11}
$$
If their final classes are distinct throughout $E$, the limit exists and equals zero.

To see this use the **signed** count gap $g$ in fixed order through all times and raw offset $c$ defined by the relation between the two endpoints $W,3^gW+c$. For negative gaps $c$ may have a power of three in its denominator, still an element of $\mathbb Z_2$. This is precisely the raw kernel in CL §4 without reorientation. As in §3 any weak limit of the expected occupation measures divided by $N$ is stationary, now by (10), with no interruptions. The sign product has mean zero on product Haar and one at the origin, proving (11).

Suppose now final classes are distinct. We show again that no limiting mass lies at gap zero. By the same periodic potential as (5), now using (10) with one stretch,
$$
       \mathbb E_*\#\{\text{moves from a gap divisible by }L\}
                  \le N/L+O(a)                                    \tag{12}
$$
for every positive integer $L$. For $g\ne0$ the hold valuation argument still works, with $\nu_2(3^g-1)\le 2+\nu_2(|g|)$. On holds at or above this threshold one branch lowers the valuation strictly below it. The expected number of such attempts restricted to $g\ne0,\ 2^h\mid g$ is at most twice the expected number of successes there plus $O(a)$ by (10), since the conditional success probability is at least $(1-|\beta_t|)/2$. Every success leads to a move at that gap after at most $1+\nu_2(|g|)$ more holds, except for a possible unfinished stay at the horizon. The same deterministic bound applies to all below-threshold holds per stay. Expanding the weights as in (6) and using (12) gives
$$
  \frac1N\mathbb E_*\#\{t\ge M:g\ne0,\ 2^h\mid g\}
               \ll (1+h)2^{-h}+O(a\log N/N)
$$
with the horizon $t<N$ understood.

For exact ties use the real normalized offset $U$ in increasing count order. With $Z=\log(1+\sqrt U)$, its increment is bounded absolutely. Indeed CL §2 gives $U'\le 3U/2+1/2$ and the two affine updates likewise give $U'\ge U/2-1/2$ including reorientation at zero. Under a fair bit $\mathbb E[Z'-Z\mid\text{past}]\le-c_0$ for $Z$ above a fixed constant, by the square-root contraction and Jensen, with $c_0>0$. Apply this to
$$
        V_B(Z)=\int_0^Z\min(t/B,1)\,dt
$$
for any sufficiently large fixed $B$. Its conditional expected increment under the actual law is at most
$$
                 -c_0\mathbf1_{Z>B}+O(1/B+|\beta_t|).
$$
Indeed its derivative is $1/B$-Lipschitz, and $O(1/B)$ where $Z$ is below the fixed drift threshold. Since $Z_M=O(a)$ by CL §2, summing gives $\mathbb E_*\#\{Z>B\}\ll N/B+a$.

At a tie $g=0$ the integer offset $c$ is nonzero because the final classes are distinct. On each hold its valuation decreases by exactly one. Once $Z\le B$, we have $\nu_2(c)\le 2B/\log 2$, so there are only $O(B)$ more steps at that tie. Taking $L>N$ in (12) bounds the expected number of moves from zero by $O(a)$.
Thus the expected number of zero-gap steps divided by $N$ is $O(1/B+Ba/N)$. First take $N$ large, then $B$ large. Along with the estimate for nonzero multiples, sending $h$ to infinity excludes mass at gap zero and proves the equality case of (11).

### 7.2. The cost of a partition

Fix a small $\epsilon>0$ and a finite $\epsilon$-net of $[0,\Gamma_0]$. By ER (1), except on a set of probability $\exp(-\Omega_\epsilon(a))$, choose prefix representatives at $M$ whose counts after subtracting $(M-a)/2$ and dividing by $a$ lie within $\epsilon$ of the respective net points. Choose by a deterministic rule. The exception is negligible compared with (1). Among the finitely many partitions of these representatives by final class on $K_N\le k$, take one of largest probability on the good prefixes. Let $E$ be this event. Its negative log probability differs from $-\log\Pr(K_N\le k)$ by $O_\epsilon(1)$, so (10) applies.

For each partition class select its minimum and maximum initial counts at $M$, resolving ties deterministically. Although the partition was chosen by probability, its index sets are now fixed, so the selections are prefix functions. The sum of their widths is at least
$$
                          (\Gamma_0-4k\epsilon)a .
$$
Indeed the intervals enlarged on each side by $2\epsilon a$ cover the whole target interval in count units. Use $v_i=+1,-1$ on the selected minimum and maximum respectively, allowing them to be the same representative. Use $S_t=\sum_i v_i\sigma_{i,t}$ as in (3), following those fixed representatives to the end. By (11),
$$
           \mathbb E_*\sum_{t=M}^{N-1} S_t^2\le 2kN+o(N)
$$
since different classes contribute negligible expected cross terms and each within-class product has a negative multiplier. On $E$ every selected width has closed, so the total expected change in the negative widths gives
$$
 (\Gamma_0-4k\epsilon)a
       \le \frac12\mathbb E_*\sum_{t=M}^{N-1} S_t\beta_t
       \le\sqrt{(kN+o(N))(-\log\Pr(E))}
$$
by (10) and Cauchy–Schwarz. Sending $\epsilon\downarrow0$ proves the upper bound in (9).

## 8. All sublinear log widths for the merger lower bound and coverage

We now remove the logarithmic slack from (1) and (2). Thus (1), with both additional restrictions, holds whenever $a/\sqrt N\to\infty$ and $a/N\to0$. In particular (2) holds whenever
$$
           \frac{\log D}{\sqrt{\log X}}\longrightarrow\infty,
              \qquad \frac{\log D}{\log X}\longrightarrow0 .
$$
Indeed §§5–6 already work on this whole range. This section proves the extension of the binary lower bound. The matching upper bound is separate.

It suffices to treat
$$
               (\log N)^{-2}\le w=a/N=o(1).
$$
For smaller $w$ use §§2–4. Keep the same prefix preparation through $t_1$ and the same bins. Let
$$
             L=\lceil w^{-4}\rceil,\qquad h=\lfloor w^{-1/2}\rfloor .
$$
The cost in (6) becomes small with $h$ in place of $\log N$ for paths avoiding all high-valuation gaps. We therefore steer in short blocks with slightly different velocities for each role. Where a gap might meet a positive multiple of $2^h$, use a longer block of fair dynamics and ask for a specified Brownian displacement. The distinct velocities ensure that along a sequence of successful blocks without interruptions each signed gap is strictly monotone at the block boundaries. Thus only a small number of blocks can be close to each problematic level.

### 8.1. A local estimate

Start a block at distinct counts with some live bins. Fix the current extremes of the live bins, at most $2k$ roles. Follow them up to the first count tie among **any** remaining representatives, or for $n$ steps if sooner. At a tie the block stops, including the step which produced the tie. If there is a tie at the very last step this counts as a stopped block too. Until stopping the roles stay the extrema of their bins, and no deletion occurs.

Suppose the underlying bit probabilities through this stopping differ from $1/2$ by at most $u=o(1)$. Suppose all positive levels within $n$ of the initial absolute gap of any role pair have valuation at most $H$ with
$$
                     (1+H)(u+n^{-1/2})=o(1).
$$
For each such pair the sum of its sign products up to stopping is $o_{\Pr}(n)$, uniformly in all starting states. In fact the argument of §3 uses only a single uninterrupted stretch per pair. In (5) replace $N$ by $n$ and $m$ by one. The weight expansion for (6) stops at $H$, so its error is $O((1+H)(u+n^{-1/2}))$. This excludes mass at gap zero in the stationary limit as before. No bound on the initial offsets or the absolute size of the gaps is needed for this estimate.

Choose a small constant $\delta>0$, and put
$$
               \theta=(\Gamma_0+\delta)w/k .
$$
For the $2k$ possible roles choose distinct real numbers $\lambda_i$ of signs $v_i$ with $1<|\lambda_i|<1+\delta$. Fix disjoint small open intervals $I_i$ around $\lambda_i/2$ with closures still strictly above $1/2$ for positive roles or below $-1/2$ for negative ones and separated by positive distances. Use the following two kinds of block.

### 8.2. Ordinary blocks

If every positive level within $L$ of every current absolute role gap has valuation $<h$, use $n=L$ and the tilted rule (3) with $\lambda_i$ in place of $v_i$. The local estimate applies since $h(w+L^{-1/2})\to0$. Write $\Delta_i$ for the count change in role $i$ minus half the block duration. With probability $1-o(1)$ under this rule, either there is a tie during the block or
$$
                 \Delta_i\in\theta L I_i\quad\text{for every role},
 \qquad \log\mathcal L\le k(1+2\delta)^2\theta^2L,                \tag{13}
$$
where $\mathcal L$ is the likelihood ratio of the unconditioned tilted rule on the block relative to fair sampling. Indeed, on reaching the full length without a tie, the drift proof of §4 gives $\Delta_i=\theta L(\lambda_i/2+o_{\Pr}(1))$ and the likelihood proof there gives the bound in (13), outside probability $o(1)$. Here $\theta\sqrt L\to\infty$, and all the martingale estimates can be made up to the stopping time without conditioning on reaching full length. Condition this tilted block on the event consisting of either a tie or (13). This costs a bounded log likelihood, uniformly, in addition to the indicated tilted rule. For a block ending in a tie use the crude bound $O(L)$ on the entire log likelihood.

### 8.3. Exceptional blocks

Otherwise some positive level of valuation at least $h$ lies within $L$ of at least one role gap. Begin with $\ell=L$ and perform the following finite enlargement. If a positive level of valuation $j>\sqrt\ell$ lies within $\ell^2$ of some initial absolute role gap, replace $\ell$ by $L+j^2$ and repeat. This strictly increases $\ell$ and keeps it bounded by
$$
                   L+\lceil\log_2(2N)\rceil^2,
$$
since all initial absolute gaps are at most $N$ and the squared bound is smaller than $N$ for large $N$. In particular the block length $n=\ell^2$ is polylogarithmic in $N$. There is a **witness** consisting of a pair of roles and a positive level $z$ of valuation $j\ge h$ within $\ell^2$ of their initial absolute gap, such that $\ell\le L+j^2$. Indeed take the last enlargement's level, or the original witness when no enlargement was needed.

Use fair bits and the same tie stopping. With probability bounded below by a constant depending only on the fixed intervals and the number of roles there is a tie or
$$
                            \Delta_i\in\ell I_i
                            \quad\text{for every role}.             \tag{14}
$$
To see this pad each role's centered count increments after stopping with independent fresh fair half-signs, independent across roles. Their vector divided by $\ell$ at the end converges to independent centered normals of variance $1/4$. Indeed the local estimate with $H=\lfloor\sqrt\ell\rfloor$, $u=0$ gives negligible off-diagonal predictable covariance divided by $\ell^2$, and after stopping those covariances vanish. The bounded martingale central limit argument of RP §3 gives the assertion. On the event that all padded terminal values lie in the stated intervals we have the required alternative. This also proves uniformity by subsequences, since there are finitely many sets of roles. Condition on the alternative, costing only a bounded log likelihood per exceptional block.

### 8.4. Interruptions and offsets

Run these blocks successively. If the proposed length would exceed the remaining time, fill the rest fairly and finish. On ties delete duplicates as usual. After every block ending in a tie start a fair pause as in CL §3, even if a deletion already occurred. If a tie remains among distinct classes at any decision time also use a fair pause. Truncate the last pause if necessary. Upon loss of all live bins stop the procedure and finish with fair bits.

Here are details ensuring that the conditioning within blocks has not spoiled the offset and pause estimates. Put $B_N=O((\log N)^{16})$ for an upper bound on all proposed block lengths and pause lengths. For any two of the original $m$ representatives track $Z=\sqrt U$ as in CL, even after a deletion. Under either underlying unconditioned block law, continued arbitrarily with fair bits after an interruption, we have
$$
                       \mathbb E Z_r\le\rho^r Z_0+C
$$
at any deterministic date $r$ within the block, for some $\rho<1$ independent of $N$, by FP as in §2.

For this estimate group a block ending in a tie with its first fair pause. A solitary pause is also a group. Ignoring terminal groups which require no further decision, the conditional expectation of $Z$ at the next group boundary, times the indicator that this boundary exists, is at most
$$
                  \tfrac12 Z_0+O(B_N).
$$
Indeed conditioning costs a bounded factor on nonnegative expectations. For a full block without a tie use $\rho^L$ times that factor. For a block interrupted by a tie sum the underlying bounds over its possible interruption dates $r$ and then apply contraction for a full fair pause. The coefficient of $Z_0$ here is bounded by a constant times $\rho^{\lceil C_1\log N\rceil}\sum_r\rho^r=o(1)$. The same contraction applies to a solitary full pause. Thus at each numbered group start the expected $Z$, counted only when present, is $O(N^{15})$ by the initial bound. Within any group the expected maximum is $O(N^{15}B_N^2)$ or less by the same date summations, including any final truncated pause or fair continuation of at most $B_N$ steps. Longer fair continuations after loss of the last live bin can use the deterministic-date bound through $N$ directly.

A union bound over at most $N$ groups and $m^2$ pairs shows that exceeding $U=N^{50}$ anywhere costs $o(N^{-2})$. Every pause apart from at most $m$ already associated with a deletion starts with a tied pair. For these, FP gives the usual $3/4$ success probability away from excessive offsets. Thus the expected number of pauses and interrupted blocks together is $O(m+1)$ as before. With high probability there are at most $N^{2/3}$ of them, and their total length is $o(Nw^2)$ since $w\ge(\log N)^{-2}$. This includes the last uncompleted block if any.

### 8.5. Counting exceptional blocks

Between interruptions every full block satisfies (13) or (14). In each such uninterrupted stretch the roles are fixed actual representatives. For any pair of them the signed count gap changes strictly monotonically over the block boundaries, since the two intervals $I_i$ are separated and in fixed order. Its sign cannot reverse without a tie.

For a fixed role pair the total variation in these monotone stretches, **counted separately** and then summed over stretches, is at most $N$. Hence at valuation $j\ge h$ put $B_j=(L+j^2)^2$. Across $R$ such stretches the number of distinct stretch-level pairs with level divisible by $2^j$ within distance $B_j$ of the absolute gap range of the stretch is at most
$$
                     N2^{-j}+R(1+2B_j2^{-j}).
$$
For each such pair the number of block starts within $B_j$ of the level is at most $2B_j+1$ by strict monotonicity on integers. Each exceptional block charged to that witness has duration at most $B_j$. Thus the total exceptional duration over full blocks, on the high probability event of §8.4, is
$$
       O_k\left(\sum_{h\le j\le\log_2(2N)}
             B_j^2\left(N2^{-j}+(1+N^{2/3})(1+2B_j2^{-j})\right)\right)
                        =o(Nw^2).                                  \tag{15}
$$
Indeed the exponentially decaying series beats every fixed power of $w$ since $h=\lfloor w^{-1/2}\rfloor$. The remaining terms cost only a polylogarithmic factor times $1+N^{2/3}$.

### 8.6. Completion

If any bin remains live at the end, that bin was live throughout. Its range decreased by at least $\theta L$ in every full ordinary block. The total duration of those blocks in this case is $N-o(N)$, and the remaining steps after preparation can have increased the range by at most $o(a)$ by §§8.4–8.5. This contradicts the initial range bound just as in §4.

The extra bound on centered counts follows as in §4 during live periods from (13) and the total negligible exceptional and interruption lengths. We give details for singletons, since no displacement was required for them. Under either unconditioned block rule the absolute expected centered displacement of any fixed path up to the end or interruption is $O_k(wn+\sqrt n)$ by bounded drift and martingale variance at bounded stopping. The expected absolute displacement satisfies the same bound after conditioning up to a fixed factor. On ordinary blocks this factor can be taken at most two, and $\sqrt L=o(wL)$. Thus for each bin, tracking its unique representative only while it is a singleton, the expected sum of absolute displacements from ordinary blocks is $O_k(a)$, since the sum of proposed ordinary block lengths has expectation at most $N+LO(m+1)=O(N)$.
This bound for ordinary blocks has constant independent of the fixed $\delta\in(0,1)$ and the intervals, for sufficiently large $N$ depending on them. For any final fair continuation after the loss of all live bins there are only $k$ representatives, with centered increments $O_{\Pr}(\sqrt N)$ by conditional fair sampling. Hence choosing $C_k$ large the additional restrictions in (1) hold along with $K_N\le k$ with changed-law probability at least $1/2$ for large $N$ by Markov.

Finally the log likelihood relative to fair bits adds over successive blocks, including each terminal stopped word since the conditioning event is specified on such words. The total is at most
$$
                k(1+2\delta)^2\theta^2 N+O_k(N/L)+o(Nw^2)
$$
on the good event. This uses (13) on complete ordinary blocks and the bounded cost per conditioning, and allows bounded cost **per bit** on the negligible exceptional or interrupted portion. As $L^{-1}=o(w^2)$ and $Nw^2=a^2/N$, transfer to fair mass followed by $\delta\downarrow0$ proves the asserted extension.

## 9. All sublinear log widths for the matching upper bound

Formula (9), including the exact-class and offset versions, holds throughout $a/\sqrt N\to\infty,\ a/N\to0$. By §8 and the partition proof of §7.2 we only need (11) with equality for distinct final classes throughout this wider range. Keep the conditioning and notation of §7.1. The exact-tie estimate there already costs $o(N)$ in expectation since $a=o(N)$, and (12) holds unchanged. In fact for each fixed $R$ the expected number of steps with $|g|\le R$ is $o(N)$, as one sees by taking a period $L>2N$ and translating its potential to each specified gap, obtaining expected move count $O(a)$ there. The bounded hold weights at the finitely many nonzero gaps, with attempted exits controlled by (10), suffice as in §7.1.

At large gaps we instead use a real-size lattice estimate on blocks of length proportional to the initial gap. This is a localized form of the argument of RP §2.1.

### 9.1. Conditional fair comparison

Start two paths in any fixed state on a binary prefix, with increasing count orientation, initial gap $r$ a positive integer, and **fair** future bits. Each initial integer form on the common binary suffix has an odd stride, with the second stride $3^r$ times the first. For each $\epsilon>0$ there are an integer $C_\epsilon$ and a constant $c_\epsilon>0$ such that over the next $C_\epsilon r$ steps
$$
          \Pr_{\rm fair}\left\{\left|\sum\chi_t\right|
                                   >\epsilon C_\epsilon r\right\}
                           \le e^{-c_\epsilon r}                  \tag{16}
$$
for sufficiently large $r$ uniformly in the initial state. It suffices to consider $0<\epsilon<1$.

Choose $C_\epsilon$ so large that the first $4r$ and a final remainder of length less than $r/2$ cost less than half the indicated tolerance. Divide the rest into full pieces of length $b=\lfloor r/2\rfloor$.

At the start date $t\ge4r$ of each full piece measured from the initial prefix, let $q_i,F_i$ denote the odd counts and affine intercepts over the first $t$ steps of this experiment. Thus the two state maps have linear factors $3^{q_i}2^{-t}$. Outside probability exponentially small in $r$,
$$
               r/2\le g=r+q_2-q_1\le 2r,\qquad
                  0\le F_i\le B=2^{\delta r},
$$
for any fixed small $\delta>0$. This uses the binomial tails and the bounded expected square-root intercept by the single-path affine recursion under fair bits. On these pre-piece restrictions, writing $c_0$ for the initial offset, the current offset is the integer
$$
           c=3^{q_2}2^{-t}c_0+F_2-3^g F_1.
$$
At fixed counts this lies in an interval of length $O(B3^g)$ regardless of $c_0$. For each prescribed value of $c$, the possible $F_1$ lie in an interval of length $B3^{-g}$. Their spacing at fixed count is at least $2^{-t}$ by distinctness of the intercept numerators, as in RP §2.1. Since the first path's words are uniform and $2^t\ge3^g\ge 2^b$, any specified residue of $c$ modulo $2^b$ together with the restrictions and counts costs at most
$$
             O\big((B3^g2^{-b})(B3^{-g})\big)=O(B^2 2^{-b}).
$$

A pair of next $b$-bit parity words fixes this residue at fixed counts, and the first next word is fair given all earlier bits. Thus on the restrictions each such pair costs $O_\epsilon(r^2B^2 2^{-2b})$ after summing the counts. For independent uniform words the absolute sum of sign products exceeds $\epsilon b/2$ with probability exponentially small in $b$ by Hoeffding. Take $\delta$ small enough that the factor $r^2B^2$ preserves exponential decay. There are only a bounded number of pieces, proving (16).

### 9.2. Transfer to the rare event

Under the conditioned law start at $M$. When $|g|\le R$ take a single step. Otherwise take a block of length $l=C_\epsilon|g|$, reordering at its start if necessary. If fewer steps remain take them as the final remainder. This remainder has expected length $o(N)$ since the initial gap is $O(a)$, the expected total absolute predictable drift is $O(a)$ by (10), and the centered gap increments give expected maximum displacement $O(\sqrt N)$ by the martingale maximal inequality.

For each complete large-gap block write $D_*$ for the relative entropy of its conditioned law given the history up to the block start, relative to fair bits of that length. By (16), taking $R$ sufficiently large depending on $\epsilon$, the conditional probability $p_*$ of a violation satisfies
$$
             p_*\, c_\epsilon l/C_\epsilon\le D_*+\log 2,
$$
by projecting entropy onto the violation indicator. The expected sum of $D_*$ is at most $-\log\Pr(E)$ by the entropy chain rule, since the block lengths are chosen at their starts. Thus the expected total length of violated blocks is $O_\epsilon(a^2/N+N/R)$.

All other complete blocks with starting gap above $R$ contribute in absolute value at most $\epsilon N$ in total, and the single steps have negligible total expected number by the bounded-gap estimate above. Sending $N$, then $R$, then $1/\epsilon$ to infinity proves (11) with equality for distinct classes. This completes the proof of (9) on the stated full range.
