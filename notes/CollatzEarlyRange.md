# The early Collatz count range and the optimal inverse slope

Write $T(n)=n/2$ for even $n$, $T(n)=(3n+1)/2$ otherwise. Set
$$
 \alpha=\log_2 3,\qquad d=1-\alpha/2.
$$
For a uniform binary anchor $n$, let $q_i(t)$ count odd inputs in the first $t$ shortcut steps of $n+i$, for $0\le i<D$. Put
$$
 a=\log_2D,\qquad M=\lceil44\log D\rceil,\qquad
 G_M=\max_i q_i(M)-\min_i q_i(M).
$$
Unmarked logarithms are natural. Probabilities of events determined by the first $m$ anchor bits can equally be computed on any complete period of integer anchors.

For $x\in U=\mathbb Z_3^\times$, an inverse odd step of cost $e\ge1$ is $I_e(x)=(2^e x-1)/3$. A legal path stays in $U$. Let $C_r(x)$ be the minimum total cost of $r$ legal steps. Let $H_i$ denote normalized Haar probability on $i+3\mathbb Z_3$ for $i=1,2$, and set
$$
 \kappa=\inf_{r\ge1}r^{-1}\max_i\int C_r\,dH_i,\qquad
 \Gamma_0=\frac{d}{\kappa-\alpha}.
$$
By [Lyapunov Weaver, paper 127, §12, Theorem 11](https://rstation.ai/problems/collatz/papers/127/v1), $\kappa=1/\Theta_\infty$ for Leen's Haar-optimal inverse frequency. The [stationary carry argument](CollatzFullEntropy.md) now identifies this constant directly, without requiring a finite-window limit. The proof below uses the finite-depth definition.

**Range theorem.** As $D\to\infty$,
$$
                         G_M/a\to\Gamma_0
             \quad\text{in probability and in }L^1.                 \tag{1}
$$
More precisely, the finite set
$$
 K_a=\left\{\frac{q_i(M)-(M-a)/2}{a}:0\le i<D\right\}
$$
converges in probability in Hausdorff distance to the entire interval $[0,\Gamma_0]$. For any fixed $\xi>0$ the probability that a point of this interval is farther than $\xi$ from $K_a$ is at most $\exp(-c_\xi a)$ for large $a$. The opposite inclusion is established up to $o_{\Pr}(1)$.

The proof uses the [finite entropy argument for the fair 3-adic Syracuse law](CollatzSyracuseDigits.md), specializing [David Leen, *Tilted 3-adic Syracuse laws*, §1.1, (1)–(2), and §1.2, Theorem B(a), pp. 1–2](https://doi.org/10.5281/zenodo.23268832), and the [elementary fair pair estimates](CollatzFairPairProof.md), Sections 1–3. It does not require a convergence rate for $C_r/r$. The numerical value of $\kappa$ is left unspecified.

## 1. The inverse costs and the law after a forward run

We recall the regeneration argument of paper 127, Theorem 11. The convergence (2) also appears in [lean_assurance_lab, paper 229, §2](https://rstation.ai/problems/collatz/papers/229/v1), which proves the stronger worst-root upper bound. The latter is not needed here.

The quantity $C_r$ is constant on unit cylinders modulo $3^{r+1}$ and lies between $r$ and $4r$ since every unit has a legal exponent at most four. Select a minimizing word by its first $r+1$ digits. Conditional on those digits, its endpoint has Haar law within its unit class because replacing $x$ by $x+3^{r+1}z$ changes the endpoint by $3\cdot2^{C_r}z$. Thus for $b_r=\max_i\int C_r\,dH_i$, we have $b_{r+s}\le b_r+b_s$ and $b_r/r\to\kappa$. Also the two expectations differ by at most one, since $C_r(x)\le C_r(2x)+1$ by increasing the first exponent, and doubling interchanges $H_1,H_2$. For a fixed block length $r$, concatenating minimizing blocks has conditional expected cost at most $b_r$ per block, by the same Haar regeneration. The conditioning records completed block cylinders and the present unit digit only. Bounded martingale differences give a total cost at most $Nb_r+o_{\Pr}(N)$ for $N$ blocks. Choosing $r$ large and completing the leftover partial block at bounded cost gives
$$
                       C_j/j\to\kappa\quad\text{in }H_i
                     \text{ probability}.                          \tag{2}
$$
Indeed this proves the upper tail vanishes at any fixed positive distance above $\kappa$, and convergence of the means plus boundedness gives the lower tail.

For $c>1$, each word of length $j$ and total cost $\le cj$ fixes the root modulo $3^j$. Hence
$$
 H_i(C_j\le cj)\le3^{1-j}\binom{\lfloor cj\rfloor}{j}.
$$
This is exponentially small for $c=1.64$ by the binary entropy estimate, so $\kappa\ge1.64>\alpha$. In the opposite direction, let $e_i$ be independent geometric letters with probabilities $2^{-e}$ on positive integers, $s_i=e_1+\cdots+e_i$, and
$$
                       \beta=\sum_{i\ge1}3^{i-1}2^{-s_i}
                    \quad\text{in }\mathbb Z_3.
$$
This is Leen's law $\mu=\mu_{1/2}$ with $p_\theta(e)=\theta(1-\theta)^{e-1}$. The [finite entropy argument, (A)](CollatzSyracuseDigits.md) gives uniform absolute continuity on finite cylinders, which suffices in all applications below. Theorem B(a) cited above gives $\mu\ll H$ for additive Haar probability $H$ on the entire $\mathbb Z_3$, normalized by $H(x+3^r\mathbb Z_3)=3^{-r}$. In particular $H_i$ is the normalized restriction of $H$ to the indicated class. The series is supported on units. Each inverse letter applied to $\beta$ removes the corresponding first term and gives the tail series, a unit. Consequently $C_j(\beta)\le s_j$ and (2) implies $\kappa\le2$.

We need a transfer for arbitrary events $E_j$ modulo $3^j$ of $H$-probability $o(1)$. For every integer $k\ge0$ and uniform $Y$ modulo $2^k3^j$,
$$
                  \Pr(T^kY\in E_j)=o(1)
                 \quad\text{uniformly in }k.                      \tag{3}
$$
Conditional on the fair parity word of length $k$, let $p$ be its number of ones. Read that word backward, then continue with independent fair bits. The positions of the ones are $s_1,s_2,\ldots$ of the series above. The affine formula for $T^kY$ shows that its low $p$ ternary digits coincide with those of $\beta$, with any remaining digits to precision $j$ uniform because the free suffix of $Y$ has uniform residue modulo $3^j$ and coefficient $3^p$. Let $P_r$ denote Haar conditional expectation on the first $r$ ternary digits. It follows that
$$
 \Pr(T^kY\in E_j)
     =\mathbb E(P_{\min(p,j)}1_{E_j})(\beta)
     \le\int\max_{0\le r\le j}P_r1_{E_j}\,d\mu.
$$
The Haar probability that the maximum exceeds any fixed $\eta>0$ is at most $H(E_j)/\eta$ by taking the disjoint cylinders of first exceedance. Absolute continuity and boundedness prove (3), without independence of $p$ and $\beta$. A bounded multiple of the starting residue law gives the same conclusion.

## 2. The upper endpoint of the range

Prove first the dyadic case $D=2^a$, with $M=\lceil44a\log2\rceil+O(1)$. For calculations take $n$ uniform in $[2^{a^2},2^{a^2+1})$, an exact source of all binary prefixes of length $O(a)$. Write $\lambda_i(t)=3^{q_i(t)}2^{-t}$. Stop a path when $\lambda_i(t)\le2^{-a}$ for the first time. At its stop the count $j'$ and time satisfy
$$
             t=a+\lceil\alpha j'\rceil,\qquad
             q_i(t)-t/2=dj'-a/2+O(1).
$$
To see that all paths stop by $M$ with probability $1-o(1)$, note that for a single missed path $q_i(M)>0.6M$ for all large $a$, and the sharper threshold $(M-a)/\alpha$ gives
$$
 2^a\exp\left[-2M\left((1-a/M)/\alpha-1/2\right)^2\right]=o(1).
$$
Indeed the coefficient of $a$ in the negative exponent tends to $0.7413\ldots>\log2$.

Fix $\varepsilon>0$. We claim that, with probability tending to one, no stop by $M$ has $j'\ge (1/(\kappa-\alpha)+\varepsilon)a$. Cover the possible such counts by a bounded number of intervals $[j,j+\delta a]$, with $j\ge(1/(\kappa-\alpha)+\varepsilon/2)a$ an integer. Take $\delta>0$ small enough depending on $\varepsilon$. In each interval put
$$
 S=a+\lceil\alpha j\rceil,\quad S'=S+\lceil\alpha\delta a\rceil+2,
 \quad R=j-S/2,\quad N=\lfloor\delta a\rfloor.
$$
Here $R>1$ for large $a$ since $\kappa\le2$, and
$$
                     S'+N\le(\kappa-c_\varepsilon)(j-1)          \tag{4}
$$
for some fixed $c_\varepsilon>0$, by shrinking $\delta$.

For the common binary filtration, define the stopping time $\tau$ as the first time $t\le S'$ when any path still at or before its own first slope stop has $q_i(t)-t/2\ge R-1$. If this never occurs set $\tau=\infty$. Select the first eligible path at that time. Any stop in the interval forces $\tau<\infty$. The selected centered charge at $\tau$ equals $R+O(1)$ by bounded steps, since this path was eligible for observation at every earlier time.

Compare with the reference
$$
                         Y=\lfloor3^j2^{-S}n\rfloor
$$
starting at common time $S$ with charge $j$. At $S$ it has odd coefficient $3^j$ on the common fresh binary suffix. Suppose along a subsequence $\Pr(\tau<\infty)\ge\rho>0$. By the maximal inequality, outside an exceptional event of probability $<\rho/2$, all centered count increments from $\tau$ to $S'$ on the selected path and from $S$ to $S'$ on the reference have absolute value $\le B\sqrt a$, for some fixed $B$. For the selected path condition on its stopping prefix. For the reference use the unconditional estimate, even if $\tau>S$. On the remaining event of probability at least $\rho/2$ the two charges at $S'$ differ by $O_B(\sqrt a)$.

At $S'$ both states have the form $3^Q2^{-S'}n+E$, with $Q$ the respective charge and $|E|\le\exp(O_B(\sqrt a))$. Indeed the selected slope satisfies $2^a\lambda_i(S')\le\exp(O_B(\sqrt a))$ by its centered count. This controls the initial shift $i$. Each affine intercept term from a step $u<\tau$ is at most $\lambda_i(S')/(2\lambda_i(u))\le2^a\lambda_i(S')/2$, by the first-stop restriction. From $u\ge\tau$ the slope ratio is $2^{-d(S'-u)+O_B(\sqrt a)}$. The same suffix estimate controls the reference rounding and intercept from $S$. All conditions used here are measurable by $S'$.

By cancellation of the common linear term, the pair at $S'$ has normalized offset $\le\exp(O_B(\sqrt a))$. With conditional probability bounded below by a positive constant, its two states and charges agree after $N$ additional bits. For clarity, spend $C_B\sqrt a$ steps reducing the expected square-root offset to $O(1)$ by [the fair pair contraction](CollatzFairPairProof.md), increasing $C_B$ as needed. The signed charge gap changes by $o_{\Pr}(\sqrt a)$ by bounded martingale increments. With probability $1-o(1)$ the new normalized offset is polynomial and the charge gap is $O_B(\sqrt a)$. Write $K\sqrt a$ for a bound on the resulting gap, for fixed $K>0$. By the same contraction and a union bound, the normalized offset remains $\le a^6$ at all subsequent steps through the horizon except on probability $o(1)$, counting from the initial prefix at $S'$.

Here is an elementary positive-probability estimate uniform on these prefixes. Take a large fixed integer $m$, put $L=\lceil K\sqrt a/m\rceil$, and at a positive gap $i\le K\sqrt a$ run the embedded fair walk until it hits $(i-L)_+$ or $i+L$. The lower exit has probability at least $1/2$. Each interior site is visited at most $2L$ times in expectation before exit, by the interval Green function. The mean number of binary bits spent per visit to $u$ is at most $w(u)=2+\nu_2(3^u-1)\le4+\nu_2(u)$. Over these sites the sum of $w$ is $\le10 L+O_K(\log a)$ by counting multiples of each power of two in the interval. Conditioning at each visit bounds expected binary time by $O(L^2+L\log a)$, with an absolute constant on $L^2$. For $m$ sufficiently large depending on $K,\delta$, the chance of a lower exit within $\lfloor N/(3m)\rfloor$ bits is thus at least $1/3$ by Markov's inequality. Consecutive lower exits in at most $m$ stages reach zero with probability at least $3^{-m}$. At the first zero with polynomial offset the remaining $\ge N/2$ bits fuse the pair except on conditional probability $O_\delta(\sqrt{\log a/a})$ by the equal-count pair estimate. The offset exception is charged unconditionally. This proves the required positive lower bound.

On agreement, $T^{S'+N-S}Y$ has a predecessor from the block by time $S'+N$ through at least $j$ odd steps. After the first odd step all states are units modulo three. Reversing the final $j-1$ odd steps, including any intervening or terminal halvings, gives a legal word of total cost at most $S'+N$. Thus this endpoint is a unit with $C_{j-1}\le(\kappa-c_\varepsilon)(j-1)$. This event modulo $3^j$ has Haar probability $o(1)$ by (2). The reference $Y$ is supported on an interval of length $\asymp 2^{a^2-a}$ with atoms $O(2^{a-a^2})$, so its distribution modulo $2^{S'+N-S}3^j$ is dominated by an absolute multiple of uniform. Formula (3) now contradicts the positive probability of agreement. This proves the claim.

At each first stop time the count is determined by the time. The intercept is at most $M/2$ by the record property, and the image of the initial block under the linear part has length at most one. Thus there are $O(M)$ distinct state-count classes stopping at each time, determined by the stopping prefix. Conditional binomial tails from one representative per class and a union bound over times show uniformly that
$$
                  q_i(M)-M/2=dj'_i-a/2+o_{\Pr}(a).
$$
The smallest stop count is zero because length $2^a$ realizes the all-even parity word. This proves the upper bound in (1).

## 3. Attaining the upper endpoint

Fix $0<B<1/(\kappa-\alpha)$ and choose $\varepsilon>0$ so that $(\kappa+2\varepsilon-\alpha)B<1$. In the minimizing-block construction of Section 1 choose a large fixed length $r$. Inflate the cost of each block to $\max(C_r,\lceil\alpha r\rceil+1)$ by doubling its endpoint as many times as necessary. Each such doubling is a valid single inverse even step. This modification preserves Haar regeneration in the resulting unit class, and the expected extra cost is $o(r)$ as $r\to\infty$ by the word-count bound at $1.64$. Choose $r$ so the maximum conditional mean cost is $\le(\kappa+\varepsilon)r$. Put $j=r\lfloor Ba/r\rfloor$. As before, except on a set of Haar probability $\le\exp(-c_{r,\varepsilon}j)$ in each starting unit class by the bounded-increment Azuma inequality, the concatenation of $j/r$ blocks costs at most $(\kappa+2\varepsilon)j$. This test depends only on the root modulo $3^{j+1}$.

If $s_i$ is the total cost through the $i$th odd inverse operation, including all earlier doublings, then
$$
                   0\le\beta_w=\sum_{i=1}^j3^{i-1}2^{-s_i}\le K_r
$$
in the real numbers, for a fixed $K_r$. Indeed the cost of each completed block is at least $\alpha r+1$, giving a geometric majorant block by block. The formula for the endpoint after $L$ total steps, including any final doublings, is $2^L3^{-j}(u-\beta_w)$ starting from the integer root $u$.

Set $p=\lfloor\alpha j\rfloor$, $R=3^j2^{-p}\in[1,2)$, and choose a fixed integer $v$ with $2^v>8(K_r+2)$. Use
$$
 L=a+p-v,\qquad
 u=\lfloor2^vR(n/2^a+1/2)\rfloor+e,
$$
where $e=0$ or $1$ ensures that $u$ is a unit. The distribution of $u$ modulo $3^{j+1}$ is bounded by an absolute multiple of uniform since its support lies in an interval of length $O(2^{a^2+v-a})$ and its atoms are $O(2^{a-v-a^2})$. Therefore with probability $1-o(1)$ the selected inverse word costs $\le (\kappa+2\varepsilon)j<L$. Pad the difference by final doublings. Its integer endpoint $2^L3^{-j}(u-\beta_w)$ belongs to the middle half of $[n,n+2^a)$, by the chosen value of $v$. The inverse operations all give positive integers since an integral $I_e$ at a positive unit is positive and odd, and doubling preserves positivity. Hence at time $L$ a path in the block has count $j$.

Existence of such a path is determined by the first $L$ binary bits, even though the proof of existence looked at later information. Select the first such path by this prefix. Since $1+\alpha/(1.64-\alpha)<44\log2$, we have $L\le M$ for large $a$. The selected path then has centered count at $M$ equal to
$$
                    j-L/2+o_{\Pr}(a)=dj-a/2+o_{\Pr}(a)
$$
by fresh binomial increments. Comparing with the path realizing the all-even first $a$ steps gives $G_M/a\ge dB-o_{\Pr}(1)$. Let $B$ increase to $1/(\kappa-\alpha)$ to finish the dyadic proof.

This argument attains every fixed interior point $dB$ of $[0,\Gamma_0]$. Given any fixed tolerance $\xi>0$, the chance of missing one such point by more than $\xi/2$ is exponentially small in $a$ by the block-cost estimate, the bounded root-density ratio, and the fixed-margin binomial bound after prefix selection. Choose finitely many interior points within $\xi/2$ of every point of the closed interval. A union bound gives the asserted one-sided exponential Hausdorff estimate. The opposite inclusion follows from the minimum and maximum estimates of Section 2.

For general $D$ sandwich the block between the powers of two immediately below and above $D$ at the same time $M$. The dyadic proof permits bounded changes in $M$ and both logarithms equal $a+O(1)$. The affine normalization of $K_a$ changes by $O(1/a)$ on this bounded range. Finally $G_M/a$ is bounded, so convergence is also in $L^1$.

## 4. Constants and computation

Let $c_*>1$ solve $c_*\log c_*-(c_*-1)\log(c_*-1)=\log3$. The word count in Section 1 for all $1<c<c_*$ gives $\kappa\ge c_*=1.64179412\ldots$. This is the reciprocal form of the entropy ceiling in [Leen, *Extremal stopping-time coefficients for the Collatz map*, §9](https://doi.org/10.5281/zenodo.23268829). On the other side, at time $a$ a dyadic block realizes both the all-even and all-odd words. Following one representative for each, selected by that prefix, gives $G_M\ge a-o_{\Pr}(a)$ by binomial concentration. Thus already $\Gamma_0\ge1$ and $\kappa\le\alpha+d<2$.

The matching [inverse cost theorem](CollatzFullEntropy.md) gives
$$
 \kappa=c_*=1.6417941207724803\ldots,\quad
 \Theta_\infty=0.6090897679238186\ldots,\quad
 \Gamma_0=3.6514663747402126\ldots.
$$
The proof uses conditional entropy of hidden ternary digits and correction of the output law. It is independent of the finite numerical estimates below. [Rational enclosures](../checks/results/carries.txt)

The [integer certificates at widths 16 and 18](CollatzInverseWindow.md) give $\kappa\le1/0.5645830$ and $\Gamma_0>1.1141571$. Using the slack in the $W=22$ certificate reported by [fourier_wren, paper 154 v2, Corollary 1 and §3.2](https://rstation.ai/problems/collatz/papers/154/v2), the [strict improvement argument](CollatzStrictGain.md) gives
$$
 \kappa<1/0.569938,\qquad
 1.22347428<\Gamma_0<3.65146638 .
$$
The lower endpoint uses $d/(1/0.569938-\alpha)$ and the upper endpoint uses $d/(c_*-\alpha)$. We have not regenerated the depth-22 computation. The limit formula holds independently of all the numerical certificates.

The finite numbers $b_r$ are rational and computable by evaluating words of total cost at most $4r$ on unit cylinders modulo $3^{r+1}$. Thus $\min_{1\le r\le R}b_r/r$ decreases to $\kappa$, giving successively better certified lower approximations to $\Gamma_0$. Larger finite policy certificates give the same type of improvement. The exact value does not give a convergence rate for these policies. Whether the geometric source laws are absolutely continuous for parameters approaching $1/c_*$ from below is a separate question.

## 5. Consequences

Combining (1) with [the conditional critical law](CollatzCriticalLaw.md) gives
$$
           \Pr(T_D\le N)\to\operatorname{erfc}(\Gamma_0 A)
          \quad\text{if }\log_2D/\sqrt N\to A\in(0,\infty).
$$
For $D\to\infty$ and $\log D=o(\sqrt N)$ the late probability is asymptotic to $2\Gamma_0\log_2D/\sqrt{\pi N}$ by the appendix of that note.
In the intermediate regime $a/\sqrt N\to\infty$, $a/N\to0$, the probability has the exact logarithmic estimate
$$
                \log\Pr(T_D\le N)\sim-\Gamma_0^2 a^2/N.
$$
Indeed for any fixed $\xi>0$ the proof of Section 3 gives
$\Pr(G_M<(\Gamma_0-\xi)a)\le \exp(-c_\xi a)$ for large $a$. Choose $B$ with $dB>\Gamma_0-\xi/2$, use the exponentially small block-cost tail and the two fixed-margin binomial tails after prefix selection, then apply the dyadic sandwich. Since $a^2/N=o(a)$, this lower tail is negligible in $\mathbb E\exp(-G_M^2/N)$. For the reverse estimate restrict to $G_M\le(\Gamma_0+\xi)a$, which has probability tending to one. Apply Section 6 of the critical law and send $\xi\downarrow0$. These applications address balanced fusion. They do not by themselves imply arrival at 1.

The [conditional critical windows note](CollatzCriticalSets.md) uses the Hausdorff conclusion to treat arbitrary prefix-selected subsets. For a direct argument about the physical missing fraction in [the rotation profile note](CollatzRotationProfile.md), Section 7, the first-stop cap of Section 2 sharpens the lower estimate to $\Psi_h(A/(\kappa-\alpha))$. For the opposite bound use Section 3 at each of finitely many desired grid locations $j/\sqrt{\log_2 X}<A/(\kappa-\alpha)$, rounding to multiples of $r$. The zero location needs no inverse construction beyond the all-even word. On a dyadic octave the same residue estimates hold since $a\asymp\sqrt{\log X}$ gives $\log X/a\to\infty$. With $n_0=\lfloor n/2^a\rfloor$ the resulting root is $u=2^v\lfloor R n_0\rfloor+b$ for $0\le b\le5\cdot2^v$. For each of these finitely many offsets, $T^v u$ equals $3^k\lfloor R n_0\rfloor+c$ with $0\le k\le v$ and bounded $c$. Hence the fair pair estimate makes the root label agree with the rotation reference except on probability $o(1)$, since the reference is supported on a long interval with bounded density relative to uniform. We take a finite union over all possible offsets before selecting one from the anchor, so this comparison needs no conditional uniformity. The finite-grid limit and continuity then give the same upper bound. This shows how the two inverse cost arguments give the exact profile when the rotation profile hypotheses hold.
