# Explicit bounds for surviving Collatz residuals

Write $T$ for the shortcut map and $Q_k$ for its count of odd inputs through $k$ steps. Use the [residual bounds](CollatzResidualBounds.md), abbreviated RB. A pair $(u,w)$ with $u\ge0$ and $w>2$ is counted once if the label $(3^u+w,a+u)$ occurs as $(T^k n,Q_k(n))$ on both sides of the cut $\lceil 2^k/3^a\rceil$ in $[0,2^k)$. Take the union over $1\le a\le A$. Let $N(A,U)$ count these pairs through $u\le U$ with no bound on $k$. Let $D(A,K)$ count them through $k\le K$ with no bound on $u$.

Suppose every positive start below $M=2^m$ reaches 1 and $m\ge13$. For $t=m-3$ let $B_j$ be the partial sums of independent fair bits from $B_0=0$. Define
$$
 L=3+1/M,\qquad v_M=\log_2 L,\qquad
 V=\min_{0\le j\le t}\frac{L^{B_j}}{2^j},\qquad
 H_M=\frac{333}{80M}
   \left(\frac23\mathbb E V+\frac5{56}\mathbb E V^2\right).
$$

**Theorem.** For any integer cut schedules with $1\le A(U)\le1.0971\log_3 U$ or the analogous bound at $K$,
$$
 \limsup_{U\to\infty}\frac{N(A(U),U)}{U}\le v_M H_M,\qquad
 \limsup_{K\to\infty}\frac{D(A(K),K)}{K}\le H_M.                     \tag{1}
$$
The conclusion also holds throughout $1\le A(U)\le c_0(\log U)^{3/2}/\sqrt{\log\log U}$ for an absolute $c_0>0$, and similarly at $K$. For this extension use the [longer range of cuts](CollatzResidualRange.md), §4. In the proof leading to (3) below truncate at $\lfloor\tfrac12\log_3 U\rfloor$ with the tolerance from that result, or use $K$ in place of $U$ for the time cutoff. The exceptional launches still contribute $o(U)$ or $o(K)$ and the period of the retained test is $O(\sqrt U)$ or $O(\sqrt K)$.

The [integer checker](../checks/verify_source_launch.py) gives the following upper bounds, using $v_M<233/147$.

| $m$ | $H_M$ | $v_M H_M$ |
|---:|---:|---:|
| 13 | $9.53539\cdot10^{-5}$ | $1.511391\cdot10^{-4}$ |
| 18 | $1.98399\cdot10^{-6}$ | $3.14469\cdot10^{-6}$ |
| 24 | $2.019684\cdot10^{-8}$ | $3.201268\cdot10^{-8}$ |
| 35 | $4.9111\cdot10^{-12}$ | $7.7842\cdot10^{-12}$ |
| 71 | $1.04425\cdot10^{-23}$ | $1.65516\cdot10^{-23}$ |

The premise through $m=24$ follows from the [kernel-checked first drops](../formal/Collatz/DropTransfer.lean). Through $m=35$ it follows from the [finite check for simple paths](CollatzSimpleCorrection.md), §4. The last row requires the separate verification through $2^{71}$, for example [Bařina's project](https://pcbarina.fit.vutbr.cz/). The estimates here do not prove that any of these limits vanish.

At $m=35$, the [exact comparison](../checks/results/source_launch.txt) implies runs of $128\,465\,352\,894$ clean relative counts by the [covering inequality](CollatzCleanRuns.md). This uses the Python and C++ range verification, as well as the paper arguments below. The corresponding [end-to-end Lean bound](CollatzResidualWalk.md) uses a reflected walk and a shorter range check.

For general $m$ the formula gives $H_M\ll M^{-1-\eta}(\log M)^{-3/2}$, where $\eta=1-H_2(1/\log_2 3)=.050044\ldots$ and $H_2$ is entropy in bits. The ineffective power in RB §6 is stronger. Here the coefficients are computable using one short recurrence per moment.

## 1. A two-digit bound on the inverse offset

An inverse gap $e\ge1$ sends $y$ to $(2^e y-1)/3$, requiring integrality. For uniform $y$ modulo $3^a$, let $P_a(x)$ be the probability that some legal word of length at most $a$ has offset greater than $x$. The offset of a word is $\sum_i 3^{i-1}2^{-(e_1+\cdots+e_i)}$, with the empty word allowed and no final unit restriction. Equivalently take $y$ Haar uniform on the ternary integers. We prove for every $a$ that
$$
        P_a(x)\le\frac{C}{(x+b)^2}
        \quad(x\ge16),\qquad C=37/10,\quad b=8/5.                \tag{2}
$$

Given the first gap $e$, the new threshold is $x_e=(2^e x-1)/3$. There is one possible class of $y\bmod3$, and its child is uniform. Thus the union bound is $\sum_e P_{a-1}(x_e)/3$. For $x\ge16$ the induction will supply (2) also for the child arguments down to $(2\cdot16-1)/3$. The required inequality after removing $C$ and bounding the tail is
$$
 (x+b)^2 \left(\sum_{e=1}^{14} \frac3{(2^e x+3b-1)^2}
                       +\frac{1}{(2^{14} x)^2}\right)\le 1 .
$$
It is convex as a function of $1/(x+b)$, being a sum of positive multiples of inverse squares of positive affine functions. At infinity there is equality, and the checker tests $x=16$.

On $0\le x<16$ use cells $i=\lfloor128x\rfloor$ and a vector $p_i$ of bounds for the unconditional probability. Start all entries at $2/3$ since a nonempty legal word needs a unit. Keep $p_0=2/3$. At $i\ge1$ use the lower endpoint $x=i/128$. For $1\le e\le14$ index the child by $j_e=\lfloor(2^e i-128)/3\rfloor$. For $y=1,2$ consider only $e$ with $2^e y\equiv1\bmod3$. Let $J_y$ consist of those exponents with $0\le j_e<2048$. In a constant $c_y$ include
* one for each remaining allowed exponent through 14 with $j_e<0$,
* $C/(j_e/128+b)^2$ for each with $j_e\ge2048$,
* and $12C/(5(2^{14}x)^2)$ for $y=2$, or $3C/(5(2^{14}x)^2)$ for $y=1$.

The last terms sum the geometric tail over the appropriate parity, since $x_e\ge16$ for $e>14$ and $3b>1$. For residue zero all conditional bounds at nonnegative thresholds are zero.

Bound the probabilities conditional on $y\bmod3$ by
$$
 v_{i,y}=\min(1,c_y+\sum_{e\in J_y}p_{j_e}), \quad y=1,2,
 \qquad v_{i,0}=0 .
$$
Use $v_{0,1}=v_{0,2}=1$. When conditioning instead on a unit $z\bmod9$ with $z\equiv y\bmod3$, use
$$
 w_{i,z}=\min\left(1,3c_y+\sum_{e\in J_y}
          v_{j_e,\,[(2^e z-1)/3]_3}\right).
$$
Here $[\cdot]_3$ is reduction modulo three. Indeed the child's residue is now known and its remaining digits are uniform. Conditioning can increase each contribution to $c_y$ by at most three. This second estimate saves a loss when several gaps can work on the same residue.

Replace $p_i$ simultaneously by
$$
       \min\left(p_i,\ \tfrac13\sum_y v_{i,y},\
                         \tfrac19\sum_{z\ {\rm unit}} w_{i,z}\right).
$$
Round $c_y$ and the two averages upward to multiples of $(9\cdot10^{18})^{-1}$. Perform 64 rounds. The checker certifies
$$
  \max_{i\ge\lfloor128\cdot31/3\rfloor}
        p_i((i+1)/128+b)^2\le3.6612667525<C.
$$

To verify the resulting bounds by induction, all update maps are monotone. Each last entry dominates the minimum of the cap and the two newly computed averages at the last vector, since the vectors decrease. Use this fixed last vector at every word length. The case of length zero is immediate. For length $a$, first bound the single-digit conditional probabilities by $v$ using length $a-1$, then the two-digit probabilities by $w$ using the single-digit bounds at length $a-1$. The cap and the two averages now give the unconditional bound on the grid, and the convex argument gives (2) outside it. This also checks the child bound used there by the certified overlap down to $31/3$.

## 2. Requiring survival

Put $\mathcal E=\{z\ge1:z\text{ does not reach }1\}$. We first obtain bounds for the left sides in (1), respectively
$$
 v_M\,J,\qquad J,\qquad
        J=\frac{9C}{8}\sum_{\substack{z\in\mathcal E\\z\not\equiv2\bmod3}}\frac1{z^2}.
                                                                    \tag{3}
$$
Indeed RB §§2, 3, 6 reduce the problem to times $j$ with
$$
                Q_j(z)=u,\quad T^j z=w,\quad B_A^*(z+2^j)>z,
$$
where $B_A^*$ is the maximum offset with first gap one. In RB §6 truncate to $\lfloor\log_3 U-\sqrt{\log_3 U}\rfloor$ gaps and threshold $(1-\epsilon)z$, with $0<\epsilon<1/2$. The long-word error is $o(U)$ uniformly in the schedule by that argument. For $D(A,K)$ replace $U$ by $K$ and use $j\le K$ in place of $j\le v_M U+A+O_M(1)$.

At a fixed $z\ge M$ the first gap requires $z\not\equiv2\bmod3$ and restricts $j$ to half a full period. Conditionally the child is uniform, so (2) bounds the admissible fraction over a period by
$$
 \frac{C/2}{((2(1-\epsilon)z-1)/3+b)^2}
                     \le\frac{9C}{8(1-\epsilon)^2 z^2}.
$$
Each $j$ contributes at most one pair at fixed $z$. Passing to the full-period bound costs $o(1)$ in the normalized estimates because the period is sublinear and the upper bounds are summable. For each fixed $z$ reaching 1 only finitely many $j$ can contribute, since $w>2$. Truncate the sum at a fixed large $z$, take the limsup, then remove the truncation using summability and let $\epsilon\downarrow0$. This proves (3).

Now each $z\in\mathcal E$ stays at least $M$ forever, giving
$$
 M\le T^j z\le z L^{Q_j(z)}2^{-j}.
$$
Within a fixed class modulo $d=2^t$, all $Q_j$ for $0\le j\le t$ agree. As the class varies these are the fair partial sums by the parity bijection. In that class, admissible $z$ must satisfy $z\ge x=M/V$. Keeping only $z\not\equiv2\bmod3$ leaves two out of each three consecutive members of the class. Consequently the class contributes to the sum in (3) at most
$$
 \sum_{i\ge0}\left((x+3id)^{-2}+(x+(3i+1)d)^{-2}\right)
            \le \frac{2}{3dx}+\frac{5}{7x^2}.                     \tag{4}
$$

For the last inequality subtract the proposed bound at $x+3d$ from that at $x$. The difference majorizes the first two terms as soon as, for $r=d/x$,
$$
 \frac{(3r+1)(3r^2+5r+4)}{3(1+r)^2(3r+2)}\le5/7.
$$
This function increases on $0\le r\le 1/8$ by differentiation and ends at $3289/4617<5/7$. Summing (4) over the $d$ classes gives (1) by (3).

## 3. Computing the running minimum

For $p=1,2$ let $h_n$ denote the expectation of $V^p$ using horizon $n$ and put $a_n=\mathbb E \min(1,L^{B_n}2^{-n})^p$. Use Spitzer's identity
$$
        h_0=1,\qquad n h_n=\sum_{i=1}^n a_i h_{n-i}.               \tag{5}
$$
For clarity, temporarily perturb the independent log increments by independent continuous noises. Almost surely no two disjoint nonempty groups have the same mean. For a permutation on $n$ labels, cyclically rotate each cycle's increments so that the partial sum path lies above its chord. This rotation is unique by starting just after the minimum of the centered partial sums. Order these rotated cycles by increasing slope. Their chords form the lower convex hull of the concatenated path, so the construction is bijective with linear arrangements. The path minimum equals the sum of the negative cycle totals. Averaging its exponential with multiplier $p$ gives the product of $a_i$ over cycle lengths. The cycle containing the first label has length uniform on $1,\ldots,n$, leaving a uniform permutation. This proves (5), and the noises can be removed by bounded convergence. The checker multiplies both $a_i$ and $h_i$ by $2^i(2M)^{pi}$ and evaluates the recurrence with integers.

For the stated order bound put $q=1/v_M$, $\rho=2^{H_2(q)-1}$ and $\theta=\log_L(q/(1-q))\in(0,1)$. In the binomial sum for $a_n$, changing to the distribution $\mathrm{Bin}(n,q)$ gives the multiplier $\rho^n L^{-\theta(j-nq)}$ at $j$. The maximum mass of that binomial is $O(n^{-1/2})$ by Stirling, uniformly for $M\ge 2^{13}$. Multiplication by $\min(1,L^{j-nq})^p$ leaves geometric decay on both sides of $nq$, so $a_n\ll\rho^n n^{-1/2}$. By (5) the formal generating series of $h_n$ is $\exp(\sum_{n\ge1}a_n z^n/n)$. After removing $\rho^n$ the inner coefficients are summable, say with sum $B$, and bounded by $C_0 n^{-3/2}$. In the $k$th power one index is at least $n/k$, giving coefficient at most $kC_0(n/k)^{-3/2}B^{k-1}$. Summing with weights $1/k!$ gives $h_t\ll\rho^t t^{-3/2}$. Since $q=1/\log_2 3+O(1/M)$ and $t=m-3$, this proves the claim.
