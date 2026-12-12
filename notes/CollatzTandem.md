# Two consecutive groups in the uniform sampling theorem

We use [Growing powers](CollatzGrowing.md), GP, and [Sparse deformation](CollatzSparseDeformation.md), SD, with their notation. The logarithms here are natural unless marked. Write $\alpha=\log_2 3$, $d=1-\alpha/2$ and $\ell=-\log(1-.999d)>.23$.

**Theorem.** For $J\to\infty$, set
$$
                B_*=3\exp(.155\sqrt{\log\log J}).
$$
The sampling theorem of GP, including arbitrary interval restrictions on the angle, holds throughout
$$
             y\to\infty,\qquad y\le B_*\log_2 J
$$
with error $O_e(2^{-y^{.49}})$. In particular all conclusions of GP §4 hold with the growing exponent there replaced by
$$
                         B=\exp(.155\sqrt{\log\log\log X}),
$$
using $N$ in place of $X$ in the two density and clock statements.

The improvement comes from a second-moment argument for **two** consecutive groups. Each group still spans nearly all the available binary height at its own start. We retain only paths close to the affine scaling specified by their count. This allows a small table of terminal states between groups. We can then apply Cauchy–Schwarz at that cut, paying a separate second-moment norm for each group and only using supremum bounds for groups beyond both.

## 1. Budget

When $y\le\log_2 J$ the fixed-exponent theorem suffices. Otherwise take the constants in GP §1, in particular
$$
          \zeta=c_0 B_*^{-3},\quad
          \rho=\zeta/20,\quad D=\log(1/\rho)\le .465\sqrt{\log y}+O(1).
$$
The required rotation estimate still holds by [Rotation samples](CollatzRotationSamples.md) (2),(6) since $5B_*\le(\log J)^{1/3}$ eventually. Use the GP definitions of $T_0$, $r(t)=y-dt$, groups of length at most $.9991\,r(t)$, and blocks $k_i$ of lengths between $b/3$ and $b$, $b=\lfloor10^{-5}\rho y\rfloor$. Write $t_i$ for the start date of block $i$.

Pair the groups in order, leaving a singleton if required. Index pairs from $p=0$. For each block $i$ in pair $p$ let
$$
 \begin{aligned}
   A_p&=(D-2\ell p)_+,\qquad \delta_i=D^{-4}e^{-A_p},\\
   B_p&=\left\lceil e^{5D}\prod_{j<p}(D^{14}e^{2A_j})\right\rceil,\qquad
    m_i=\lfloor k_i/B_p\rfloor,\qquad u_i=\delta_i^2 m_i .
 \end{aligned}                                                     \tag{1}
$$
By GP §1 each pair has duration $O(ye^{-2\ell p})$, and $2\ell p\le D+O(1)$. Hence
$$
       \log B_p\le D^2/(2\ell)+O(D\log D)
                       \le .48\log y,
$$
using $.465^2/.46<.48$. Consequently $u_i\ge y^{.51}$ for large $y$, since $k_i\gg \rho y$, $D=O(\sqrt{\log y})$, and $\delta_i\ge D^{-4}\rho$. Put $S=y^{.50}$. In (12) of SD with $b=B_p,\delta=\delta_i,m=m_i$, the duration $a B_p$ is $o(S)$ and $S=o(u_i)$, so all the size assumptions hold. For the cumulative costs we claim
$$
   \sum_i\big(\delta_i k_i+m_i\log(2B_{p(i)})+B_{p(i)}\big)
                                                =o(\rho y),          \tag{2}
$$
$$
   \sum_{p(j)>p(i)} m_j\delta_j\log(1/\delta_j)
                                          =o(u_i) .                 \tag{3}
$$
Indeed each pair contributes $O(D^{-4}\rho y)$ to the first sum of $\delta_i k_i$. Also $B_p\ge e^{5D}$, the number of pairs is $O(D)$ and there are $O(1/\rho)$ blocks, proving (2). For (3), each later pair $q>p=p(i)$ contributes $O(D^{-3}\rho y/B_q)$. The sum is thus
$$
       \ll D^{-3}\rho y/B_{p+1}
       \ll D^{-17} e^{-2A_p}\rho y/B_p=o(u_i).
$$

## 2. Restricted operators

Use SD (12) on the first $m_i B_p$ steps of block $i$. Accept the tuples satisfying the suffix cap (1) there with parameter $S$ and also
$$
             |q-m_i B_p/2|\le10^{-6}\rho m_i B_p
$$
for the total odd count $q$. Append the remaining $k_i-m_i B_p$ steps exactly, on the right of each operator, with no test on this short remainder. Let $U_i,G_i$ be the resulting restricted exact and approximate operators, respectively. Their action uses only the integer state and a cumulative count. The local tuples begin empty and are forgotten at the end of each block.

Under uniform input on one period of $2^{k_i}$, the rejection probability is $O(2^{-S/2})$ by SD and the binomial bound. Under either sample, the probability of any rejection on the actual path is $O_e(2^{-y^{.49}})$. In fact GP §3 gives the same $\Omega$ and the estimates of [Any logarithmic width](CollatzAnyLog.md), AL (5)–(9), since $\rho=y^{-o(1)}$ and $\eta=10^{-6}\rho$. Apply AL (9) under either sample to each rejection indicator, of period dividing $2^b$, then add the exceptional probability $O_e(2^{-c\rho^3 y})$ outside $\Omega$.

Write $\|\cdot\|_t$ for the odd-progression norm of GP §2. For any $v\ge k_i$ we have
$$
      \|U_i\|_{v-k_i\to v}\le1,\qquad
      \|U_i-G_i\|_{v-k_i\to v}\le e^{-c u_i},\qquad
      \|G_i\|_{v-k_i\to v}\le1+ e^{-c u_i} .                       \tag{4}
$$
These follow directly from SD since the exact remainder has norm at most one. Furthermore the **absolute row sum** of $G_i$ is at most
$$
                       \exp(C m_i\delta_i\log(1/\delta_i)).
                                                                    \tag{5}
$$
Indeed in the defining polynomial of SD §4, at most $\delta_i m_i$ of the $m_i$ positions use $D$ in that notation. Each such factor costs at most two in absolute row sum and all others cost one. Sum the binomial bounds, since the coefficient weights in that formula are between zero and one. The logarithmic frequency cost of $G_i$ is at most
$$
                   C(\delta_i k_i+m_i\log(2 B_p)+B_p)
$$
by SD (4) and GP §2 on the exact remainder.

In any product of $U_i,G_i$ over a consecutive string of blocks, every term has count increment $q$ determined by its count choices. At a total duration $l$, its slope $\lambda=3^q2^{-l}$ satisfies
$$
                |-\log_2\lambda-dl|\le .0001 \rho y,              \tag{6}
$$
since the count test applies on each long part and the sum of the lengths of all short remainders is $o(\rho y)$ by (2), while $T_0\le5y$. Each individual whole block has slope at most one by the very same argument, using $B_p=o(\rho k_i)$.
From an initial integer $z$, the final state $v$ of every term satisfies
$$
                         |v-\lambda z|\le2^{3S},                 \tag{7}
$$
apart from terms with total absolute row mass at most $e^{-y^{1.5}}$. Indeed SD (3) on a single block gives an error at most $2^{S+o(S)}$ on that block, even with the extra $O(B_p)$ in its logarithm for the exact remainder, outside absolute mass $e^{-(m_i B_p)^2}$. We have $m_i B_p=y^{1-o(1)}$. Sum over the blocks using the nonexpansive slopes and bound all other row masses by (5). This proves (7), and it holds without exceptions for the exact operators. We use (7) only for estimates, never to alter the operators being tested for sparsity.

## 3. Two second moments

All tests in what follows may be Hilbert-valued. We first record a direct variation of GP §2. Start a product at block $i$ and continue to the end of its **single** group, using only $G_j$ except that the first factor can be $U_i-G_i$. Apply this product to $h$, of supremum at most $H\le e^{o(\rho y)}$ and with at most $2^{2\rho y+O(1)}$ state frequencies independent of the cumulative count register. Call the resulting function $P$. Let $\omega=1$ if all factors were $G_j$, and $\omega=e^{-c u_i}$ if the first was a difference. For any fixed integer shift $s'$ and count $l$, and
$$
                   2^{r(t_i)-.0001\rho y}\le V\le Y^5 ,
$$
under either sample,
$$
          \mathbb E\,\|P(\lfloor Vu/Y\rfloor+s',l)\|^2
                          \ll H^2\omega^2+2^{-10\rho y}.            \tag{8}
$$
Here $u$ is the real sample in AL §1, unrelated to the operator budgets $u_i$.

Indeed on the continuous sample the stated range of $V$ contains a full binary period for the remaining group duration, and the first term follows by (4) as in GP (5)–(6). For the sampled law use AL (3) with $\zeta=20\rho$. The frequencies of $P$ number at most $2^{3\rho y}$ by (2), including $(k_i+1)2^{k_i}$ branches for the one possible exact factor, whose restriction depends only on its low word. By (5) its supremum is at most $2^{\rho y}$ and hence the same holds for each coefficient norm by Cesàro extraction. Thus the Fourier coefficient sum for the squared norm is at most $2^{8\rho y}$. This proves (8).

Fix a terminal scalar test $h$ bounded by one and periodic in the state with period $2^{\lceil2\rho y\rceil+2}$. Telescope the difference of the two products acting on $h$ at $(N,0)$ with $N=\lfloor u\rfloor+e$, using the exact operators on the left, the approximate operators on the right. At the difference in block $i$ consider first the case that $i$ is in the second group of a pair or in the last singleton. Then apply (8) with the later pairs absorbed into the test. Their supremum cost is $e^{o(u_i)}$ by (3),(5). Their frequency cost adds $o(\rho y)$ to the logarithm by (2), which is admissible in (8) by its proof. The exact left factors give zero on rejection. On acceptance there are $O(y)$ possibilities for the prefix count and thus for the slope $\lambda$ in (6). The resulting state $z$ equals $\lfloor\lambda u\rfloor+s'$ with $|s'|\le2^{4S}$ by (7). Apply (8) with $V=\lambda Y$ and use Cauchy–Schwarz, summing without restriction over the possible shifts and counts. Because $S=o(u_i)$ this costs $O(e^{-c'u_i})$ in expectation.

Now suppose block $i$ is in the first group and has a second group after it in its pair. Write $A$ for the product from $i$ to the end of the first group, starting with $U_i-G_i$. Write $g$ for the remaining product applied to $h$. This starts at the second group and includes all later pairs. By (3),(5) and (8), at the start date of that second group and in the corresponding range of $V$,
$$
             \mathbb E\,|g(\lfloor Vu/Y\rfloor+s',l)|^2
                             \le e^{o(u_i)}                        \tag{9}
$$
for every shift and count as before. Its supremum over the integers is at most $e^{O(y)}$.

Apply $A$ to the test
$$
               (v,q)\longmapsto {\bf e}_{(v\bmod 2^{\lceil5S\rceil},q)}
$$
with distinct orthonormal vectors for all displayed indices. This test has supremum one and at most $2^{\lceil5S\rceil}$ state frequencies, independently of $q$. For each input $(z,l)$ write $a_{z,l}$ for the output vector. By (8),
$$
         \mathbb E\,\|a_{\lfloor Vu/Y\rfloor+s',l}\|^2
                           \ll e^{-c'u_i}                         \tag{10}
$$
at the first group's block $i$, uniformly. These coordinates store the signed row weights of $A$, grouped by target residue and final count.

Given $z,l$ let $\mathcal C(z,l)$ consist of all pairs of target state $v$ and cumulative count $q$ allowed by (6)–(7) for $A$, with slope fixed by $q-l$. We can restrict to $0\le q-l\le T_0$. For each $q$ the permitted interval for $v$ has width at most $2^{3S+1}$. Thus the displayed basis indices are distinct over this entire set.
When the past is an accepted prefix from date zero, impose (6) for that prefix followed by the displayed total count as an additional restriction in the definition of the table. No contributing transition violates this count condition. The total absolute mass at excluded targets is at most $2e^{-y^{1.5}}$ by (7). Assign the values of $g$ on $\mathcal C(z,l)$ to their basis indices, extending by zero elsewhere. Pair with $a_{z,l}$, paying at most twice the supremum times the excluded mass, also allowing for aliasing. It follows that
$$
     |(Ag)(z,l)|
       \le \|a_{z,l}\|\left(\sum_{(v,q)\in\mathcal C(z,l)}
                         |g(v,q)|^2\right)^{1/2}+ e^{-y^{1.4}}.     \tag{11}
$$

For the actual accepted prefix we apply (10) as in the one-group case, summing over its $O(y)$ counts and the $2^{O(S)}$ possible shifts. In the second factor of (11), restrict to those $(v,q)$ also satisfying (6) for the total duration from date zero to the start of the second group. This costs nothing since every contributing transition has accepted counts on each individual block of the full prefix. Equivalently the table can be so restricted from its definition, when there is an accepted past. Each such $v$ equals $\lfloor\lambda' u\rfloor+s''$, with $\lambda'$ given by the total count $q$ and $|s''|\le 2^{6S}$. This follows by composing the two affine formulas in (7), since the second slope is at most one. Therefore the expectation of the sum inside the root, on the accepted prefix, is bounded by $e^{o(u_i)}$ by (9), summing over $O(y)2^{O(S)}$ choices. Both bounds use unrestricted expectations on the right and require no fresh randomness after the cut. Cauchy–Schwarz on (11) now gives $O(e^{-c''u_i})$ for each expected absolute telescoping error.

## 4. Completion

All terms in the telescope have now been handled under either law. The final approximate product has $2^{2\rho y+o(\rho y)}$ or fewer frequencies and supremum $2^{o(\rho y)}$, so its two expectations differ by $O(2^{-10\rho y})$ by the rotation estimate. For an arbitrary test of the true terminal pair, use its periodic extension from the first state period chosen above. This agrees on every accepted path by (6)–(7), since $r(T_0)\le \rho y+1$. Earlier visits to any fixed threshold are also impossible on accepted paths for large $y$. Indeed at block boundaries the slope part alone is at least $2^{.999\rho y}$, and there are at most $b$ halvings in any block. Thus the rejection probabilities in §2 and the sum over $O(1/\rho)$ blocks give the stated error. Angle restrictions apply to the main Fourier comparison by the same rotation estimate, while bounds of nonnegative errors can omit the restriction. GP §4 with this comparison proves all the applications, since $\sqrt{\log\log J}$ changes by $o(1)$ for $J\asymp \log X$ or $J\asymp\sqrt{\log X}$, and $y=o(\sqrt{\log X})$ throughout those applications.
