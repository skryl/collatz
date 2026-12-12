# Growing powers in every interval

Use the notation of [Any logarithmic width](CollatzAnyLog.md), AL, including $\alpha=\log_2 3$, $d=1-\alpha/2$, $Y=2^y$, and the two laws $\mu,\nu$. Unmarked logs are natural. The other inputs are [Rotation samples](CollatzRotationSamples.md), RS §§4–5, and [Sparse tail](CollatzSparseTail.md), ST §§5–6.

**Theorem.** In (1) of AL one may take the growing exponent
$$
                  B=(\log\log\log X)^{1/9}.                       \tag{1}
$$
This applies to both the single fast hit with ordinary clock at most $(1+\epsilon)\log_2 X$, for each fixed $\epsilon>0$, and the $X^{0.178301915}$ disjoint polynomial runs with one common first arrival time at most $1.1\log_2 X$. The interval assertion holds at every sufficiently large real $X$.

The principal loss in AL is the product of the future supremum norms after every replacement. We test those future factors in $L^2$ by sparsity, by retaining the exact first block of a difference inside each Fourier test. On the continuous sample we need the supremum estimate only after a group of consecutive replacements of total duration nearly the entire remaining binary height. This reduces the number of losses from order $1/\rho$ to order $\log(1/\rho)$, where $\rho$ is the proportion of height held in reserve.

## 1. Parameters

In the sampling theorem take
$$
       B_*=3(\log\log J)^{1/9},\qquad J\to\infty,\qquad
       1\ll y\le B_*\log_2 J,\qquad y\to\infty .
$$
We prove AL (2) with error $\ll_e 2^{-y^{.9}}$. The same bound holds on the probability of any arrival before or at $T_0$. When $y\le\log_2 J$ use AL directly with fixed exponent one. Henceforth assume $y>\log_2 J$.

RS (2),(6) give AL (3), uniformly, with
$$
 \zeta=c_0 B_*^{-3},\qquad \rho=\zeta/20,\qquad
              T_0=\lfloor (1-\rho)y/d\rfloor,
$$
for sufficiently small absolute $c_0>0$, since all frequencies there use exponent $5 B_*$. Thus $\rho^{-1}=O((\log y)^{1/3})$. Write $r(t)=y-dt$. Divide the time interval $[0,T_0]$ into consecutive groups starting at $t$ of duration
$$
    \min\{T_0-t,\ \lfloor .999\, r(t)\rfloor\}.
$$
To avoid any very short final group, if the final remainder after a full group is positive and less than $b=\lfloor10^{-5}\rho y\rfloor$, append it to that group instead. All groups then have lengths at most $.9991\,r(t)$ and at least $b$. Divide each group into blocks of lengths $k_i$ between $b/3$ and $b$, as equal as possible. Number the blocks starting with 1, and the groups starting with 0. Denote the start time of block $i$ by $t_i$. Write $t_{m+1}=T_0$ if there are $m$ blocks.

Put $\eta=10^{-6}\rho$. For a block in group $j$ set
$$
    \delta_i=\delta(j)=(\rho^{3000})^{(2.001)^j},\qquad
          a_i=\frac{c\delta_i^2}{\log^4(\mathrm e/\delta_i)},      \tag{2}
$$
with sufficiently small absolute $c>0$ as in ST (6).

The number of groups is at most
$$
       \frac{\log(1/\rho)}{-\log(1-.999d)}+O(1).
$$
Indeed for successive full groups $r$ decreases to $(1-.999d)r+O(1)$ and stays at least $\rho y$. Since
$$
                     \frac{\log(2.001)}{-\log(1-.999d)}<2.99,
$$
we have $\log(1/\delta_i)\ll \rho^{-2.99}\log(1/\rho)=o(\log y)$ uniformly. In particular $a_i k_i=y^{1-o(1)}$. We use
$$
     \sum_i\delta_i k_i\le 5\rho^{10} y,
         \qquad
       \sum_{\ell\text{ in groups after }j}\delta_\ell k_\ell
                               =o(a_i k_i)
                 \quad(i\text{ in group }j).                    \tag{3}
$$
For the latter use $5y\delta(j)^{2.001}$ as an upper bound and observe $\delta_i^{.001}\log^4(\mathrm e/\delta_i)=o(\rho)$ in every group.

## 2. Testing one replacement

Recall $U_k h(z,l)=h(T^k z,l+P_k(z))$ and the odd-progression norms $\|\cdot\|_v$ of ST §1. For each block use the sparse operator $G_i$ of ST §6. We have
$$
  \|G_i\|_{\infty\to\infty}\le2^{\delta_i k_i},\qquad
  \|U_{k_i}-G_i\|_{v-k_i\to v}\le2^{-a_i k_i},
           \qquad\|G_i\|_{v-k_i\to v}\le1+2^{-a_i k_i}           \tag{4}
$$
when $v\ge k_i$. Each terminal frequency, with arbitrary bounded coefficients on the cumulative count $l$, gives at most $2^{\delta_i k_i}$ frequencies independent of $l$ under $G_i$. The second bound follows from ST §§5–6 in the testing norms before passing to the pointwise envelope. Indeed their product estimates apply for any number of unused bits after the operators, with the norm on that many bits on the input. The third follows since the exact $U_{k_i}$ has norm at most one between these spaces by odd affine stride on fixing the low $k_i$ bits.

All these bounds are uniform at (2). In ST §6 the cost parameter $u$ is a small constant times $\delta_i^2 k_i/\log^4(\mathrm e/\delta_i)=y^{1-o(1)}$, far above the required $\log k_i$, and the estimates in ST §5 use absolute constants.

Take a terminal test $h$ bounded by one, periodic in its first argument of period $2^{\lceil2\rho y\rceil+2}$. For each $i$ put
$$
        E_i=(U_{k_i}-G_i)G_{i+1}\cdots G_m h .
$$
Write $v_i$ for the duration from $t_i$ to the end of its group, including block $i$. Then $v_i\le .9991 r(t_i)$, since this holds at the first block and the left side decreases faster thereafter. Use (4) on all the blocks from $i$ through the end of that group. The input to those operators has supremum at most $2^{o(a_i k_i)}$ by (3), and the product of the same-group factors $1+2^{-a_\ell k_\ell}$ is bounded by two. Thus
$$
                     \|E_i\|_{v_i}\le 2^{-a_i k_i/2}.              \tag{5}
$$

Fix a count $l$. On a single input frequency $\xi$, $U_{k_i}$ has at most $(1+k_i)2^{k_i}$ branches. Indeed at each count $p$ it gives $\xi 3^p 2^{-k_i}$ times the argument in the phase, together with a periodic multiplier of period $2^{k_i}$ for the intercept and count condition. It follows from (3) and the branch bounds of (4) that $E_i(\cdot,l)$ has at most
$$
             2^{2\rho y+O(\log y)+k_i+\sum_j\delta_j k_j}
                                  \le 2^{3\rho y}
$$
frequencies.

Its supremum is at most $2^{\rho y}$, so the sum of absolute coefficients of $|E_i(\cdot,l)|^2$ is at most $2^{8\rho y}$ by Cesàro extraction.

We conclude that, under either sample, uniformly in integers $l\ge0$, $s'$ and scales
$$
       2^{r(t_i)-.0001\rho y}\le V\le Y^5 ,
$$
one has
$$
      \mathbb E\,|E_i(\lfloor Vu/Y\rfloor+s',l)|^2
                               \ll 2^{-a_i k_i}.                   \tag{6}
$$
Here $u$ is the real sampled point of AL §1. Under $\nu$, cover the interval of length $V+O(1)$ by intervals of $2^{v_i}$ consecutive integers, and use (5) with stride one and the $O(1/V)$ bound on atom masses. Our chosen $V$ exceeds $2^{v_i}$. Under $\mu$ use AL (3) on the finite polynomial for the square, at cost $O(2^{-12\rho y})$ since $\zeta=20\rho$. The same estimates hold with an interval restriction in the angular variable, without renormalization.

## 3. From (6) to the sampling theorem

Use AL §§1–2 with the new $b,\eta,\rho$. In particular AL (4) holds and AL (5)–(8) apply with bad probability $O_e(2^{-c_2\rho^3 y})$ and sharper error
$$
      |-\log_2\lambda_t-dt|
                    \le \eta(2T_0+b)\le .0001\rho y
                           \qquad (0\le t\le T_0)
$$
on $\Omega$. Indeed the binomial estimate for AL (6) gives an exponent of order $\eta^2 b\gg\rho^3 y$, which absorbs the polynomial union costs. The other constants there are uniform.

Consequently the dyadic Cauchy–Schwarz proof of AL (9) applies to $|E_i(z_{t_i},P_{t_i}(N))|$, with (6) in place of the periodic test estimate. Namely on $H\le W_{t_i}<2H$ use AL (8) to bound the mass on $\Omega$ by $O_e((1+y)^6/H)$. The last argument of $E_i$ fixes $\lambda_{t_i}$ and therefore an admissible $V=\lambda_{t_i}Y$. Sum (6) over $O(1+y)$ possible counts and $O(H)$ possible shifts $s'$ to bound the expected square on this part of $\Omega$ by $O((1+y)H\,2^{-a_i k_i})$. Hence
$$
    \mathbb E\,\mathbf1_\Omega
        |E_i(z_{t_i},P_{t_i}(N))|
                   \ll_e (1+y)^6 2^{-a_i k_i/2} .
$$
These are exactly the terms in the telescope of AL (11). Their sum is $O_e(2^{-y^{.9}})$ since $a_i k_i=y^{1-o(1)}$ uniformly and $m=O(1/\rho)$. On $\Omega^c$ the direct supremum bound $1+2^{5\rho^{10}y}$ costs even less after multiplication by the bad probability.

The rest of AL §3 applies unchanged. The period chosen for $h$ covers all actual terminal states except on probability $O_e(2^{-y^{.9}})$ by AL (8) and the displayed slope estimate, so arbitrary terminal tests are allowed. The Fourier comparison on the approximate product uses at most $2^{3\rho y}$ frequencies and supremum at most $2^{\rho y}$. This proves the claimed sampling theorem, also with either expectation restricted to a given angle interval in the sense of RS.

## 4. Consequences

Take $L=\log_2 X$, $Y=L^{B+1}$ with (1). Both sample lengths $J$ in AL §§4–5 are of order $L$, so $Y\le J^{B_*}$ eventually. The proof of AL (12) uses only vanishing error and $b\to\infty$. In the remaining steps replace $O_B(\log L)$ costs there by $O(y)$. Since $y=o(\sqrt L)$, the strict margins on the clock, on the final exponent $R$ there, and $2^{-\sqrt L}=o(1/Y)$ all still hold. This proves the theorem.

Likewise [Logarithmic intervals](CollatzLogIntervals.md) Theorems 1–2 now apply under
$$
                   1\le M/N\le(\log N)^{(\log\log\log N)^{1/9}} .
$$
Indeed, with $x=\log_2 N$ there, the sample lengths in its §3 are of order $\sqrt x$, and $Y\le x(1+M/N)$. Thus $\log Y/\log J\le(2+o(1))(\log\log J)^{1/9}<B_*$ and $y=o(\sqrt x)$. Use the angular restricted comparison just proved. No other step depends on the fixed power in that theorem.
