# Angular errors outside sets of arbitrarily small power

Use [Rotation samples](CollatzRotationSamples.md), RS, [Any logarithmic width](CollatzAnyLog.md), AL, and [High-pass concentration](CollatzHighpass.md), HP. We take $T(2n)=n,T(2n+1)=3n+2$, $\alpha=\log_2 3$, $d=1-\alpha/2$ and any invariant label $0\le f\le1$ on positive integers. Use $g_y,V_y$ as in HP for a sample length $J$.

**Theorem 1.** For any fixed $A,C>0$ there is $B=B(A)>0$ such that, uniformly at real heights $y\ge B\log_2 J$,
$$
  \left|V_y(s)-\tfrac12 V_{y-1}(s)-\tfrac12 V_{y-1+\alpha}(s)\right|
                      \ll_{A,C}(\log J)^{-C}                       \tag{1}
$$
outside a set of angles of normalized measure $O_A(J^{-A})$. Logs without subscripts are natural.

The input from RS is applied to **differences of points in a proposed exceptional set**. The resulting second moment gives a cancellation test with completely arbitrary intercepts at the sampled slopes. We pass to a subinterval with enough of those points to make the test useful through the last required Collatz height.

## 1. A populated interval

Fix $A>0$, take $B=16(A+1)$, and write $J\to\infty$. Use RS (1) for $\alpha$ at exponent $10B$ with saving $O(J^{-\delta})$, where $\delta>0$ is fixed. Fix $0<\rho<\min(10^{-4},\delta/(10^5B))$. All constants may depend on these choices. Consider any measurable set $E$ of relative length at least $J^{-A}$ inside an interval of length $J^B$.

There exists a subinterval, translated now to $[0,H]$, $J^{B/2}\le H\le J^B$, such that the normalized Lebesgue law $\mu$ of its portion of $E$ satisfies
$$
 \|\mu\|_\infty\le J^A/H,\qquad
 \sup_v\mu\{|u-v|\le H^{1-\rho/4}\}\le H^{-\rho/8},                \tag{2}
$$
where the first norm is that of the density. Indeed if the second bound fails, pass to the offending interval intersected with the current one, lengthened within it to length $H'=2H^{1-\rho/4}$. Its relative density increases by more than $H^{\rho/8}/2\ge (H/H')^{1/3}$ at large $J$. This procedure cannot reach length below $J^{B/2}$, since the relative density would exceed one. The first bound persists by monotonicity. Let $\nu$ denote the law of $u+z$, with $u\sim\mu$ and independent $z$ uniform on $[0,H^{\rho/100}]$. It satisfies the same bounds (2).

## 2. Tests of the translated samples

Let $0\le j<J$ and
$$
              \beta_j=c_j 2^{\{s_0+j\alpha\}},
$$
where each $c_j$ belongs to a given fixed finite set of positive constants. All estimates are uniform in the choices, the phase $s_0$ and arbitrary real intercepts. Write $e(v)=\exp(2\pi i v)$. For either law $\omega=\mu,\nu$,
$$
 \frac1J\sum_{j<J}\left|\mathbb E_\omega e(\xi \beta_j u)\right|
    \ll \begin{cases}
      H^{-\rho/16},&H^{-1+\rho/3}\le|\xi|\le H^5,\\
      H^{-200\rho},&H^{-.1}\le|\xi|\le H^5 .
      \end{cases}                                                  \tag{3}
$$

For the proof square by Cauchy–Schwarz, and for each fixed value $c$ of $c_j$ extend the **squared** average to the full list with that choice in every position. The resulting expression is the integral over two independent samples $u,v$ of the average of
$$
                      e(\xi c(u-v)2^{\{s_0+j\alpha\}}).
$$
By RS (1) and integration by parts this average is
$O(J^{-\delta}+\min(1,|\xi(u-v)|^{-1}))$. For the first range split at $|u-v|=H^{1-\rho/4}$. Use (2) inside and sum dyadic bands outside. For $R\ge H^{1-\rho/4}$,
$$
      \Pr\{|u-v|\le 2R\}\ll R H^{-1+\rho/4}H^{-\rho/8}.
$$
Hence the outer contribution is $O(H^{-\rho/8-\rho/12}\log H)$. For the second range split at $|u-v|=H^{1/2}$ and use the first bound of (2), with $J^A\le H^{1/8}$. This proves (3).

We use two rounded consequences. Let $x_j$ be arbitrary real numbers.
For $H^{-1+\rho/2}\le\lambda\le H^2$, $b=\lfloor\rho\log_2 H/100\rfloor$, and any residues $r_j$,
$$
 \frac1J\sum_{j<J}
      \Pr_\omega\{\lfloor x_j+\lambda\beta_j u\rfloor
                              \equiv r_j\bmod 2^b\}\ll 2^{-b}.     \tag{4}
$$
Indeed before flooring this is an interval test of length $2^{-b}$ modulo one after division by $2^b$. Apply Erdős–Turán with cutoff $H$ in each sample and sum the bounds via (3), since $\lambda/2^b\ge H^{-1+\rho/3}$.

Also, uniformly over $\xi\in\mathbb R$,
$$
  \frac1J\sum_{j<J}
    \left|(\mathbb E_\mu-\mathbb E_\nu)
        e(\xi\lfloor x_j+\beta_j u\rfloor)\right|\ll H^{-40\rho}.    \tag{5}
$$
Reduce $\xi$ to $[-1/2,1/2]$. For $|\xi|<H^{-.1}$ use the defining shift coupling to bound the summands by $O(H^{-.1+\rho/100})$. Otherwise apply the Fejér approximation in RS §2 with order $\lfloor H\rfloor$. Its coefficient sum is $O(\log H)$ and its approximation error off the $2H^{-1/2}$ neighborhood of the jumps is $O(H^{-1/2})$. The average mass near the jumps under each law is $O(H^{-100\rho})$ by Erdős–Turán with cutoff $H$ and the second line of (3) applied to integer frequencies. Each shifted frequency $\xi+l$, $|l|\le H$, satisfies that same line. Sum by the coefficient bound to get (5).

## 3. Transferring the actual labels

For arbitrary $x_j\ge 2$ we have, for some constant $c_A>0$,
$$
    J^{-1}\sum_{j<J}
     |(\mathbb E_\mu-\mathbb E_\nu)
               f(\lfloor x_j+\beta_j u\rfloor)|\ll H^{-c_A}.       \tag{6}
$$
We verify this adaptation of AL. Use its notation at binary length $L=\log_2 H$, $T_0=\lfloor(1-\rho)L/d\rfloor$. Work under either product law with $j$ uniform and $u$ independent, writing $N=\lfloor x_j+\beta_j u\rfloor$. We do not require the intercepts to be comparable to $H$.

Use AL §2 with (4) in place of AL (4). For clarity, at date $i$ and odd count $p$, put $\lambda=3^p2^{-i}$. At a slope record,
$$
          |T^iN-\lfloor\lambda x_j+\lambda\beta_j u\rfloor|
                      \le i/2+2,\qquad\lambda\le1.
$$
Thus the estimate AL (5) follows by summing (4) over $O(1+L)$ counts and $O(1+L)$ possible integer offsets, whenever $\lambda H\ge H^{\rho/2}$. AL (6)–(8) then apply verbatim by the binomial estimate at records and the last-record argument. In particular except for an event of probability $O(H^{-c_1})$ with some fixed $c_1>0$, all $t\le T_0$ satisfy
$$
      |-\log_2\lambda_t-dt|\le\rho L/4,\qquad
        \lambda_t=3^{P_t(N)}2^{-t}.
$$
On this good event the unnormalized expectation of
$W_t=1+(T^t N-\lambda_t N)+\lambda_t$ is $O((1+L)^6)$. On a band $R\le W_t<2R$ the actual state differs from
$\lfloor\lambda_t x_j+\lambda_t\beta_j u\rfloor$ by $O(R)$. The number of bands is $O(1+L)$ independently of the intercept, by the affine update. Therefore AL (9) follows from (4) and the very same dyadic Cauchy–Schwarz estimate on these product laws. This controls every nonnegative periodic error mask with period $2^b$ by $(1+L)^6$ times its normalized period $L^2$ norm, on the good event.

Apart from probability $O(H^{-c_2})$ for some $c_2>0$, the state at $T_0$ belongs to an interval of length $2^{\lceil2\rho L\rceil+2}$ starting at $\lfloor\lambda_{T_0}x_j\rfloor-2$, by the slope estimate and the first moment of $W_{T_0}$. Thus we can replace the exact terminal label by one periodic with this common period, separately for each pair of index $j$ and terminal count.
The possible exception is paid only in the actual expectation. Invariance gives the label of the original input by the terminal label.

Now apply AL §3 with $\zeta=20\rho$ and with the above constants in (10) there. Its telescope applies to these varying tests because the error masks of [Sparse tails](CollatzSparseTail.md) §6 are independent of the final test. It gives in each product law a mean absolute error $O(H^{-c_3})$ for some fixed $c_3>0$. All resulting trigonometric polynomials in $N$ share one frequency list of size at most $H^{3\rho}$, since the input list is common and the branch sets do not depend on the terminal coefficients. Individual coefficients have modulus at most $H^\rho$ by the uniform supremum bound. Thus (5) controls the average absolute difference of their expectations by $O(H^{-36\rho})$. This proves (6).

## 4. Consequence for the local residual

Write $\mathcal F(v)=f(\lfloor v\rfloor)$ on $v\ge1$ and
$$
                 D(v)=\mathcal F(v)
                        -\tfrac12\mathcal F(v/2)
                        -\tfrac12\mathcal F(3v/2).
$$
On any interval of length $J^B$, fix positive slopes $\beta_j$ as in §2 and affine arguments $x_j+\beta_j u$ remaining at least four. On this interval the relative measure of
$$
          \left|J^{-1}\sum_j D(x_j+\beta_j u)\right|
                                 > C_{A,C}(\log J)^{-C}           \tag{7}
$$
is at most $2J^{-A}$ for a sufficiently large constant $C_{A,C}$. Indeed otherwise take a set $E$ of relative measure at least $J^{-A}$ on which the same sign of the average exceeds the threshold. Use §1, absorbing the translation into each intercept. Then (6) for the three dilations of the arguments compares its conditional mean to the one smoothed by the shift $z$. But for every fixed $u$ and every $j$, the average of $D$ under this shift is $O_{A,C}((\log J)^{-C})$ by HP (2), since
the translated average has length $\beta_j H^{\rho/100}$. This contradicts the threshold, proving (7).

Return to the angular variable $s$ at height $y$. Put $Y=2^y$. We can enlarge the theorem's constant $B(A)$ to $B+A+3$ with $B$ as fixed for the proof. On $v=Y2^s\in[Y,2Y)$ split into intervals on which every
$$
              2^{y+\{s+j\alpha\}}=\beta_j v
$$
uses a constant multiplier, with $c_j$ either $1$ or $1/2$ and $s_0=0$. There are at most $J+1$ pieces. Fill each with intervals of length $J^B$, losing relative measure $O(J^{B+1}/Y)=O(J^{-A})$. Apply (7) on the intervals and use the bounded change of density $ds=dv/(v\log 2)$. This proves (1).

## 5. Low and intermediate angular heights

For any fixed $A>0$ there is a constant $b_A>0$ such that uniformly
for $b_A\log_2 J\le y\le100J$,
$$
        \Pr_s\{|V_y(s)-h|>\epsilon\}\ll_{A,\epsilon} J^{-A}         \tag{8}
$$
for every fixed $\epsilon>0$, where $h$ is the natural mean. To see this, fix $B_0$ so large that the exponential exceptional bound in [Angular concentration](CollatzAngularConcentration.md) (10) is $O(J^{-2A-5})$ above $(\log J)^{B_0}$. Take $b_A=B(2A+5)$ in (1).

At heights between $b_A\log_2 J$ and $(\log J)^{B_0}$ iterate (1), with $C=B_0+2$ and exceptional exponent $2A+5$, until first dropping below $b_A\log_2 J$. The walk has independent increments $-1,-1+\alpha$ with equal probabilities. The expected number of steps is $O((\log J)^{B_0})$ by its negative drift and bounded overshoot.
At every preterminal height, split the error into a term of supremum $O((\log J)^{-C})$ and one of $L^1$ norm $O(J^{-2A-5})$. Truncating the walk and passing to the limit gives a total error of supremum $o(1)$ plus $L^1$ norm $O(J^{-2A-4})$. At the terminal heights between $b_A\log_2 J-1$ and $b_A\log_2 J$, AL (2) gives $V_y=h+o(1)$ uniformly in the angle. Indeed the continuous angular average of the label at this height tends to $h$ by the natural mean and a step approximation to the angular weight. All estimates on errors are uniform in the label for given $A$, except that the natural mean convergence can simply be used for the fixed label.

Above $(\log J)^{B_0}$ iterate AC (10) to the first height below that cutoff. This uses the centered functions and the endpoint height is still at least one third of the cutoff. Along each path there are $O(\log J)$ levels and their total supremum errors tend to zero by geometric summation, while their $L^1$ errors sum to $O(J^{-2A-4})$. Both forms of error are preserved by averaging, giving (8) by Markov's inequality. The uncentered and centered formulations agree up to $o(1)$ by convergence of the angular means.

In fact (8) holds with **any fixed** $C_0>100$ replacing $100$. The only change is in AC. In its §§2–3 take chunks of lengths between $\eta_0 y$ and $3\eta_0 y$ with fixed $0<\eta_0<1/(10C_0)$. These still exist when $J\ge y/C_0$. Their tested periods still fit because only the upper bound for chunk lengths entered there. The number of separated groups within each family and the sizes of the residue families in AC §3.2 remain comparable to $y^\eta$, with constants allowed to depend on $\eta_0$. Thus every strict power margin in AC holds, in particular its (10) for $J\ge y/C_0$ with adjusted constants. This proves the extension.

## 6. Every inverse logarithmic power for polynomial windows

Take $f$ to be the indicator of reaching one, so $h>0$ by [Natural density](CollatzNaturalDensity.md). In the notation of [Replicas](CollatzReplicas.md), for every fixed $\lambda>0$ and $A>0$ we have
$$
            M_X(\lfloor X^\lambda\rfloor)\ll_{\lambda,A}
                                  (\log X)^{-A}.                   \tag{9}
$$
The conclusion also holds for any fixed binary invariant label of positive mean. We give the details to keep control of the exceptional probability in passing from real angles to actual integer probes.

First, for any fixed $C_0$ and $0<\epsilon<1$, if $y/C_0\le J\le C_0 y$ and $w_j=\lfloor 2^{y+\{s+j\alpha\}}\rfloor$, then outside angular measure $O(e^{-c y})$ there are fewer than $\epsilon J$ indices $j$ for which any of $w_j+3,\ldots,w_j+8$ differs in label from $w_j$. Indeed choose a sufficiently large fixed $k=k(\epsilon)$ that failure of counted merger by $k$ steps with any of these six translates costs less than $\epsilon/10$ on uniform low $k$ bits, by [Fair pairs](CollatzFairPairProof.md) (3). The failure test is determined by those bits. Use the same chunks as above, translating the angle for each chunk so its first index is zero. There are boundedly many chunks. For a chunk split the angle into the $O(y)$ pieces with fixed $p_j=\lfloor s+j\alpha\rfloor$. On each piece the inputs before flooring are $3^j2^{-p_j}v$ with $v=2^{y+s}$. Cover by complete real periods of length $2^{k+\max p_j}$, including at most two extra at the ends. This period is at most $2^{y/2}$ for large $y$.

Within a full period and a fixed class of indices modulo $2k$, reveal first the fractional part and then binary digits of the integer part in increasing order. On revealing through $p_j$ bits the next $k$ digits are uniform, so the $k$ low bits of $w_j$ are uniform by odd stride. All preceding failure tests in this class are already determined because $p_j-p_{j-2k}\ge k$. The binomial tail therefore gives probability $O(e^{-c y})$ of at least fraction $\epsilon$ failures in that class. The number of classes is fixed. The angular density in $v$ is $O(2^{-y})$, so summing the covered lengths over the pieces and then the boundedly many chunks proves the claim.

For (9) decrease $\lambda$ if necessary to be below $1/10$. On the integer octave $[2^x,2^{x+1})$ take $D=2^{\lfloor\lambda x\rfloor}$, $y=x-\lfloor\lambda x\rfloor+6$, and $J=\lfloor\lambda x/100\rfloor$. For real $v=2^{x+s}$ set $n=\lfloor v\rfloor$. The angular samples have the form
$$
        w_j=\lfloor u_j\rfloor,\qquad
        u_j=3^j 2^{-t_j} v,\qquad
        t_j=\lfloor x-y+s+j\alpha\rfloor .
$$
By (8) and the preceding claim, outside angular measure $O_A(x^{-A})$ there is some $0\le j<J$ such that $w_j$ and all six chosen translates have label one, by taking $\epsilon<h/4$. Select among the translates an odd $w$ prime to three. By [Inverse errors](CollatzInverseError.md), Theorem 1, there is an integer $n'$ with $T^{t_j}n'=w$ and
$$
               n'=2^{t_j}3^{-j}(w-\Delta),
                              \qquad 0\le\Delta<1.
$$
Indeed $t_j\ge \lfloor\lambda x\rfloor-6$ exceeds the uniform inverse bit cost throughout this list by the asymptotic there, handling bounded $j$ separately. Now $w-\Delta>u_j$, while $w-u_j\le8$ and $v/u_j\le D/32$. Thus $n<n'\le v+D/4<n+D$ for large $x$. Invariance gives a successful start in the window from $n$.

The change from uniform angle to uniform real $v$ on the octave costs a bounded factor in exceptional probability and gives exactly uniform integers after flooring. For anchors through $X$ sum this bound on whole dyadic octaves beginning above $\sqrt X/2$, allowing one extra octave to cover the upper endpoint. Their widths $D$ are no larger than $\lfloor X^\lambda\rfloor$. The omitted lower anchors cost $O(X^{-1/2})$. This proves (9).

The [quantitative version](CollatzOutlierRate.md) also permits the exponent to grow. The [coverage criterion](CollatzCoverageRate.md) remains open.
