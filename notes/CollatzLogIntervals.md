# Visiting density and Gaussian clocks in every interval

We use [Any logarithmic width](CollatzAnyLog.md), AL, and its input [Rotation samples](CollatzRotationSamples.md), RS. The local recursion uses just [Finite deadlines](CollatzDeadline.md), FD §2. No fixed-target passage-time estimate is needed. The resulting exponents of the logarithm are arbitrary fixed constants. The proof is a paper argument.

Let $T$ be the shortcut map and $C$ the ordinary map. Put $\alpha=\log_2 3$, $d=1-\alpha/2$. Unmarked logs are natural. For a positive integer $v$, let $I_v$ denote the positive integers visiting $v$ under one specified map, and $h_v$ their natural density. Use the following clocks for the first visit.

| map and clock | center $c$ | deviation $\sigma$ |
| --- | --- | --- |
| ordinary time for $C$ | $3/(2d)$ | $(1+\alpha)/(2d^{3/2})$ |
| shortcut time for $T$ | $1/d$ | $\alpha/(2d^{3/2})$ |
| odd inputs before first visit under $T$ | $1/(2d)$ | $1/(2d^{3/2})$ |

The density uses the chosen map, since an ordinary visit can be skipped in a shortcut step. These constants and the corresponding limits on initial intervals are from [Gaussian clocks](CollatzGaussianClocks.md).

**Theorem 1.** Take positive integers $M\ge N\to\infty$ with
$$
          1\le M/N \le (\log N)^B                                    \tag{1}
$$
for any fixed $B>0$. In $[M,M+N)$ the visiting fraction tends to $h_v$ for every fixed target $v$. More precisely, for each clock $\tau$ in the table and deadline
$$
           k=c\log_2 M+(z+o(1))\sigma\sqrt{\log_2 M},
$$
the fraction with $\tau\le k$ tends to $h_v\Phi(z)$, where $\Phi$ is the standard normal distribution function.

This includes both infinite limits of the normalized deadline. Each assertion also holds for the fraction of anchors whose entire following block of $D$ consecutive starts lies in the interval and shares one finite value of the clock satisfying the same condition, if $\log D=o(\sqrt{\log N})$. For $v=1$ the limiting mass $h=h_1$ is strictly positive. Thus the theorem gives the full natural visiting density, without assuming that it is one. Condition (1) includes $(X,X+X/(\log X)^A]$ for every fixed $A>0$, by taking $B>A$.

**Theorem 2.** Under (1) let $f:\mathbb N_{>0}\to[0,1]$ satisfy $f(n)=f(Tn)$ above a fixed threshold. Its average on $[M,M+N)$ tends to its natural mean, uniformly in $f$ for that threshold.

## 1. A recurrence stopped at a logarithmic rank

Put $x=\log_2 N$, $R=\log_2 x$, $D_*=x-R$, $\theta=M/N$. Let $U$ be uniform on $[\theta,\theta+1)$. For any real $b$ the sample at rank $b$ is $\lfloor2^b U\rfloor$. At rank $x$ this is exactly the given integer interval. For a fair bit stream let $P_t$ be its first $t$ count of ones and set
$$
                L_t=t-\alpha P_t,\qquad
      H=\min\{t:L_t>D_*\},\qquad q=P_H .
$$
Thus $b_*=x-L_H\in[R-1,R)$. Take $U$ independent of the stream.

We claim that, to error $O(R^{-12})$ in total variation, the visiting clock on the original interval is given by
$$
        aH+bq+\tau(\lfloor 2^{b_*}U\rfloor),                        \tag{2}
$$
where $(a,b)$ are $(1,1),(1,0),(0,1)$ respectively in the table. Use $\infty$ on failure.

For Theorem 2 the average is, to the same absolute error, $\mathbb E f(\lfloor2^{b_*}U\rfloor)$.

In fact at any current rank $r\ge R$ we can replace the clock by the cost $a+bp$ of one fair bit $p$ and the clock on a fresh sample at rank $r-1+\alpha p$, at cost $O(r^{-13})$. Use FD (7)–(8) with prefix length one, $l=\lfloor r/4\rfloor$, progression parameter one, and the translated interval $[\theta,\theta+1)$. To spell out the application, expose the first residue at cost $O(2^{-r})$. The new state is then $3^p\lfloor2^{r-1}U\rfloor+T(p)$ in law, with a fresh $U$. At the proposed new rank the same expression uses an independent uniform residue modulo $3^p$ in place of $T(p)$, to the same boundary precision. Expose $l$ further bits of the quotient in both samples at cost $O(2^{l+1-r})$. The $l$-step word is fair in each case by odd stride. With $s$ ones and affine numerator $Z$, the endpoint is
$$
           3^{p+s}\lfloor 2^{r-1-l}U\rfloor+c',
     \qquad 2^l c'\equiv Z+3^s T(p)\pmod {3^{p+s}},
$$
or uses the corresponding replacement residue, with $U$ again fresh and $0\le c'\le4\cdot3^{p+s}$. The joint law of $s,c'\bmod 3^{p+s}$ differs by $O(l^{-13})$ by FD (6), since at most digit $s$ needs averaging. On matching these data translate the last quotient by at most four, at cost $O(2^{l+1-r})$. Thus the further counts and endpoints can be matched.

All paths stay above the fixed threshold through the comparison, since their initial magnitudes are at least $2^{r-1}-2^{l+1}$ at the start of the further steps, even after the quotient rounding. This includes intermediate ordinary states. Consequently these extra $l$ steps only justify the one-bit recurrence and impose no additional net cost. The same reasoning works for invariant labels without a clock.

For the iteration, the expected number of visits of $x-L_t$ to any fixed unit interval is absolutely bounded. After its first visit, being there again $j$ steps later requires $L_j\le1$ for a fresh stream, at exponentially small probability in $j$ by positive drift. Therefore the sum of expected errors for $t<H$ is $O(\sum_{j\ge\lfloor R\rfloor} j^{-13})=O(R^{-12})$. Apply the recurrence up to a finite cap on $H$ then let the cap increase, using $H<\infty$ almost surely. This proves (2).

## 2. The angle in the stopped stream

Write
$$
     w_q=\{D_*+\alpha q\},\quad
     t_q=\lfloor D_*+\alpha q\rfloor+1,\qquad
     Z_q=\frac{q-D_*/(2d)}{\sqrt{D_*}/(2d^{3/2})}.
$$
The overshoot is in $(0,1]$. Thus $H=t_q$ and $b_*=R-1+w_q$ on $P_H=q$. Also $Z_{P_H}$ converges to the standard normal law. Indeed with $n=\lfloor D_*/d+z\alpha\sqrt{D_*}/(2d^{3/2})\rfloor$, the difference $\max_{t\le n}L_t-L_n$ is tight by reversing the increments and summing the same drift bound as above. The binomial central limit theorem at $n$ therefore gives $\Pr(H\le n)\to\Phi(z)$. Use $H=D_*+\alpha q+O(1)$ to obtain the assertion about $q$.

For any fixed $A>0$ and integer $K>0$, uniformly in $|Z_q|\le A$, one has
$$
 \Pr(P_H=q)=
   \frac{2\sqrt d}{\sqrt{D_*}}\,
       \phi(Z_q)\big[W_K(w_q)+O(e^{-c'K})+o_{A,K}(1)\big],           \tag{3}
$$
where $\phi$ is the standard normal density and
$$
     W_K(w)=\Pr\{L_l\ge 1-w \text{ for }1\le l\le K\}
$$
for a fresh stream. In particular $W_K$ is a fixed step function between zero and one.

Indeed conditional on $P_{t_q}=q$ we require every nonempty suffix of the $t_q$ steps to have depth at least $1-w_q$, to exclude crossings at all earlier dates. For suffix lengths $l>K$ a violation has total probability $O(e^{-c'K})$. This follows by Hoeffding for sampling without replacement since $q/t_q\to1/2$ uniformly in this range. For fixed $K$ the law of the last $K$ bits approaches the fair product uniformly. Finally Stirling gives
$$
      2^{-t_q}\binom{t_q}q
          =\frac{2\sqrt d}{\sqrt{D_*}}\,\phi(Z_q)(1+o_A(1)),
$$
using $(2q-t_q)/\sqrt{t_q}=Z_q+o_A(1)$. This proves (3).

## 3. Local tests along the angles

For $u\in[\theta,\theta+1)$ put $Y=2^{R-1}u$ and $y=\log_2Y$. We have $x/2\le Y\le x^{B+2}$ for large $x$. Consider any consecutive integer range of $q$ corresponding to a fixed positive-length interval of $Z_q$ inside $[-A,A]$, having length $J\asymp\sqrt x$. Then $Y\le J^{2B+6}$ eventually.

Recall AL (2) for $n_q=\lfloor Y2^{w_q}\rfloor$, versus $n(w)=\lfloor Y2^w\rfloor$ with $w$ uniform on $[0,1)$. The comparison, including for visiting labels and first-arrival times, still holds with both expectations multiplied inside by $\mathbf1_{I}$ of the corresponding angle for any fixed subinterval $I$, without renormalizing. In fact RS (2) allows this restriction in AL (3). The estimates of nonnegative errors in AL §§2–3 and of exceptional events may simply drop the restriction. The final Fourier comparison is the only remaining test requiring it. For targets or label thresholds larger than one, AL (7) keeps states above every fixed bound throughout the comparison, and matching endpoints and counts therefore still suffices. This works uniformly over bounded tests of the terminal data.

Under the reference law the expectation of any such visiting indicator times $\mathbf1_I$ is $h_v |I|+o(1)$. This follows from natural density by step approximation to the weight $1/(t\log 2)$ on $1\le t\le2$ for $t=2^w$. The same comparison holds for the event that the visiting clock is finite and at most $C y$, for any fixed $C>c$ in the table, since by Gaussian clocks the fraction of eventual but later visits up to $2Y$ tends to zero. For invariant labels the estimate is likewise the natural mean times $|I|$, uniformly in the label by [the uniform mean theorem](../formal/Collatz/MeanLimit.lean).

Consequently, for each of the three terminal tests $g$ (visiting, visiting by $C y$, or invariant label), with limiting mean $h_g$ as above,
$$
      \frac1J\sum_{q} W_K(w_q) [g(n_q)-h_g]=o(1).                  \tag{4}
$$
Here use the finitely many steps of $W_K$ and the same statement for the constant-one label. All estimates hold uniformly in $u$ and in the initial rotation phase.

## 4. Conclusion

Weight (4) by the Gaussian term in (3), first approximating $\phi$ uniformly on $[-A,A]$ by a fixed step function. Integrating in $u$ gives, for each fixed interval $I'\subset[-A,A]$,
$$
  \mathbb E\big[\mathbf1_{\{Z_{P_H}\in I'\}}
      (g(\lfloor2^{b_*}U\rfloor)-h_g)\big]=o(1).                  \tag{5}
$$
For the bounded-time test $y$ in $g$ uses $u=U$. Indeed the contribution of the error in (3) is $O_A(e^{-c'K})+o_{A,K}(1)$ by the number of central indices, so send the mesh to zero and then $K$ to infinity. The normalization requires no estimate on the mean of $W_K$ since (4) compares with a constant on the same weights.

By tightness we may remove the central truncation with vanishing additional error as $A\to\infty$. This proves Theorem 2 and the mass assertion of Theorem 1. By the two visiting tests, the probability that the terminal clock in (2) is finite but larger than $C y$ tends to zero. Uniformly $y=O_B(\log x)=o(\sqrt x)$. Also
$$
       aH+bq=c D_*+\sigma\sqrt{D_*}\, Z_q+O(1),
              \qquad \log_2 M=D_*+O_B(\log x).
$$
Thus the central limit law for $Z_{P_H}$ and (5), followed by a squeeze at the deadline, give Theorem 1 for singleton starts. Tightness on the finite visiting mass gives the two infinite thresholds.

For the block statement discard the last $D-1=o(N)$ anchors. By [counted block fusion](CollatzBlockFusion.md), outside a fraction
$$
               O\left(\frac{1+\log D}{\sqrt x}
                              +\frac{2^{\lfloor x/2\rfloor}}N\right)=o(1)
$$
all $D$ starts fuse at equal shortcut counts and equal odd counts through $\lfloor x/2\rfloor$ steps. Here counted fusion is a condition on those low bits and the second term allows incomplete periods. All states before then exceed the fixed target, including intermediate ordinary states. Consequently the entire block shares its visiting status and its first-hit clock. This proves the final assertion.

The block result extends [the earlier local clock argument](CollatzLocalClock.md) to arbitrary fixed $B$. It does not decide whether $h=1$.
