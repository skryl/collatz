# The sharp length of a late block of Collatz parities

Let $T$ be the shortcut map, including $T0=0$, let $\omega_j(n)$ be the word of parities of $n,\ldots,T^{j-1}n$ and $Q_j(n)$ its count of ones. We continue through 1. Set $\alpha=\log_2 3$, $d=1-\alpha/2$. Write $\nu_s$ for the uniform law on binary words of length $s$, $\pi_j$ for the binomial law with parameters $j,1/2$, and $\Phi$ for the standard normal distribution function.

**Theorem 1.** Let $n$ be uniform on any interval of $V$ consecutive positive integers, $x=\log_2 V\to\infty$, and $K\to\infty$. If the nonnegative integer $s$ satisfies
$$
                \frac{s-(x-dK)}{\alpha\sqrt K/2}\longrightarrow z
                    \in[-\infty,+\infty],
$$
then, under the length conditions specified below, uniformly in the location of the interval
$$
 \begin{aligned}
 d_{\rm TV}(\mathcal L(\omega_s(T^K n)),\nu_s)&\longrightarrow\Phi(z),\\
 d_{\rm TV}(\mathcal L(Q_K(n),\omega_s(T^K n)),\pi_K\otimes\nu_s)
                 &\longrightarrow\Phi(z).
 \end{aligned} \tag{1}
$$
The first limit holds if $s-\frac12\log_2 x\to\infty$, and the second if just $s\to\infty$. Both upper bounds on the $\limsup$ hold without a length condition, so both limits hold without it at $z=-\infty$. If $(x-dK)/\sqrt K\to\infty$ then both limits hold at every $z$, since $z>-\infty$ already forces the required length.

The parity word may equivalently be replaced by $T^K n\bmod 2^s$, by the parity bijection. In particular, for $K=\lfloor\gamma x/d\rfloor$ with fixed $0<\gamma<1$, the threshold for the length is $(1-\gamma)x$, with a transition on the scale $\sqrt x$. The first assertion includes no auxiliary count or conditioning.

**Theorem 2.** In the setting of Theorem 1, fix $0<\delta<\min(1,\liminf dK/x)$ and a finite set of odd primes. Let $r\ge0$, and $m$ have all prime divisors in this set, with $2^r m\le V^\delta$. Both limits in (1) still hold on adding $(\omega_r(n),n\bmod m)$ to the tested data and comparing to the same observations from a fair binary stream and an independent uniform residue modulo $m$. In particular, when $s-\frac12\log_2 x\to\infty$, the lower-dimensional limit is
$$
 d_{\rm TV}\left(\mathcal L(\omega_r(n),n\bmod m,\omega_s(T^K n)),
       \nu_r\otimes{\rm Unif}(\mathbb Z/m)\otimes\nu_s\right)\to\Phi(z). \tag{2}
$$
For the higher-dimensional limit the count $Q_K$ in the comparison includes the number of ones of the first recorded word. One may thus test positions in two separated blocks with combined length arbitrarily close to the entire input precision $x$.

Theorem 1 requires only the elementary digit estimate of [the deadline paper](CollatzDeadline.md), §2. Theorem 2 adds [the initial residue theorem](CollatzTernaryResidue.md) and thus uses the Subspace Theorem.

## 1. A final interval with independent scale

Take the uniform real variable $U$ in an interval $I$ of length $2^x$ with nonnegative left endpoint. Here $x$ may be any large real and we use $n=\lfloor U\rfloor$. Take any integer $1\le R<K$ with $3R<x$. For an infinite fair bit stream write $P_i$ for the number of ones through $i$ steps and put
$$
            y_i=x-i+\alpha P_i,\qquad
            J=\min(K-R,\inf\{i:y_i<3R\}).
$$
The law of $(Q_K(n),T^K n)$ differs in total variation by $O(R^{-12})$ from
$$
      \left(P_J+Q_{K-J}(Y),T^{K-J} Y\right),\qquad
            Y=\lfloor3^{P_J}2^{-J}U'\rfloor,       \tag{3}
$$
with $U'$ an independent uniform real variable in $I$. There is no assertion that the first $J$ parities can be recorded as part of this approximation.

Here are details of the error. At every step the current ordinary sample is the floor of a uniform real on a scaled interval of length $2^y$. Suppose $y\ge 3L$ and at least $L+1$ steps remain. We may replace the first parity by a fair bit $b$ and the next state by an ordinary sample on the same interval scaled by $3^b/2$, at cost $O(L^{-13})$ in total variation for the joint law of the first parity, total count and final state. This is the one-bit comparison in the deadline paper (6)–(8), using the next $L$ bits. To recall the proof, expose the first parity and $L$ low bits of the quotient in whole periods, costing $O(2^{L+1-y})$. For fixed $b$, the two compared states before the $L$ steps have forms
$$
      3^b (2^L Z+i)+a,\qquad 3^b (2^L Z'+i')+a',
$$
where $a=T b$, and $a'$ is uniform modulo $3^b$ in the second sample. The low indices $i,i'$ in their own marginals are uniform modulo $2^L$ and independent of the quotient and offset. Each quotient has the law of the floor of a uniform real on the current real interval divided by $2^{L+1}$. Adjusting incomplete periods to get these laws costs $O(2^{L+1-y})$ regardless of the interval location.

Given an offset the next $L$ parities are fair. With $h$ ones and affine numerator $D$, the resulting state has form $3^{h+b}Z+c$, where $0\le c\le4\cdot3^{h+b}$ and
$$
                    2^L c\equiv D+3^h a\bmod 3^{h+b}
$$
and similarly for the primed sample. The laws of $(h,c\bmod3^{h+b})$ differ in TV by at most the digit bound $U(L,0)$ of the deadline paper when $b=1$, and are equal when $b=0$. Indeed averaging the shift erases just the highest digit when $b=1$. A maximal coupling and then a translation of the quotient by at most four make both final states identical at the cost of this digit bound plus $O(2^{L+1-y})$. The count also agrees. All subsequent states and counts follow by determinism. This comparison is uniform in the time left after the $L$ steps.

Apply this replacement successively, retaining previous fair bits only in the synthetic model. More precisely the $i$th comparison law uses $j=\min(i,J)$ fair bits with sum $P_j$, an ordinary sample on $3^{P_j}2^{-j}I$, and the actual remaining $K-j$ steps, with $P_j$ added to their count. Compare laws for $i$ and $i+1$ on $J>i$, by the preceding paragraph with
$$
                L=\min(\lfloor y_i/3\rfloor,K-i-1).
$$
The test includes just the desired total and final state. Summing over $i<K-R$, the terms $O((K-i-1)^{-13})$ cost $O(R^{-12})$, as do the expected terms $O(y_i^{-13})$ for $y_i\ge3R$. Indeed the expected number of visits of the fair scales to each unit interval is uniformly bounded. After its first visit, a return $j$ steps later requires displacement at least $-1$, with probability exponentially small in $j$ by Hoeffding's inequality. This proves (3).

## 2. Upper bound in the transition

Take $R\to\infty$ with $R=o(\min(\sqrt K,x))$. Draw the fair stream through time $K+s$. On
$$
                   J=K-R,\qquad y_J\ge s+2R,
$$
the entire first $R+s$ parities of $Y$ in (3) may be replaced by the next fair $R+s$ bits, with error $O(2^{-R})$ in TV by the binary period. Indeed the event is determined by the bits through $J$, and the defining interval has length $2^{y_J}$. This gives both desired comparison laws in (1) except for the failure probability and the error of (3).

Put $m_0=K-R$. The draw-up $y_{m_0}-\min_{i\le m_0}y_i$ is bounded in probability, uniformly in $K$, since sums of the reversed increments have negative drift and the union of their positive tail probabilities has an exponential bound. Consequently the failure probability is at most
$$
     \Pr\{y_{m_0}<s+4R\}+o(1)=\Phi(z)+o(1).                            \tag{4}
$$
Indeed $y_{m_0}=x-dK+dR+\alpha(P_{m_0}-m_0/2)$, so this follows from the central limit theorem, also at infinite $z$ by tightness.

## 3. Lower bounds

Assume $z>-\infty$, since otherwise nothing remains. In each of the two cases choose $R$ sufficiently slowly increasing that $R=o(s)$ and the previous restrictions hold. In the first case require also $R=o(s-\frac12\log_2 x)$. The following event in (3) has probability at least $\Phi(z)-o(1)$,
$$
                  \{J<m_0\}\ \cup\ \{J=m_0,\ y_{m_0}\le s-R\}.
                                                                    \tag{5}
$$
Indeed it contains $\{y_{m_0}\le s-R\}$. We exhibit a set of test values carrying this probability up to $o(1)$, but negligible for the comparison law.

When $J=m_0$ and $y_{m_0}\le s-R$, for each possible $P_{m_0}$ the state $Y$ belongs to an integer interval of at most $2^{y_{m_0}}+2$ elements. These sizes, before adding 2, form a geometric progression of ratio three as the count increases; and $y_{m_0}\ge3R-1$ since no earlier crossing occurred. Hence the total number of pairs $(P_{m_0},Y)$ in this case is $O(2^{s-R})$. Each pair determines all test data, in particular the ensuing word. Its full image has negligible uniform word mass, so also negligible mass in the product comparison.

When $J<m_0$, the scale $y_J$ lies in $[3R-1,3R)$, so $P_J$ is determined by $J$, as $\alpha>1$. For each $J$ there are $O(2^{3R})$ possible $Y$. Up to probability $o(1)$ the crossing time belongs to an interval of $O(R\sqrt x)$ integers around $(x-3R)/d$, provided also $R=o(\sqrt x)$ as we may assume. The binomial maximal inequality through $\lceil 2x/d\rceil$ proves this by bounding all centered counts by $R\sqrt x$. Thus the total number of test data from this case is $O(R\sqrt x\,2^{3R})$. For the word alone the reference mass is at most
$$
                         O(R\sqrt x\,2^{3R-s})=o(1)
$$
under its length condition. For the joint count and word we may assume $K\ge x/2$, since otherwise a crossing before $K$ is impossible. The binomial maximum atom is $O(K^{-1/2})$, so the reference mass is $O(R\,2^{3R-s})=o(1)$ as soon as $s\to\infty$. Together with (3) and (5) this proves Theorem 1.

## 4. An early block in the same test

Choose fixed $\gamma$ with $\delta<\gamma<\min(1,\liminf dK/x)$. Apply the initial residue theorem (10) at $\lceil\gamma x/d\rceil$ and continue deterministically to time $K$. Given a fresh first word $W$ with $p$ ones and an independent uniform residue, the remaining sample before $K-r$ steps has the ordinary law on $3^p2^{-r}I$. Its logarithmic length is at least $(1-\delta)x$. Apply (3) conditionally with this interval and the same $R$. This is equivalent to using one fair stream beginning with $W$ and continuing to the index $J$ of §1, since all scales before $r$ are at least $x-r>3R$ and $K-R>r$ for large $V$. The scaled intervals are exactly those of (3), since the two dilations multiply. Thus (4) gives the upper bound for the larger joint test, with the correct count and the early word retained. The lower bounds follow by projection to Theorem 1.

In particular one can take $K=x/d+\lambda\alpha\sqrt{x}/(2d^{3/2})+o(\sqrt x)$ for any real $\lambda$. For $s\to\infty$, $s=o(\sqrt x)$, the joint distance with the count tends exactly to $\Phi(\lambda)$, uniformly over the location of the interval, and also for the word alone if $s-\frac12\log_2x\to\infty$. No hypothesis on the fate of any fixed orbit enters this conclusion.
