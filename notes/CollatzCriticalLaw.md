# A conditional law for critical Collatz block fusion

Let $T(x)=x/2$ for even $x$ and $T(x)=(3x+1)/2$ for odd $x$. Start the $D$ paths at $n,\ldots,n+D-1$ with a uniform 2-adic anchor. Write $q_i(t)$ for the number of odd inputs to path $i$ in its first $t$ steps and put
$$
 G_t=\max_i q_i(t)-\min_i q_i(t).
$$
The balanced fusion time $T_D$ is the first $t$ when all values and all counts agree. This agreement persists. Write $\mathcal F_t$ for the anchor modulo $2^t$. The class and count events through time $t$ are determined on these cylinders, so the conclusions give proportions over ordinary integer residues. Logs without a subscript are natural.

## 1. The law

Fix $A>0$. Uniformly for $2\le D\le\exp(A\sqrt N)$, take
$$
 r=\max(N^{1/4},\log D),\qquad M=\lceil44r\rceil,\qquad a=\log_2D.
$$
For every $M$-bit prefix on which each path's slope $3^{q_i(t)}/2^t$ has reached $1/D$ or less by $M$,
$$
 \Pr(T_D\le N\mid\mathcal F_M)
       =\operatorname{erfc}(G_M/\sqrt N)+o_A(1).                 \tag{1}
$$
Here $\operatorname{erfc}(x)=2\Phi(-\sqrt2\,x)$ and $\Phi$ is the standard normal distribution function. The error tends to zero uniformly on those prefixes. Their total probability tends to one. In particular
$$
 \Pr(T_D\le N)=\mathbb E\,\operatorname{erfc}(G_M/\sqrt N)+o_A(1).
                                                                    \tag{2}
$$
Only the first $O_A(\sqrt N)$ bits enter the statistic on the right. If $a/\sqrt N\to b$ for a finite $b\ge0$, then
$$
 \operatorname{erfc}(\Gamma b)
 \ \le\ \liminf\Pr(T_D\le N)
 \ \le\ \limsup\Pr(T_D\le N)\ \le\ \operatorname{erfc}(b).       \tag{3}
$$
Here $\Gamma=3.65146\ldots$ is defined in Section 5. The upper bound in (3) is also Weaver's deterministic lower comparison for the complementary tail in [paper 124](https://rstation.ai/problems/collatz/papers/124). The subsequent [early count range theorem](CollatzEarlyRange.md) identifies this limit as $\operatorname{erfc}(\Gamma_0 b)$, where $\Gamma_0=d/(\kappa-\alpha)$. It also specializes the estimates below for larger and smaller blocks.

For larger blocks with $a/\sqrt N\to\infty$ and $a/N\to0$, Section 6 proves a logarithmic counterpart,
$$
  \log\Pr(T_D\le N)=\log\mathbb E\exp(-G_M^2/N)+o(a^2/N).
$$

For $D\to\infty$ and $a=o(\sqrt N)$, the appendix shows the late probability is asymptotic to $2\mathbb E G_{\lceil44\log D\rceil}/\sqrt{\pi N}$, uniformly along such sequences.

The argument uses the first slope crossing in [Weaver, paper 124, equations (7)–(10)](https://rstation.ai/problems/collatz/papers/124), the ordered representatives in [Jivatmanx, pages 2–4](https://github.com/Jivatmanx/open-math-agents/blob/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf), and the pauses in [the companion fusion note](CollatzFusionProbability.md). Unless otherwise indicated, the numbered results cited below refer to David Leen, [*Exact rates in Collatz synchronization*, October 2026](https://doi.org/10.5281/zenodo.23268751), especially Theorem 3.9 on p. 13. This is a written deduction using those research inputs. It concerns common endpoints at a finite time and does not establish arrival at 1.

## 2. Reducing an arbitrary good prefix

Given $\mathcal F_t$, each endpoint has the form $3^{q_i(t)}Z+b_i$ for the same fresh uniform binary suffix $Z$ and a fixed integer $b_i$. This follows by induction using the two shortcut branches. A single prefix-selected path's future parity bits are independent fair bits. Two current paths with the same count agree in value exactly when their constant terms agree. Keep one representative for each class defined by value and count.

At its first crossing $j$ a path has slope $\lambda_j\in(1/(2D),1/D]$, determining at most one count for this $j$. With $e_l$ the path's $l$th odd indicator, its endpoint is
$$
 \lambda_j(n+i)+\frac12\sum_{l=1}^j e_l\lambda_j/\lambda_l.
$$
The sum with its factor lies in $[0,j/2]$ by the record minimum. Evaluating on an integer lift, the endpoints at this $j$ span length at most $1+j/2$. Thus there are $O(j+1)$ classes at their crossing and at most $O(M^2)\le N^3$ classes at $M$ on each prefix of (1).

For a pair in increasing count order write the endpoints as $x,3^k x+c$ with count gap $k\ge0$. The integer $c$ is fixed by the prefix. Set $U=|c|/3^k$. Proposition 2.1 gives
$$
 \mathbb E(\sqrt{U'}\mid\mathcal F_t)\le\chi\sqrt U+1,\qquad
 \chi=(\sqrt{1/2}+\sqrt{3/2})/2<0.97.
$$
Indeed the two next normalized magnitudes are bounded by $U/2+1/2$ and $3U/2+1/2$ in some order, including a possible reorientation at level zero. Hence $U_M+1\le(3/2)^M(D+1)$. Retain the $M$-time representatives for tracking. After another $10M$ fair steps every tracked pair has bounded conditional expected $\sqrt U$ given the $M$-prefix, since $\chi^{10M}(3/2)^{M/2}\sqrt{D+1}=O(1)$. This remains true at every later deterministic time. A union bound over at most $N^6$ pairs and $N+1$ times bounds the probability of any $U>N^{30}$ from $11M$ through $N$ by $O(N^{-8})$.

Take eight more intervals of length $L=\lfloor N/(\log N)^2\rfloor$, ending at
$$
                         t_1=11M+8L=o(N).
$$
At $11M$ and the eight endpoints, all tracked count increments from $M$ to time $t$ differ from $(t-M)/2$ by $O(\sqrt{t_1\log N})=o(\sqrt N)$ with conditional probability $1-o(1)$, by the binomial tail and a union bound. Thus $G_t=G_M+o(\sqrt N)=O_A(\sqrt N)$ there.

At an interval start with the stated range and offset bounds, sort the $m$ current representatives by count. The probability of failing to fuse an adjacent pair of gap $k$ within $L$ steps is at most
$$
                        C(k+\sqrt{\log N})/\sqrt L.
$$
Indeed after $C_0\log N$ steps, rounded up with $C_0$ sufficiently large, the expected square-root offset is bounded by the contraction. The expected gap is at most $k+O(\sqrt{\log N})$ by the signed difference martingale with increments bounded by one. Apply Lemma 2.10 to the remaining time. Each still separated edge contributes at most one extra class above one. The sum of the gaps is $G_t$, so the new class count $m'$ satisfies
$$
 \mathbb E(m'-1\mid\mathcal F_t)
       \le C(G_t+m\sqrt{\log N})/\sqrt L.
$$
Markov's inequality with factor $\log N$ gives $m'\le 1+C_A(\log N)^2+N^{-0.4}m$ except with probability at most $1/\log N$ on each such prefix, for large $N$. Eight iterations from $N^3$ leave $O_A((\log N)^2)$ classes. We have used the estimates at the actual interval starts and charged bad starts separately.

It now suffices to prove a conditional form of (1) on any prefix at $t_1$ with
$$
 g=G_{t_1}\le C_A\sqrt N,\qquad m\le C_A(\log N)^2,\qquad
 U\le N^{30}\ \text{for every pair}.                             \tag{4}
$$
The proof works for any deterministic $t_1=o(N)$ and any fixed polynomial bound on $U$, with the constants adjusted. In what follows all probabilities and expectations are conditional on the chosen prefix. All estimates are uniform on (4).

## 3. Fair active steps and interruptions

Keep the original fair law throughout. End the observation at $N$ or upon balanced fusion of the whole block, whichever comes first. If already fused at $t_1$, take an empty observation interval. Discard duplicates as soon as their counts and endpoints agree.

* If two distinct classes tie in count, choose one such pair by a prefix rule. Pause for $\ell=\lceil C_1\log N\rceil$ steps and then check again. A pause is truncated at the observation endpoint.
* At distinct counts take an **active step**, following the minimum and maximum counts. These representatives remain extrema through that step, possibly tied at its end, because each signed count difference changes by at most one. An active step is a move when the extreme gap changes. In the notation $(k,c)$ above this means $c$ is odd, which is known before the step. If so the change is equally likely to be $+1$ or $-1$.

Let $J$ count started pauses and $P_0$ the total paused time. From (4) and the contraction, the chance of any $U>N^{50}$ on any tracked pair through $N$ is $O(N^{-7})$. For a pause starting with $|c|\le N^{50}$, the selected tied pair fuses within $\ell$ steps with conditional probability at least $3/4$, by Theorem 2.11 and a sufficiently large $C_1$. For the last pause use a fresh fair continuation if needed to assess this success. The successes each eliminate at least one class, also counting that continuation. Summing conditional probabilities over pause starts, and bounding the number of excessive-offset starts by $N$ times the indicator of the exceptional event, gives
$$
 \mathbb E J\le 4m/3+o(1),\qquad
 \mathbb E P_0\le \ell\,\mathbb E J=O_A((\log N)^3).           \tag{5}
$$

Let $H$ count active steps and $B$ their moves. Use separate independent fair sequences for move directions and for all other bits. At each predictable move, its assigned sign determines the actual next anchor bit bijectively. This realizes exactly the original law. In particular we have an independent simple symmetric walk $(S_j)_{j\ge0}$ starting at 0 conditional on the initial prefix, including unused signs after stopping. At every observation time $t$, with $B_t$ active moves so far,
$$
                   |G_t-g-S_{B_t}|\le P_0.                       \tag{6}
$$
The number of moves need not be independent of the walk.

## 4. The number of moves on a stopped interval

We show
$$
                        \mathbb E|B-H/2|=o_A(N).                \tag{7}
$$
This requires controlling the time spent near gap zero in the 2-adic topology as well as changes of the extreme pair.

**Visits to an individual gap.** Let $R_i$ count moves made from positive level $i$. The conditional mean increment of $|G_t-i|$ at a move is exactly $\mathbf 1_{\{G_t=i\}}$. Active holds contribute zero and pauses cost at most $P_0$ in absolute value. Telescoping through the observation endpoint $u$ gives
$$
 \mathbb E R_i\le\mathbb E |G_u-g|+\mathbb E P_0
          \le\sqrt N+2\mathbb E P_0 .
$$
For the last estimate the sum of the active move signs is a martingale with second moment $\mathbb E B\le N$.

Group active steps into segments ending with the first move, or earlier at a pause, merger or the observation endpoint. Count a move as completed even if the same step causes one of those other events. The number of interrupted segments is at most $J+m+1$. Starting a segment at level $i$, its mean length is at most $w(i)=4+\nu_2(i)$ by Lemma 2.4, where $\nu_2$ is the exponent of 2. Indeed one may continue the same pair hypothetically to its next move, without conditioning on whether an interruption occurs. The expected active time spent at level $i$ is consequently bounded by
$$
                    w(i)\,\mathbb E(R_i+J+m+1)
                       \le (1+o(1))w(i)\sqrt N.                \tag{8}
$$

For $K=\lfloor C\sqrt N\rfloor$ and an integer $h\ge1$,
$$
 \sum_{\substack{1\le i\le K\\2^h\mid i}}w(i)
       \le (5+h)2^{-h}K
$$
by summing $\nu_2$ over the first $\lfloor K/2^h\rfloor$ integers. For $C>2C_A+2$, the chance of ever exceeding $K$ is $O(C^{-2})+o_A(1)$ by (5), (6) and the walk maximal inequality. Thus for each fixed $C$ the expected active time at levels divisible by $2^h$, divided by $N$, is at most
$$
               (1+o(1))C(5+h)2^{-h}+O(C^{-2})+o_A(1).           \tag{9}
$$

**Stationarity of the active observations.** Immediately before each active step record $X_t=(G_t,c_t)$ for its ordered extremes. The raw pair kernel $P$ of Leen, Section 3, acts on $E=\mathbb Z_2^2$ by choosing one of two images with equal probabilities.
$$
\begin{array}{c|cc}
  & F_0(k,c)& F_1(k,c)\\ \hline
 c\text{ even}&(k,c/2)&(k,(3c+1-3^k)/2)\\
 c\text{ odd}&(k+1,(3c+1)/2)&(k-1,(c-3^{k-1})/2)
\end{array}
$$
Here $3^k$ extends continuously to the 2-adics, using $3^{2j}=9^j$ and $3^{2j+1}=3\cdot9^j$. Both branches are continuous on this compact space. The raw kernel governs each active transition since its starting level is positive. At a final tie, record the raw output of that step before any reorientation.

For an arbitrary event $E_N$, possibly depending on the whole sample, consider the finite positive measure
$$
       \mu_N=\frac1N\mathbb E\!\left[
                  \mathbf 1_{E_N}\sum_{t\ {\rm active}}\delta_{X_t}\right].
$$
For each continuous test $f$, the sum over active steps of $f$ at the raw output minus $Pf(X_t)$ is a martingale sum of $L^2$ norm at most $2\|f\|_\infty\sqrt N$. The sum of $f$ at the raw output minus $f(X_t)$ telescopes on each uninterrupted run of the same extremes. There are at most $J+m+1$ such runs, since away from ties only mergers can require new representatives. Thus
$$
 |\mu_N(Pf-f)|\le 2\|f\|_\infty
   \left(N^{-1/2}+\frac{\mathbb E J+m+1}{N}\right)=o(1).
$$
Multiplication by the event indicator took place after bounding the two sums in $L^1$. No assumption on the conditional law given $E_N$ is needed.

Every weak subsequential limit is therefore stationary. Bound (9) passes to each fixed clopen set $\{(k,c):2^h\mid k\}$. Sending $h\to\infty$ and then $C\to\infty$ shows the limit has no mass at $(0,0)$. By Leen's **Theorem 3.9**, the stationary probabilities for $P$ are precisely mixtures of product Haar and the point mass at $(0,0)$. Thus every limit here is a multiple of product Haar, allowing total mass zero. Testing against the continuous function $\mathbf 1_{\{c\ {\rm odd}\}}-1/2$ gives
$$
             N^{-1}\mathbb E[\mathbf 1_{E_N}(B-H/2)]\longrightarrow0.
$$
Apply this to the two signs of $B-H/2$ to prove (7). The compactness argument applies along every sequence of admissible prefixes, proving uniformity.

## 5. Reflection and the initial statistic

Fix $0<\varepsilon<1/4$ and put $n_\pm=\lfloor(1/2\pm\varepsilon)N\rfloor$. Outside an event of probability $o_A(1)$, $P_0\le\varepsilon\sqrt N$, $B\le n_+$, and on nonfusion $B\ge n_-$ by (5), (7) and $H=N-t_1-P_0$ on that event. If fusion occurs, (6) forces the walk to reach $-g+\varepsilon\sqrt N$ or lower. On nonfusion it cannot drop strictly below $-g-\varepsilon\sqrt N$ by move $n_-$. Hence
$$
\begin{aligned}
 \Pr\!\left(\min_{0\le j\le n_-}S_j<-g-\varepsilon\sqrt N\right)-o_A(1)
 &\le\Pr(T_D\le N\mid\mathcal F_{t_1})\\
 &\le\Pr\!\left(\min_{0\le j\le n_+}S_j\le-g+\varepsilon\sqrt N\right)+o_A(1).
\end{aligned}
$$
The initial gap $g$ is fixed on this prefix, and the walk here uses all its fair signs independently of that prefix. Reflection and the central limit theorem give $\operatorname{erfc}(g/\sqrt N)+o_A(1)$ after sending $\varepsilon\downarrow0$, uniformly for $0\le g\le C_A\sqrt N$. More explicitly, the probability of reaching $-d$ in $n$ steps for integer $d\ge1$ equals $\Pr(S_n\le-d)+\Pr(S_n<-d)$, and it equals one for a threshold at or above zero. Since $\operatorname{erfc}$ is Lipschitz, the preparation in Section 2 proves (1) by averaging over $t_1$-prefixes.

It remains to check the typical prefixes and (3). Each path has a binomial count at $M$. Except with probability at most $2D\exp(-2(4.7r)^2/M)=o(1)$, all counts differ from $M/2$ by at most $4.7r$. This gives crossing by $M$ because $44\log2-26.7\log3>1$. Thus (2) follows.

For an additional description, let $j_*$ be the latest first crossing among all members on these good prefixes. At a first crossing $j$,
$$
 q_i(j)=(j-a)/\alpha+O(1),\qquad \alpha=\log_2 3,\qquad j\ge a.
$$
There are at most $O(j+1)$ crossing representatives chosen on $\mathcal F_j$. Conditional on that prefix, each has a fair count increment to $M$. A union bound over these choices and $j\le M$ gives, with probability $1-o(1)$, simultaneous deviations from their increment means of at most $O(\sqrt{M\log N})=o(\sqrt N)$. This bound is obtained before imposing the event of universal crossing. Hence every final centered count is at least $-a/2-o(\sqrt N)$. The all-even member through $\lfloor a\rfloor$ steps achieves that bound up to $o(\sqrt N)$ by the same binomial estimate. The all-odd member through $\lfloor a\rfloor$ steps similarly gives at least $a/2-o(\sqrt N)$. Since $1/\alpha-1/2>0$, the largest centered count is achieved to within $o(\sqrt N)$ by a latest crossing. Consequently,
$$
 \begin{aligned}
 G_M&=(1/\alpha-1/2)(j_*-a)+o_{\Pr}(\sqrt N),\\
 a-o(\sqrt N)&\le G_M\le a/2+4.7r+o(\sqrt N)
                  \qquad\text{with probability }1-o(1).
 \end{aligned}
$$
Define $j_*$ arbitrarily on the exceptional set. If $b=0$, (3) follows directly from (2). For $b>0$ one can sharpen the estimate on $j_*$ via the binomial Chernoff exponent. Write
$$
 \begin{aligned}
 I(x)&=x\log(2x)+(1-x)\log(2(1-x)),&
 x_s&=(s\log 2-1)/(s\log 3),\\
 s_* I(x_{s_*})&=1,\qquad 41<s_*<42,&
 \Gamma&=(1/\alpha-1/2)(s_*\log 2-1).
 \end{aligned}
$$
The root is unique there since $x_s>1/2$ is increasing and the values of $sI(x_s)$ straddle 1. For any fixed $s_*<s<44$ a path missing its crossing by $\lceil s\log D\rceil$ has odd fraction at least $x_s$ then. The union bound for such a miss is at most $D^{1-s I(x_s)}=o(1)$. Thus $G_M\le ((1/\alpha-1/2)(s\log2-1))a+o(\sqrt N)$ with high probability. Let $s\downarrow s_*$ and apply (2) to obtain (3).

## 6. The moderate-deviation exponent

Suppose $a/\sqrt N\to\infty$ and $a/N\to0$. Use the same $M=\lceil44\log D\rceil$. On every prefix with universal crossing by $M$, uniformly,
$$
 \log\Pr(T_D\le N\mid\mathcal F_M)=-G_M^2/N+o(a^2/N).             \tag{10}
$$
Consequently
$$
 \begin{aligned}
 \log\Pr(T_D\le N)&=\log\mathbb E\exp(-G_M^2/N)+o(a^2/N),\\
 (1-o(1))a^2/N&\le-\log\Pr(T_D\le N)\le(\Gamma^2+o(1))a^2/N.
 \end{aligned}                                                    \tag{11}
$$

**Upper probability.** Select the two extreme counts at $M$ and put $d=G_M$, $n=N-M$. The upper bound is trivial at $d=0$. Otherwise continue the selected pair by the raw kernel for $n$ steps, using it even after first reaching gap zero. Up to that first zero this agrees with the actual gap process. With $f(k,c)=\mathbf 1_{\{c\ {\rm odd}\}}$, for each fixed $\eta>0$ there is an integer $L_\eta$ such that
$$
 \sup_{x\in E}\frac1{L_\eta}\sum_{j=0}^{L_\eta-1}P^j f(x)
                          \le 1/2+\eta.
$$
Otherwise a weak limit of violating averaged laws of increasing lengths is stationary by telescoping and continuity, contradicting Theorem 3.9. Divide the $n$ steps into blocks of that fixed length. Subtract each block's conditional mean from its move count and use Azuma's inequality with increments bounded by $L_\eta$. Allowing the last incomplete block, the probability of more than $(1/2+2\eta)n$ moves is at most $\exp(-c_\eta n)$ for all large $n$.

Before hitting zero the move directions are independent fair signs, with unused signs continued as in Section 3. The maximal one-sided walk inequality through $l=\lceil(1/2+2\eta)n\rceil$ moves gives
$$
       \Pr(T_D\le N\mid\mathcal F_M)\le \exp(-d^2/(2l))+\exp(-c_\eta n).
$$
Since $d\le M=O(a)$ and $a^2/N=o(N)$, letting $\eta\downarrow0$ gives the upper bound in (10).

**Lower probability.** The fair preparation of Section 2 works with $\sqrt N$ replaced by $a$ in the range bound and with $m=O((a/\sqrt N)(\log N)^2)$ in (4). Indeed $t_1=o(N)$, the count errors are $O(\sqrt{t_1\log N})=o(a)$, and each iteration has additive term $O((a/\sqrt N)(\log N)^2)$. Thus $g=d+o(a)$ and the adjusted conditions (4) hold with conditional probability $1-o(1)$. Work on any resulting good $t_1$-prefix.

Fix $0<\eta<1$. At each active move bias its sign downward with probability $p=1/2+\theta$, where
$$
                  \theta=(d+\eta a)/N,\qquad q=1-p .
$$
All holds and pauses use fair bits, and we revert to fair bits after stopping. Under this law $Q$, estimate (5) still gives $\mathbb E_Q J=O(m)$ and $\mathbb E_Q P_0=O(m\log N)=o(a)$. Indeed the contraction coefficient for every pair increases by at most $\theta(\sqrt{3/2}-\sqrt{1/2})=o(1)$, so the excessive-offset probability is still $O(N^{-7})$ even with $O(N(\log N)^4)$ pairs. Conditional success at a pause is unchanged.

We verify $\mathbb E_Q |B-H/2|=o(N)$. The telescoping argument of Section 4 incurs an additional $O(\theta)\|f\|_\infty$ error in the normalized stationarity test. To exclude a mass at the origin, replace (8)–(9) by the following weighted version of the companion note's potential. For fixed integer $h\ge1$, put $w_h(i)=w(i)\mathbf 1_{\{2^h\mid i\}}$ and define
$$
 V(0)=0,\qquad \Delta_i=V(i)-V(i-1)=p^{-1}\sum_{k\ge0}(q/p)^k w_h(i+k).
$$
Then $p\Delta_i-q\Delta_{i+1}=w_h(i)$. Also
$$
 V(g)\le\frac{(5+h)2^{-h}}{2\theta}
             \left(g+\frac1{2\theta}\right),\qquad
 \max_{1\le i\le N}\Delta_i\le 3/\theta+2\log_2 N .
$$
For the first estimate sum $\sum_{i=1}^g w_h(i+k)\le(5+h)2^{-h}(g+k)$ in the geometric series. For the second use $\sum_{k=0}^l w_h(i+k)\le5(l+1)+\log_2(i+l)\le6(l+1)+\log_2 N$ by counting multiples, then sum by parts.

On a segment starting at $i$, its expected active time at a level divisible by $2^h$ is at most $w_h(i)$ by the same fair holding bound. Its expected potential drop is $w_h(i)$ times its probability of a completed move. The decision to move is predictable before the moving bit and an interruption without a move leaves the range unchanged. Charge the difference by $w_h(i)$ times the interruption probability. Summing and allowing upward changes during pauses, the expected time at these levels is at most
$$
 V(g)+O\big((m+1)\log N(1/\theta+\log N)\big)
        \le O_\eta((5+h)2^{-h}N)+o_\eta(N).
$$
Indeed $1/\theta\le N/(\eta a)$, so the error is $O_\eta(\sqrt N(\log N)^4)$. This excludes the atom as $h\to\infty$ and proves the claimed move estimate by the same event-weighted argument.

The sum of active signs plus $2\theta B$ is a martingale terminal value with variance at most $N$. Thus the final range is $g-2\theta B+o_Q(a)$ in probability, including the pause error. On nonfusion $H=N-t_1-P_0$, so except on an event of $Q$-probability $o(1)$, nonfusion would force $B=N/2+o(N)$ and a negative final range $-\eta a+o(a)$. Hence fusion has $Q$-probability tending to one.

Let $Z$ be the likelihood ratio of $Q$ to fair continuation. Only moves contribute, with log increments $\log(1\pm2\theta)$ of conditional mean $2\theta^2+O(\theta^4)$ and conditional variance $O(\theta^2)$. Their centered sum is $O_Q(\theta\sqrt N)=o_Q(a^2/N)$ in probability. As $B\le N/2+o_Q(N)$, with probability tending to one under $Q$,
$$
                       \log Z\le (d+\eta a)^2/N+o_\eta(a^2/N).
$$
Integrate $Z^{-1}$ over fusion intersected with this event. Average over the good $t_1$-prefixes and send $\eta\downarrow0$ to obtain the lower bound in (10). All bounds are uniform for the indicated prefixes at fixed $\eta$.

Finally, the chance of a missed crossing at $M$ is $\exp(-\Omega(a))$ by the binomial bound in Section 5. The unconditional expectation in (11) is at least $\exp(-M^2/N)$, so the exceptional mass is negligible, proving its first line. The two all-even and all-odd paths give $G_M\ge(1-\varepsilon)a$ except with probability $\exp(-\Omega_\varepsilon(a))$, by the signed count martingale from $\lfloor a\rfloor$ to $M$. The latest-crossing estimate of Section 5 gives $G_M\le(\Gamma+\varepsilon)a$ with probability tending to one, using $\sqrt{M\log N}=o(a)$. Letting $\varepsilon\downarrow0$ proves the second line. This leaves the exact numerical coefficient for the full block open.

\newpage

## Appendix. Capacities and the uniform late tail

Let $D\to\infty$, keep $a=\log_2D$ and put $m_D=\lceil44\log D\rceil$ independently of the horizon. For the fixed-family coefficient $\kappa_D=\lim_{u\to\infty}\sqrt u\,\Pr(T_D>u)$,
$$
 \frac{\sqrt\pi}{2}\kappa_D
   =\mathbb E G_{m_D}+O(\sqrt a\log a),\qquad
 a-O(1)\le\frac{\sqrt\pi}{2}\kappa_D\le(\Gamma+o(1))a.            \tag{12}
$$
Moreover, along **every** sequence with $D\to\infty$ and $a=o(\sqrt N)$,
$$
 \Pr(T_D>N)\sim\frac{2\mathbb E G_{m_D}}{\sqrt{\pi N}}
                    \sim\frac{\kappa_D}{\sqrt N}.                \tag{13}
$$
This identifies the leading term in the small tail, where the absolute error in (2) need not be small relative to nonfusion.

**Total expected pause cost.** Write $K_t$ for the class count, $s=\lceil100\log(D+1)\rceil$ and $t_0=2420s$. By [the fair pair proof, Section 4, equation (5) and its iterations](CollatzFairPairProof.md),
$$
 \mathbb E(K_t-1)\le Ca/\sqrt t\quad(t\ge t_0),\qquad
 \mathbb E K_{121s}=O(a).
$$
Retain one representative per class at time $121s$ for tracking. With $V_i(t)=D\lambda_i(t)+F_i(t)$ for their affine slopes and intercepts, the same square-root contraction calculation gives
$\mathbb E\sum_i\sqrt{V_i(t)}\le Ca$ for every $t\ge t_0$. The normalized offset for any two representatives is at most $V_i+V_j$ by cancellation of the common anchor term.

Start the fair procedure at $t_0$ and run until fusion, almost surely finite by the displayed tail. At each count tie between distinct classes use a pause of length $\lceil C_1(1+\log(1+|c|))\rceil$, stopping early only on full fusion. This ensures conditional success probability at least $3/4$ by Theorem 2.11. The expected number of pauses **starting** at or after $t\ge t_0$ is at most $4\mathbb E(K_t-1)/3$ by summing successful contractions. At a start time $u$ we have
$$
 \log(1+|c|)\le 6\log u+2\sqrt{|c|}/u^3
                    \le 6\log u+2\sum_i\sqrt{V_i(u)}/u^3 .
$$
Thus the expected total length of pauses starting in $[t,2t)$ is $O(a\log t/\sqrt t+a/t^2)$. Summing dyadically gives
$$
             \mathbb E P_\infty=O(\sqrt a\log a)=o(a)             \tag{14}
$$
for the whole paused time after $t_0$.

The range has nonnegative conditional drift, zero on active steps and at most one on paused steps. By [Leen, *Late synchronization and the geometry of Collatz families*, Theorem 5.1](https://doi.org/10.5281/zenodo.23268753), the sum of its expected drifts equals $\sqrt\pi\,\kappa_D/2$. Up to $m_D$ that sum is $\mathbb E G_{m_D}$. Between $m_D$ and $t_0$ its increase is $O(\sqrt{a\log a})$ by the binomial tail on the $O(a^2)$ representatives on good $m_D$-prefixes, integrating the union bound for their maximum absolute centered increment. Bad prefixes cost $O(a)\exp(-\Omega(a))$. After $t_0$ use (14). The all-even and all-odd pair at $\lfloor a\rfloor$ gives the lower bound in (12). For the upper use Section 5 with $N=\lceil a^2\rceil$ and $G_{m_D}\le m_D$ to pass from probability to expectation.

**Relative control of active time.** Count $H,B$ only from $t_0$ through $N$ or fusion, whichever comes first. The tail estimate gives $\mathbb E H=O(a\sqrt N)$ by summation. We claim
$$
                         \mathbb E|B-H/2|=o(a\sqrt N).            \tag{15}
$$
Use the event-weighted measures in Section 4 with denominator $a\sqrt N$. They have bounded mass. The martingale error before normalization is $O_f(\sqrt{\mathbb E H})$, and the expected number of resets is at most $1+\mathbb E(K_{t_0}+P_\infty)$. Hence every limit is stationary.

At any bounded stopping time after $t_0$ the expected range is at most $\mathbb E G_{t_0}+\mathbb E P_\infty=O(a)$. Applying this at the first level above $L=\lfloor C\sqrt N\rfloor$ or the endpoint gives probability $O(a/L)$ of exceeding $L$. The expected number of moves from each individual level $i$ is $O(a)$ by telescoping $|G_t-i|$ as in Section 4, bounding the expected absolute range change by the sum of the initial and final expectations. Thus the expected active time at $i$ is $O(aw(i))$, including interruptions. After normalization, levels divisible by $2^h$ have mass $O(C(5+h)2^{-h}+1/C)$ by summing through $L$ and charging at most $N$ steps on an exceedance. This excludes the origin and proves (15) by Theorem 3.9.

**Smoothing over the move deadline.** Let $B_\infty$ be the total active moves until fusion, $g=G_{t_0}$, and $p_v(x)$ the survival probability of a fair simple walk started at integer $x\ge0$ and killed at zero through move $v$. In particular $p_0(x)=\mathbf 1_{\{x>0\}}$. For integers $r<s'$ of order $N$ with $s'-r\asymp N$, define
$$
 F(j,x)=\frac1{s'-r}\sum_{\substack{r\le v<s'\\ v\ge j}}p_{v-j}(x).
$$
For fixed $j$ its successive differences in $x$ are $O(N^{-1/2})$, since reflection gives $p_v(x)=\Pr(-x<S_v\le x)$ and thus successive differences $O((v+1)^{-1/2})$. At an active move with $j$ previous moves and current range $x>0$, the expected drop of $F$ is exactly $\mathbf 1_{\{r\le j<s'\}}/(s'-r)$ by the walk recursion. Active holds cost zero. Each paused step costs $O(N^{-1/2})$, including departures from zero. At fusion $F=0$. Telescope first over a bounded time and then use bounded convergence for $F$, monotone convergence for the counted moves and (14) for the errors. This gives
$$
 \frac1{s'-r}\sum_{v=r}^{s'-1}\Pr(B_\infty>v)
                   =\mathbb E F(0,g)+o(a/\sqrt N).              \tag{16}
$$
For $v$ of order $N$, $0\le g\le t_0=O(a)=o(\sqrt N)$, the central binomial estimate in the reflection formula gives $p_v(g)=(1+o(1))\sqrt{2/(\pi v)}\,g$ uniformly, including the zero case.

Fix $0<\varepsilon<1/8$. Except on a set of probability $o(a/\sqrt N)$, (14)–(15) imply that nonfusion by $N$ forces $B_\infty\ge B>(1/2-\varepsilon)N$, while fusion by $N$ forces $B_\infty=B<(1/2+\varepsilon)N$. Apply (16) on the move intervals $[(1/2-2\varepsilon)N,(1/2-\varepsilon)N)$ and $[(1/2+\varepsilon)N,(1/2+2\varepsilon)N)$ with integer rounding. The first average bounds the late probability from above up to $o(a/\sqrt N)$, and the second from below with the same allowance. Send $\varepsilon\downarrow0$ and use $\mathbb E g=\mathbb E G_{m_D}+o(a)$, with $\mathbb E G_{m_D}\ge\lfloor a\rfloor$, to obtain (13).
