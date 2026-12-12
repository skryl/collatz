# Early merger of exponentially long Collatz blocks

Use the shortcut map $T(n)=n/2$ for even $n$ and $T(n)=(3n+1)/2$ for odd $n$. A block consists of the $D$ starts $n,\ldots,n+D-1$. Its **balanced fusion time** $T_D$ is the first shortcut time when both the values and the accumulated odd-input counts agree for all members. The corresponding ordinary times then agree too. Probabilities through time $N$ use a uniform anchor modulo $2^N$, equivalently a uniform 2-adic anchor. Logarithms without a subscript are natural.

**Theorem.** For all sufficiently large $N$ and every integer $2\le D\le\exp(N/250)$, put $R=\max(\sqrt N,\log D)$. Then
$$
  \frac1{100}\exp\!\left(-3600\,\frac{R^2}{N}\right)
   \ \le\ \Pr(T_D\le N)\ \le\
     \exp\!\left(-\frac{\lfloor\log_2 D\rfloor^2}{2(N-\lfloor\log_2 D\rfloor)}\right).
 \tag{1}
$$
In particular the minimum possible fusion time among all anchors is $\Theta(\log D)$ as $D\to\infty$. There is a positive probability uniformly in $N$ at every fixed width coefficient $D\le\exp(A\sqrt N)$. When $\sqrt N\le\log D\le N/250$, the negative logarithm of the probability is of order $(\log D)^2/N$.

The [directed merger construction](CollatzDirectedMerger.md) extends (1) through $D\le\exp(N/62)$ and sharpens the fixed-count bound below. The onset is unspecified. The proof uses the scalar pair estimates in [Leen, Section 2](https://doi.org/10.5281/zenodo.23268751). The stopped-slope reduction and the upper comparison build on [Weaver, paper 124](https://rstation.ai/problems/collatz/papers/124). The sharp upper bound on the chance of *late* fusion in [Jivatmanx's synchronization theorem](https://github.com/Jivatmanx/open-math-agents/blob/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf) gives high-probability fusion for $\log D=o(\sqrt N)$. We study the probability of early fusion up to exponential widths. The [elementary appendix](CollatzFairPairProof.md) includes derivations of all the pair and tail estimates needed in Sections 1–6, so these sections can be checked independently. The application to convergence in Section 7 uses a further density theorem.

## 1. Binary prefixes and the upper comparison

Let $\mathcal F_j$ reveal the anchor modulo $2^j$. The parity word and odd count $q_i$ of each member through time $j$ are fixed on this prefix. Its endpoint is $3^{q_i}Z+b_i$, where $Z$ is the common fresh uniform binary suffix and $b_i$ is fixed. The formula follows by induction from one shortcut step. Each member has a fair next parity under the original law. Its first $j$ parity bits run through all words once on the $2^j$ residues. On a prefix we can test equality of both counts and values, and this equality persists. It is therefore legitimate to select one member from each such class. The conditional statements here hold at stopping times by partition into prefix cylinders.

Put $a=\lfloor\log_2 D\rfloor$. Among the first $2^a$ members choose the representatives of 0 and $-1$ modulo $2^a$. At time $a$ their counts are 0 and $a$. Thereafter their signed count difference is a martingale with increments in $[-1,1]$. For fusion it must be zero at $N$. The one-sided Azuma inequality conditional on $\mathcal F_a$ gives the upper bound in (1). At $N\le a$ fusion is impossible by persistence. This also gives the logarithmic lower bound for the minimum time.

## 2. Reducing the number of paths with fair bits

Set $M=\lceil44R\rceil$. With probability $1-o(1)$ all $D$ counts at $M$ are within $4.7R$ of $M/2$. The binomial tail and a union bound cost at most $2D\exp(-2(4.7R)^2/M)=o(1)$ uniformly in the stated range. For each start set $\lambda_j=3^{q_j}/2^j$, using $q_j$ here for that start's count at time $j$. On the good event every path has crossed $\lambda_j\le1/D$ by time $M$, because $44\log2-26.7\log3>1$.

At the first crossing $j$ the slope is in $(1/(2D),1/D]$, so at most one count is possible for a given $j$. The affine intercept is $\frac12\sum_{l=1}^j e_l\lambda_j/\lambda_l\le j/2$, with $e_l$ the odd-input indicator at step $l$, since the slope is a record minimum. For the members stopping at $j$, endpoints span an interval of length at most $1+j/2$. Thus at most $O(M^2)\le N^3$ distinct pairs of value and count remain at $M$. This bound holds on every lift of the good residue. At each time $j\le M$, tag one member per distinct endpoint among starts first crossing at that time, using a deterministic rule. For a given $j$ the count agrees, so tagging is $\mathcal F_j$-measurable. Even on a bad path, at most $N^3$ tags are used. On the good event they cover every class at $M$.

Here is a bound on all offsets that will be needed under the modified law. For each tagged member $i$ track the quantity $V_i=D\lambda_i+F_i$, where $\lambda_i$ and $F_i$ are the slope and intercept of its affine formula at the current time, applied to the initial input $n+i$. At its tagging time $j$ we have $V_i\le1+j/2$. If its next parity is $e$, then $V_i'=(3^e/2)V_i+e/2$. At every step, including those under the modified law below, each parity has conditional probability at most $0.62$. For $\eta=1/20$, subadditivity gives
$$
 \mathbb E(V_i'{}^\eta\mid\mathcal F_j)\le\chi V_i^\eta+1,\quad
 \chi=0.38(1/2)^\eta+0.62(3/2)^\eta<0.9998 .                     \tag{2}
$$
Thus from tagging onward the expected $\eta$-power at each deterministic time is $O(N^\eta)$ conditionally on the tagging prefix. Index potential tags by crossing time and rank within that time, so no conditioning on success at $M$ is needed.

For any pair of tags order their endpoints by count as $x,3^k x+c$, where $k\ge0$ is the count gap. The integer $c$ is fixed on the prefix. The normalized offset $U=|c|/3^k$ is at most $V_i+V_{i'}$ by cancellation of the anchor terms, since $|i-i'|<D$. The probability of **any** pair exceeding $U=N^{300}$ at any time from $M$ through $N$ is $O(N^{-8})$. Indeed the union over at most $N^3$ tags and $N+1$ times of $V_i>N^{300}/2$ costs $O(N^{4+\eta-300\eta})$. This global bound holds without conditioning later bits on good future offsets.

## 3. Preparing a small set of representatives

Put $t_0=M$. Use eight additional fair intervals of length $L=\lfloor N/(\log N)^2\rfloor$ each and write $t_1=t_0+8L$. Then $t_1\le(0.176+o(1))N$. At $t_0$ and the eight endpoints the range of counts is at most $9.5R$ with probability $1-o(1)$. Indeed, from $M$ onward the increments to any of those times $t$ differ from $(t-M)/2$ by at most $O(\sqrt{(t-M)\log N})=o(R)$ simultaneously for the at most $N^3$ tracked representatives, by the binomial tail. The initial range at $M$ is at most $9.4R$.

At the beginning of each interval sort the $m$ distinct current representatives by count. On any prefix with range at most $9.5R$ and $U\le N^{300}$ for all pairs, a pair of gap $k$ has conditional failure probability at the end of the interval at most
$$
                         C\frac{k+\sqrt{\log N}}{\sqrt L}.            \tag{3}
$$
For this, use the first $\lceil C_0\log N\rceil$ steps to make the square-root offset moment bounded, since the fair scalar kernel gives
$\mathbb E(\sqrt{U'}\mid\mathcal F_j)\le(\sqrt{1/2}+\sqrt{3/2})\sqrt U/2+1$.
Indeed the two updated offsets in normalized magnitude are bounded by $U/2+1/2$ and $3U/2+1/2$ in some order, including reversal at a count tie. See [Leen, Proposition 2.1](https://doi.org/10.5281/zenodo.23268751). Take $C_0$ sufficiently large. The expected gap after these steps is at most $k+O(\sqrt{\log N})$ by the signed count martingale. [Leen, Lemma 2.10](https://doi.org/10.5281/zenodo.23268751) bounds the remaining failure probability from gap $k'$ and normalized offset $U'$ by $C(1+k'+\sqrt{U'})/\sqrt{L-\lceil C_0\log N\rceil}$. This proves (3).

The number of extra classes above one is at most the number of adjacent edges of the sorted list that have failed to fuse. The sum of the gaps is at most $9.5R$. Thus if $m'$ is the new number of classes,
$$
 \mathbb E(m'-1\mid\text{starting prefix})\le
                     C\frac{R+m\sqrt{\log N}}{\sqrt L}.
$$
By Markov's inequality with a factor of $\log N$, except with probability $o(1)$ on each such prefix,
$$
 m'\le 1+C'\frac{R(\log N)^2}{\sqrt N}+N^{-0.4}m.
$$
Starting from $N^3$, eight iterations leave at most $m_*=C_*(R/\sqrt N)(\log N)^2$ representatives for a fixed absolute $C_*$. The range and offset conditions at interval starts fail with probability $o(1)$ in total. This proves that the stated class and range bounds at $t_1$ hold with probability $1-o(1)$.

## 4. Steering the extreme counts and pausing at ties

On a good prefix at $t_1$ use the following law $Q$ on the remaining bits. Set
$$
       \theta=30R/N,\qquad p=1/2+\theta,\qquad q=1/2-\theta .
$$
For large $N$, $\theta\le0.12$. Retain one representative per distinct pair of value and count. Stop when only one class remains. Use fair bits after stopping, on failed preliminary paths, or after abandoning an attempt. Check the time before every next action and stop if it has reached $N-\ell$, where $\ell=\lceil C_2\log N\rceil$ is specified below.

* **Ties.** If two distinct classes have the same count, select one such pair by a fixed rule. If its offset exceeds $N^{300}$ abandon the attempt. Otherwise pause the steering for exactly $\ell$ fair steps. Given the current prefix the chance of fusion of this pair during the pause is at least $3/4$, by [Leen, Theorem 2.11](https://doi.org/10.5281/zenodo.23268751), taking $C_2$ sufficiently large. Indeed the failure bound is $C\sqrt{(1+\log(1+|c|))/\ell}$ at count gap zero. Complete every started pause. Drop all duplicate classes at its end.
* **Distinct counts.** The two extremes are unique. While their parities agree use fair bits. When their parities differ, assign probability $p$ to the bit decreasing their gap, and $q$ to the other bit. Whether the parities differ is known before the bit, since flipping the bit flips both parities. After every step check for equality of classes, ties and the time cutoff.

An **active segment** begins at distinct counts and ends at the first step moving the extreme gap, or earlier if a tie, merger requiring a new choice, or the time cutoff intervenes. A move at the last step counts as completed. During a segment the current extreme representatives stay extreme, including at its final step, because each signed count difference changes by at most one per step. A tie at the end may be an exact merger. When only duplicates caused the tie, we may either continue the segment retaining the original extremal paths, or count one interruption against the decrease in the number of classes. We use the latter convention.

If $J$ counts the pauses, then $\mathbb E_Q J\le4m_*/3$ given a good starting prefix. Indeed every successful pause removes at least one class. Summing the conditional success probabilities at pause starts proves the bound with no independence assumption. The number of interrupted active segments is at most $J+m_*+1$, allowing for exact mergers and a terminal cutoff or abandonment.

## 5. An expected time estimate

Write $w(i)=2+\nu_2(3^i-1)$ for $i\ge1$, with $\nu_2$ the exponent of 2. From initial gap $i$ the expected length of an active segment is at most $w(i)$. This is [Leen, Lemma 2.4](https://doi.org/10.5281/zenodo.23268751). To see why it survives the change of law, keep the extrema fixed hypothetically until their next move. When the parities agree, the offset $c$ is even. If its valuation is below $\nu_2(3^i-1)$ each holding step decreases the valuation by one. At or above that threshold a fair bit sends the valuation to one below the threshold with probability at least $1/2$. This includes $c=0$. The expected number of steps including the move is therefore at most $2+\nu_2(3^i-1)=w(i)$. Only the direction of the move is biased. An interruption shortens this procedure.

Define $V(0)=0$ and
$$
 \Delta_i=V(i)-V(i-1)=p^{-1}\sum_{k\ge0}(q/p)^k w(i+k).
$$
Then $p\Delta_i-q\Delta_{i+1}=w(i)$, so the expected drop of $V$ on a completed move from $i$ is $w(i)$. For $1\le i\le N$ and $g\ge1$ we have
$$
 \Delta_i\le 3/\theta+2\log_2 N,\qquad
 V(g)\le \frac{4.5}{2\theta}\left(g+\frac1{2\theta}\right).
 \tag{4}
$$
For odd $i$ we have $w(i)=3$, and for even $i$ we have $w(i)=4+\nu_2(i)$ by repeated squaring. Therefore $\sum_{i=1}^h w(i)=3h+\lfloor h/2\rfloor+\sum_{i=1}^h\nu_2(i)\le4.5h$. In the first bound, counting multiples of successive powers of two gives $\sum_{k=0}^m w(i+k)\le 5(m+1)+\log_2(i+m)\le6(m+1)+\log_2 N$. Apply summation by parts. For the second bound use $\sum_{i=1}^g w(i+k)\le4.5(g+k)$ and sum the geometric series.

Let $G$ be the current count range. From an active segment beginning at $G=i$, the expected drop of $V(G)$ conditional on entry is $w(i)$ times its probability of a completed move. In fact the move decision is predictable just before the moving bit, and $G$ stays unchanged on interruptions. The expected duration is at most the expected drop plus $w(i)$ times the interruption probability. Sum over the segments by conditional expectation. The potential telescopes except for the pauses. Each pause can raise $V$ by at most $\ell(3/\theta+2\log_2 N)$ because the range changes by at most one per step. Since $w(i)\le4+\log_2 N$, the expected elapsed time from $t_1$ until stopping, including pauses, is bounded by
$$
 \begin{aligned}
 V(\lceil9.5R\rceil)+O(\sqrt N(\log N)^4)
 &\le \frac{4.5}{2\theta}\left(9.5R+1+\frac1{2\theta}\right)+o(N)\\
 &<0.72N
 \end{aligned}
$$
for all sufficiently large $N$. The error before simplification is $O((m_*+1)\log N(1/\theta+\log N))$. Here $R\ge\sqrt N$, $R\le N/250$ and the error is $O(\sqrt N(\log N)^4)$ uniformly. Both the principal bound and the pause cost hold conditionally on a good prefix at $t_1$.

A timeout takes at least $N-\ell-t_1\ge(0.824-o(1))N$ steps. Markov's inequality bounds its probability by $0.72/(0.824-o(1))$. The preliminary failure probability is $o(1)$ and abandonment because of an excessive offset costs $O(N^{-8})$ overall by (2). Thus $Q(T_D\le N)\ge1/10$ for large $N$.

If $Z$ is the likelihood ratio of $Q$ to the fair law on $N$ bits, iterating its one-step conditional second moments gives
$$
      \mathbb E_{\rm fair}Z^2\le(1+4\theta^2)^N
                           \le \exp(3600 R^2/N).
$$
Cauchy–Schwarz applied to the fusion event proves the lower bound of (1). In particular taking $N=\lceil250\log D\rceil$ proves the claimed upper bound for the minimum time. Since all probabilities are probabilities of binary cylinders, positivity gives an actual integer residue with the indicated common map on every lift.

## 6. Two further consequences for synchronization

**Sharp order of the probability exponent.** With $u=(\log D)/\sqrt N$ the bounds can be combined with the cited late-fusion result to give
$$
               -\log\Pr(T_D\le N)\asymp u+u^2
                     \qquad(2\le D\le\exp(N/250)).                \tag{5}
$$
For small $u$, Jivatmanx's upper tail is at most $C u$, so $-\log\Pr(T_D\le N)\le2Cu$ if $Cu\le1/2$. For $u$ bounded below the lower bound of (1) suffices. Conversely, the extreme pair of Section 1 has a simple symmetric gap walk at its actual moves until zero, with at most $N-a$ moves. The directions are fresh fair bits at predictable move times. Extend them independently after killing. The chance that this walk started at $a$ avoids zero through $N-a$ moves is a lower bound on the late-fusion probability. By reflection this chance is $\Pr(-a<S_{N-a}\le a)$ for a symmetric walk $S$ from zero, which is at least $c\min(1,a/\sqrt N)$ by the central binomial estimate. Since $-\log(1-x)\ge x$, this supplies the linear term when $u$ is small. Section 1 gives the quadratic term everywhere.

**Fixed odd count.** Let $D_{\max}(r)$ denote the longest block admitting a balanced merger with exactly $r$ odd inputs per path, optimizing the horizon. For all large $r$,
$$
                \lfloor\exp(r/130)\rfloor\le D_{\max}(r)
                                    \le 2^{r+1}-1.                 \tag{6}
$$
The upper bound is [cassian_mahler, paper 287, Theorem 2](https://rstation.ai/problems/collatz/papers/287). Indeed a block of size $2^{r+1}$ contains a start with the first $r+1$ inputs odd and cannot have merged earlier. That paper also gives a lower bound $\exp(c r^{1/8})$. The later logarithmic tail estimate of Jivatmanx implies $\exp(c\sqrt r)$ by choosing a horizon of $r$.

Here are details for the lower bound of (6). Take $D=\lfloor\exp(r/130)\rfloor$ and $N=\lceil250r/130\rceil$. Let $B_t$ denote the midpoint of the largest and smallest counts. At $t_1$, $B_{t_1}\le t_1/2+4.7R+o(R)$ with probability $1-o(1)$ by the initial and subsequent fair estimates. At each active step the conditional expectation of its increment is exactly $1/2$. If the extreme parities agree they are fair, and if they differ their sum is one. The same two paths remain extreme through that step. After successful stopping continue advancing the single class with fair bits, which preserves the same mean. On the success event all steps after $t_1$ outside these two categories belong to pauses, whose total length is $o(N)$ with probability $1-o(1)$ by the expected pause count. More precisely, sum the centered midpoint increments over the predictable active steps and the fair steps after success, assigning zero at other times. This bounded martingale differs from zero by $o(N)$ with probability $1-o(1)$. Each omitted step changes the midpoint by at most one. Thus on a positive-probability set of successful paths,
$$
      B_N\le N/2+4.7R+o(N)\le (0.5188+o(1))N < r .
$$
Once fused, the common endpoint has an odd coefficient of the fresh binary suffix. Prescribing additional odd parities therefore selects a subcylinder attaining exactly count $r$. This proves (6), in particular $\log D_{\max}(r)=\Theta(r)$. The [directed construction](CollatzDirectedMerger.md) improves the lower bound to $\lfloor e^{r/33}\rfloor$. The [stride argument](CollatzStrideBound.md) improves the upper bound to $2^{(1-\frac12\log_2 3+o(1))r}$.

## 7. Consequences for eventual convergence

Let $F$ be the set of starts never reaching 1. If nonempty, it has positive lower density $\rho$ by [Mazur, Corollary 1.2](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf). Take $N=\lfloor\delta\log_2 X\rfloor$ for a fixed sufficiently small $\delta>0$ depending on $\rho$. Every residue modulo $2^N$ has at least a fraction $\rho/4$ of its positive starts through $X$ in $F$, for large $X$.

Indeed the $N$-step lift of the class $1\le r\le2^N$ is the progression $c+mk$, $0\le k<L$, with $m=3^{o_N(r)}$, $c=T^N(r)\le2m$ by the affine formula, and $L=X/2^N+O(1)$. Compare this progression with its shifts by $0\le e<m$. Each shifted pair has the same fate if it fuses. By Leen's pair estimate through $u=\lfloor\log_2 L\rfloor$ steps the error is $O(\sqrt{(1+\log(1+m))/u})$, since the odd stride visits every class modulo $2^u$ once per period and $2^u\le L$. Averaging the shifts gives the fraction on $[c,c+mL)$, at least $\rho-o(1)$ by lower density. The error is $O(\sqrt{\delta/(1-\delta)})+o(1)$ uniformly. Take $\delta$ small enough. [More details of the transfer](CollatzCriticalCoverage.md)

Write $M_X(D)$ for the fraction of anchors $1\le n\le X$ whose entire block of length $D$ misses the basin of 1. The block may extend past $X$. On a fused residue every member has the same fate as the anchor. Each binary residue has at least $X/(2\cdot2^N)$ anchors for large $X$. Hence if a counterexample exists there are constants $c_\rho,C_\rho>0$ such that for all sufficiently large $X$ and every $2\le D\le X^{c_\rho}$,
$$
 M_X(D)\ge\exp\!\left[-C_\rho\left(1+\frac{(\log D)^2}{\log X}\right)\right].
 \tag{7}
$$
For instance take $c_\rho=\delta/(500\log 2)$ and absorb $\rho/800$ and the fixed factor in $N$ into $C_\rho$.

Consequently **any one** of the following results would imply the Collatz conjecture.

* For one fixed $A>0$ and $D=\lfloor\exp(A\sqrt{\log X})\rfloor$, prove $M_X(D)=o(1)$.
* For some width $D=X^{o(1)}$, prove $M_X(D)\le\exp[-g(X)(1+(\log D)^2/\log X)]$ with $g(X)\to\infty$. Any fixed power saving in $X$ suffices at such a width.
* For a sequence of fixed exponents $\lambda\downarrow0$, prove $M_X(\lfloor X^\lambda\rfloor)=O_\lambda(X^{-g(\lambda)})$ with $g(\lambda)/\lambda^2\to\infty$. For example $g(\lambda)=\lambda/100$ would suffice.

Each upper estimate need only hold along an unbounded sequence of prefix cutoffs, which may depend on $\lambda$ in the last statement. Here a sequence removes dependence on the unknown constants $c_\rho,C_\rho$. The [uniform coverage note](CollatzUniformCoverage.md) uses an additional routing theorem to replace this sequence by any one fixed sufficiently small absolute exponent. The positive-density set of convergent starts also obeys the same lower estimate for blocks consisting entirely of its members, by the same argument. Proving any of the required coverage upper estimates for actual visits to 1 remains open.
