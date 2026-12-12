# Reading the missing density from a binary word

Use the shortcut map $T(2a)=a$, $T(2a+1)=3a+2$. Count odd inputs by $Q_t(n)=\sum_{j<t}(T^j n\bmod2)$. Continue iterating after the first visit to 1. Write $h$ for the [natural density](CollatzNaturalDensity.md) of positive integers reaching 1. The [Lean statements](../formal/Collatz/BiasCertificate.lean) give

$$
 \lim_{X\to\infty}\frac{1}{X}\#\{1\le n\le X:Q_{9k}(n)>5k\}=1-h,
 \qquad k=1+\lfloor\log_2 X\rfloor.                    \tag{1}
$$

A start with $Q_{9k}\le5k$ reaches 1 by shortcut time $9k+70$. The converse can fail even when the visit occurs by time $9k$. At $k=18$, among the 262,143 positive starts below $2^k$, the test rejects 4,905. Of those, 1,834 had already reached 1 by time 162. Equation (1) says that the proportion of such false alarms goes to zero.

Section 4 gives a version using only Hamming weights and modular arithmetic. An upper bound of $o(X)$ for the count in (1), even on one unbounded subsequence, would settle the conjecture. This upper bound is open.

## 1. A one-sided certificate

For all $n\ge32$,
$$
 (2T(n))^5 \le 2^{8(n\bmod 2)}n^5.
$$
For odd $n$ use $3+1/n\le97/32$ and $97^5<2^8\,32^5$. Multiplication along an orbit segment gives
$$
 2^{5t}(T^t n)^5\le 2^{8Q_t(n)}n^5
$$
provided every input in the segment is at least 32. Thus for $0<n<2^k$ the inequality $8Q_t(n)+5k\le5t$ forces a visit to $[1,31]$ strictly before $t$. Lean [checks directly](../formal/Collatz/BiasPower.lean) that after 70 more steps any such input is at 1 or 2. One further step suffices. This proves the certificate for arbitrary $t$ and gives the constants above at $t=9k$.

Set $S_t(n)=2Q_t(n)-t$. If $z>0$ never reaches 1, then, for every $u\ge0$,
$$
       4 S_u(z)>u-5k_z,\qquad k_z=1+\lfloor\log_2 z\rfloor.    \tag{2}
$$
Once an orbit has reached 1, every suffix beginning there instead has $0\le S_u(1)\le1$. The separation depends on the actual dynamics at small integers. For instance, changing only $T(5)$ to 10 would produce a nonconverging $5,10$ cycle with exactly the same infinite parity word as $1,2$. See the [finite changes](CollatzTerminalBranches.md).

## 2. From a fixed target to almost all starts

Throughout, a negligible event has probability tending to zero for the uniform positive start through $X$. Events may depend on $X$. A [useful reduction](../formal/Collatz/BiasTargets.lean) is that an event is negligible if its intersection with the set of starts that visit $z$ is negligible for every fixed positive $z$. Indeed, take $R$ fixed and use a union bound on $1\le z\le2^R$. The remaining proportion is at most $K(0.99)^R$ by [uniform passage](CollatzUniformPassage.md). Now let $R$ tend to infinity. This argument needs no uniformity in $z$.

Put $c=(1-\tfrac12\log_2 3)^{-1}$. Let $w=w(X)$ be real with $w/\sqrt k\to\infty$. For each fixed target $z>0$, write $\tau$ for its first shortcut visit. On the visiting set, outside a negligible event,
$$
 |\tau-ck|\le w,\qquad |Q_\tau-ck/2|\le w,
 \qquad |S_\tau|\le3w.                                   \tag{3}
$$
The first two estimates follow from the [two marginal clock laws](CollatzGaussianClocks.md), including for a target whose visiting density vanishes. Subtraction gives the third. No claim of independence between the clocks is involved.

## 3. All horizons beyond the transition

For all but $o(X)$ starts, the following implications hold **simultaneously** at every integer $t\ge ck+w$.

* If $n$ reaches 1, then $|S_t(n)|\le4w$.
* If $n$ fails, then $4S_t(n)>t-ck-18w$.

For the first implication use (3) at $z=1$ and split at $\tau$. For the second fix $z$ visited by a failing start. Then $z$ fails too. For large $X$, $k_z\le w$. Combining (2) and (3) gives
$$
 4S_t(n)=4S_\tau(n)+4S_{t-\tau}(z)>
 -12w+t-\tau-5k_z\ge t-ck-18w .
$$
Failure of this inequality at even one of the indicated times is negligible for each fixed $z$. Section 2 removes the target restriction.

It follows that outside one negligible set, $q<S_t(n)$ is equivalent to failure for every $t,q$ satisfying
$$
            4w\le q,\qquad 4q+18w\le t-ck .               \tag{4}
$$
For example, take $q=(t-ck)/8$ and $w=(t-ck)/64$ when $(t-ck)/\sqrt k\to\infty$. See [uniform separation](../formal/Collatz/BiasLimit.lean).

The one-sided certificate uses $q=(t-5k)/4$. For $(t-5k)/\sqrt k\to\infty$ take $w=\min((t-5k)/16,k/200)$. Since $c<4.82$, (4) applies and gives (1) at $t=9k$.

## 4. An integer test without forward iteration

Represent each $t$-bit word by $0\le v<2^t$, reading the earliest bit as the most significant. Write $p(v)$ for its number of ones. Form $U(v)$ by starting at zero and, for bit $b_i$ at time $0\le i<t$, replacing the current value by $3^{b_i}U+2^i b_i$. For an orbit word we have
$$
             2^t T^t(n)=3^{p(v)}n+U(v).
$$
The [parity permutation](../formal/Collatz/Parity.lean) and [affine identity](../formal/Collatz/DigitParity.lean) show that the representative of $v$ lies in $[1,X]$, for $X<2^t$, exactly when
$$
               1\le -3^{-p(v)}U(v)\bmod 2^t\le X.           \tag{5}
$$
Here the residue is the least nonnegative representative. In particular the zero word is excluded. [Lean](../formal/Collatz/BiasWords.lean) proves the counting identity for any restriction on $p$.

Let $B_k$ be the number of words of length $9k$ with $p(v)>5k$ satisfying (5) for $X=2^k-1$. Then $B_k/(2^k-1)\to1-h$. By the [density equivalence](CollatzNaturalDensity.md),
$$
 \text{Collatz}\quad\Longleftrightarrow\quad
 \forall d,K\in\mathbb N\ \exists k\ge K:\ d B_k<2^k-1 .
$$
A binomial upper tail for *all* $2^{9k}$ words would be too large compared with $2^k$. The restriction (5) is essential.

The [independent decoder](../checks/verify_bias.py) recovers the representative by modular inversion and compares with forward iteration for all 524,287 words of lengths 0 through 18. It also checks selected larger samples and the finite change at 5. See the [recorded counts](../checks/results/bias.txt).

\newpage

## 5. Observing only a short block

Let $s=\lfloor ck\rfloor$. For a positive integer $t$ use either of two local statistics,
$$
 \begin{aligned}
 B_t(n)&=2Q_t(T^s n)-t,\\
 P_t(n)&=\#\{0\le j<t:T^{s+j} n\equiv3\bmod4\}.
 \end{aligned}
$$
The first counts the excess of odd over even inputs. The second counts consecutive odd pairs by their starting positions. It is nonnegative and uses one residue test per observation. Both are computed at the same deterministic times for all starts in the sample.

**Theorem.** Let $m=m(X)$ be an integer with $m/\sqrt k\to\infty$. For either $F=B$ or $F=P$, uniformly over all integers $t\ge m$,
$$
       \frac{1-h}{4}-o(1)\ \le\
       \frac{1}{tX}\sum_{n=1}^X F_t(n)\
       \le\ 1-h+o(1).                                          \tag{6}
$$
Moreover, for all but $o(X)$ starts the test $8F_t(n)>t$ gives the correct answer to whether $n$ fails, simultaneously for every $t\ge m$. The decision guarantee is asymptotic. The one-sided certificate in §1 remains useful for individual starts.

**Proof.** Fix $w/\sqrt k\to\infty$ as before. Since $S_j$ changes by one in absolute increment, (3) at any fixed visited target gives $|S_s|\le 5w$ off a negligible set. Apply the reduction in §2. Now, for $t\ge2w$,
$$
 B_t=S_{s+t}-S_s,\qquad
 |B_t|\le9w\ \text{on success},\qquad 4B_t>t-39w\ \text{on failure},
$$
outside one negligible set. Here §3 applies because $s+t\ge ck+w$. See [the block estimate](../formal/Collatz/BiasBlock.lean).

A run of $r$ ones in a binary word gives $r-1$ internal pairs. The number of runs is at most the number of zeros plus one. Consequently $P_t\ge B_t-1$. On a successful path there are no such pairs after hitting 1. By (3) at 1 this gives $P_t\le2w$ off a negligible set. [Lean verifies](../formal/Collatz/BiasDoubles.lean) these counts including the possible pair crossing the last position.

For both statistics $|F_t|\le t$ everywhere. Outside the exceptional set, $|F_t|\le11w$ on success and $4F_t\ge t-44w$ on failure. Taking $w=m/100$ proves the decision claim. For (6) take $w=\eta m$ with small fixed $\eta>0$, average using the exceptional proportion and then let $\eta$ decrease to zero. [The checked proof](../formal/Collatz/BiasAverage.lean) gives the uniform bounds for every prescribed error.

### 5.1. A scan using integers only

Set $t=(\lfloor\sqrt k\rfloor+1)(1+\lfloor\log_2 k\rfloor)$, so $t=o(k)$. Choose the greatest integer $s\le5k$ with $4^s\le4^k3^s$. Taking logarithms gives $s=\lfloor ck\rfloor$. [Lean proves](../formal/Collatz/BiasScan.lean)
$$
 \text{Collatz}\quad\Longleftrightarrow\quad
 \forall d,K\in\mathbb N\ \exists X\ge K:\ d\sum_{n=1}^X P_t(n)<tX.
$$
Only the observed block is short. Computing its first state by direct iteration still takes $s$ steps. The [checker](../checks/verify_short_bias.py) compares the integer rule with 70-digit logarithms at 256 bit lengths. It checks the count against packed parity words and records three lengths for each [example](../checks/results/short_bias.txt).
