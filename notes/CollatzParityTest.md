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
