# A quantitative overlap bound for two Collatz paths at different rotational lags

Let $T_0(n)$ be $n/2$ for even $n$ and $(3n+1)/2$ for odd $n$, with the same parity formulas for arbitrary integers. Write $\alpha=\log_2 3$, $d=1-\alpha/2$, and $A_i(n)=2e_i(n)-1$, where $e_i(n)$ is the odd-input indicator at step $i$, counting the first step as 1.

**Lag lemma.** Fix $C>0$, let $r\to\infty$ and take $T\le Cr$ and an integer $j\ge C_0\sqrt r$. Put $p=\lfloor\alpha j\rfloor$ or $\lceil\alpha j\rceil$ and $\beta=3^j2^{-p}$. Let
$$
        n_1=\lfloor u+A\rfloor,\qquad n_2=\lfloor\beta u+B\rfloor
$$
for any fixed real $A,B$. Conditional on the fractional part of $u$, assume $\lfloor u\rfloor$ is uniform modulo $2^{p+T}$. Then, for every fixed $D>0$,
$$
 \Pr\left\{\left|\sum_{i=1}^{(T-p)_+} A_{p+i}(n_1)A_i(n_2)\right|
             > C' r^{3/4}\log r\right\}=O_{C,D}(r^{-D}+e^{-c j^2/r}),                \tag{1}
$$
where $C_0=10$ suffices and $C',c>0$ depend only on $C$. This is uniform even in the sizes of $A,B$. For $p\ge T$ the overlap is empty. In particular when $T\asymp r$ the expectation of the absolute value of the displayed sum divided by $T$ is $O_C(r^{-1/4}\log r+e^{-cj^2/r})$, with the lower comparison constant for $T/r$ understood.

The bit exposure is as follows. After fixing the fractional part, the first path uses bits $1,\ldots,T$ of $\lfloor u\rfloor$ in ascending order. The second uses bits $p+1,\ldots,p+T$. At a common bit the product of their current signs is known before the bit is revealed. Both are individually fair because changing the fresh binary suffix adds an odd integer multiple of that change to each state. This statement includes the integer translations arising from either floor. The overlap in (1) is exactly the sum contributing to the off-diagonal conditional covariance. The result can be used simultaneously for any fixed finite collection of first and second paths with different deterministic shifts. Shifts sampled independently of $u$ may be revealed in advance.

## Proof

For a length-$s$ prefix define its count $q$ and intercept $F$ by
$$
 T_0^s(n)=3^q2^{-s}n+F,\qquad
 2^s F=\sum_{a=1}^s e_a 2^{a-1}3^{q-q_a},                            \tag{2}
$$
where $q_a$ is the count through step $a$. Distinct parity words of the same length and count have distinct intercepts on the lattice of mesh $2^{-s}$. Indeed for $q>0$ the least one position is recovered from the binary valuation of $2^s F$. Subtract its term, whose coefficient is $3^{q-1}$, and continue. For $q=0$ there is only one word.

A uniform low-$s$ binary residue makes each word have probability $2^{-s}$. This follows by induction since changing the source by $2^a$ changes the state after $a$ steps by an odd number. It applies to the first path by translation and to the second after conditioning on the first $p$ bits of $\lfloor u\rfloor$, since the multiplier on the remaining suffix is $3^j$. The intercept updates as $F'=(3^e F+e)/2$. Thus $\mathbb E\sqrt{F'}\le\chi\,\mathbb E\sqrt F+1$ with $\chi=(1/\sqrt 2+\sqrt{3/2})/2<1$. The same contraction without the additive term holds for the square root of the slope $3^q2^{-s}$.

For $0\le s\le T-p$ consider the two states after $p+s$ and $s$ steps respectively. Use subscripts 1 and 2 for their counts, intercepts and slopes, and put $k=j+q_2-q_1$. Call a prefix at this time good if
$$
       |q_1-(p+s)/2|+|q_2-s/2|\le dj/4,\qquad
       F_1,F_2,3^{q_2}2^{-s}\le r^M .                                \tag{3}
$$
Here $M=M(D)$ is sufficiently large. With probability $1-O_{C,D}(r^{-D}+e^{-c j^2/r})$ all prefixes at these times are good simultaneously. For the count estimates, on each single marginal path the odd steps have the joint law of independent fair bits. For the count process $Q_a$ of either path, the exponential maximal inequality gives
$$
  \Pr\!\left\{\max_{0\le a\le T}|Q_a-a/2|> dj/8\right\}
        \le 2\exp\left(-\frac{2(dj/8)^2}{T}\right).
$$
Indeed $\exp(\lambda(Q_a-a/2)-a\lambda^2/8)$ is a nonnegative supermartingale for real $\lambda$. Stop at the first one-sided crossing and optimize $\lambda$, using both signs. This avoids any factor of $T$ on the exponential error. The square-root moments and Markov's inequality, summed over the $O_C(r)$ times, bound all the remaining failures by $O_{C,D}(r^{-D})$.

The bounds in (3) at each time depend only on the already exposed bits and the fractional part. They imply
$$
     |k-dj|\le dj/4+1/2,\qquad
     \tfrac d2 j\le k\le 2dj,\qquad
     2^{\lfloor\sqrt r\rfloor}\le3^k\le2^{p+s}                      \tag{4}
$$
for large $r$. Here $2d<1$ and $\alpha d C_0/2>1$.

On (3) the normalized common suffix cancels in the integer
$$
      c=T_0^s(n_2)-3^k T_0^{p+s}(n_1).
$$
In detail,
$$
      c=3^{q_2}2^{-s}(B-\beta A)+F_2-3^k F_1
                  +O(3^{q_2}2^{-s}),                               \tag{5}
$$
with absolute constant since $1/2\le\beta\le2$. For prescribed counts the leading term is fixed. Possible $c$ lie in an interval of length $O(r^M3^k)$. For a prescribed $c$ as well, (5) restricts $F_1$ to an interval of length $O(r^M3^{-k})$. By (2) and the unconditional uniform word probabilities, for fixed $q_1,q_2,c$ the probability of those three values and (3) is at most
$$
        O(r^M3^{-k}+2^{-(p+s)})=O(r^M3^{-k}).
$$
This count uses only the first path and does not assume that the second path is independent of it.

Take $l=\lfloor\sqrt r\rfloor$. For fixed counts and a prescribed residue of $c\bmod2^l$, at most $O(1+r^M3^k2^{-l})$ integers $c$ in the indicated interval are possible. By (4) the probability of these counts, this residue and (3) is $O(r^{2M}2^{-l})$. If $s+l\le T-p$, the next $l$ bits are still fresh. Conditional on the exposed prefix, the first state modulo $2^l$ is uniform. The second state is $3^k$ times the first plus $c$. Thus for any prescribed pair of length-$l$ words, the first fixes a state residue of probability $2^{-l}$ and the pair specifies $c\bmod2^l$ at fixed counts. Summing over the $O_C(r^2)$ count pairs yields
$$
 \Pr\{\text{prescribed two words and (3)}\}
                      \ll_{C,D} r^{2M+2}2^{-2l}.                     \tag{6}
$$

For a pair of independent uniform words the sign products are independent fair signs. By (6) and Hoeffding's inequality, the probability on (3) of an absolute block sum greater than $\sqrt l\log r$ is at most
$$
             O_{C,D}\!\left(r^{2M+2}e^{-(\log r)^2/2}\right).
$$
Apply this at the start of each disjoint full block of $l$ consecutive overlapping bits. There are $O_C(\sqrt r)$ such blocks and fewer than $l$ remaining bits. Sum the word-count error over the full blocks and charge the event that some prefix fails (3) only once, by the preceding maximal bound. Adding the block bounds and the trivial remainder bound proves (1).

For integration on an interval of length $L$ with uniform $u$, discarding its two incomplete periods costs at most $2^{p+T+1}/L$ in probability. Any fixed fractional part is allowed on complete periods. Consequently the lemma applies in particular for $j\le100r$, $T=\lfloor3r/d\rfloor$, $r=x/1000$ and $L=2^{x/2}$ with exponentially small boundary error. This is used in the [four-path estimate](CollatzFourPaths.md), where $j\le2x^{0.55}$ lies in this range for large $x$.
