# Four successive decreases of a Collatz count gap

Use the shortcut map $T$, which halves even inputs and sends odd $x$ to $(3x+1)/2$. At a positive gap $i$ in accumulated odd counts, write the ordered states as $x,3^i x+c$, with the lower count first. Use fresh fair bits while the parities agree. Whenever they differ, choose the bit that decreases the gap by one. The following estimate is for two fixed representatives, conditional on any entry history with fresh future bits and any integer offset $c$.

**Bound.** For $K=\lceil(\log N)^4\rceil$ and $K\le g\le N$, let $S_K$ be the shortcut time to decrease the gap from $g$ to $g-K$ under this rule. Uniformly in the entering state,
$$
 \mathbb E S_K\le\frac{1931}{512}K+O(\log N),\qquad
 \Pr(S_K>3.78K)\le \exp(-\Omega((\log N)^{4/3})).
$$
Here $1931/512=3.771484375$ and unmarked logs are natural. For $0\le g<K$, the same tail bound applies to the time to reach zero, keeping the threshold $3.78K$. The rule makes the counts equal at gap zero. They may still have different values. A fair pause to address equal counts is a separate operation.

## 1. One pair of levels

For even $c$ the gap holds and the two equally likely new offsets are
$$
         c/2,\qquad (3c+1-3^i)/2 .
$$
For odd $c$ the chosen move sends the gap to $i-1$ and the offset to $(c-3^{i-1})/2$. These formulas follow by applying $T$ to both entries. They agree with [Leen, Proposition 2.1 and Lemma 2.4](https://doi.org/10.5281/zenodo.23268751).

Put $e_i=\nu_2(3^i-1)$ and $w(i)=2+e_i$, where $\nu_2$ denotes the exponent of 2 and $\nu_2(0)=\infty$. Then $e_i=1$ for odd $i$ and $e_i=2+\nu_2(i)$ for even $i$, by repeated squaring. Below $e_i$ every hold decreases the valuation by one. At or above $e_i$ exactly one bit lowers it to $e_i-1$, the other keeping it at least $e_i$. Thus the full time spent at level $i$, including the final move, is stochastically bounded by $e_i+G$, where $\Pr(G>j)=2^{-j}$ for integers $j\ge0$. Its conditional expectation is at most $w(i)$.

For even $i$, whenever there is a hold, the final hold starts at valuation one. Writing its input as $2u$ with $u$ odd, the two moving offsets are $u$ and $3u-(3^i-1)/2$. They differ by 2 modulo 4 since $e_i\ge3$. Hence the entering offset at $i-1$ is odd with probability $1/2$. Its expected cost there is at most $(1+3)/2=2$. With no hold at $i$, the two levels together cost at most $1+3=4$ in expectation. Consequently, from any initial offset $z$ the conditional mean for the successive levels $i,i-1$ is at most
$$
     w(i)+2-f(z),\qquad
 f(z)=\begin{cases}
    3&4\nmid z,\\
    2&4\mid z,\ 8\nmid z,\\
    0&8\mid z .
 \end{cases}                                               \tag{1}
$$
Indeed, for valuations $0,1,2$ the corresponding pair costs are at most $4,4,5$, while $w(i)+2\ge7$.

## 2. The four-level estimate

Group the levels $i,i-1,i-2,i-3$ for $4\mid i$ and $i\ge4$. Use the baseline $w(i)+2+w(i-2)+2$. If the entering offset has valuation below two, the first pair alone saves at least 3 by (1). Otherwise the first level inevitably reaches valuation two before its move. At the first such time write its offset as $4u$ with $u$ odd. The next two holds are fair and occur with certainty. Writing $B=3^i-1$, the four equiprobable moving offsets, with multiplicity, are
$$
     u,\quad 3u-B/4,\quad 3u-B/2,\quad 9u-5B/4 .
$$
For each such $x$ let $y=(x-3^{i-1})/2$ be the offset entering $i-1$.

* For odd $y$ the entering offset at $i-2$ is $z=(y-3^{i-2})/2$. Credit $2f(z)$ units.
* For even $y$ exactly one of $y/2,(3y+1-3^{i-1})/2$ is odd, say $y'$. With probability $1/2$ this first hold is the last. For $z=(y'-3^{i-2})/2$ credit $f(z)$ units. The other branch gets zero credit.

The sum of the four credits divided by 8 bounds the expected saving of the second pair from below. We condition at valuation two solely to estimate this saving. The bound for the first pair is applied at entry, so its time is charged in full. The calculation only needs $x$ modulo 64, $y$ modulo 32 and $z$ modulo 8. Thus it depends on $u$ modulo 64 and $i$ modulo 64, since $3^{64}\equiv1\pmod{256}$.

For $i=4,8,\ldots,64$, the minima of the summed credits over the 32 odd residues $u$ are
$$
 9,\ 3,\ 9,\ 7,\ 6,\ 7,\ 10,\ 6,\ 9,\ 3,\ 9,\ 7,\ 8,\ 6,\ 12,\ 6 .
$$
The [integer verifier](../checks/verify_four_levels.py) computes them directly from the two hold formulas. Every minimum is at most $24$, so the initial valuation below two also satisfies the resulting bound. The guaranteed savings sum to $117/8$ per 64 consecutive aligned levels.

## 3. Summation and the tail

Decompose the descending levels into aligned groups of four and at most six ungrouped edge levels. Use $w(i)$ singly at the edges. For a full even-odd pair the baseline is $6+\nu_2(i)$. The sum of valuations over any interval of $k$ positive integers through $N$ is at most $k+\log_2 N$, by counting multiples of powers of two. Thus over any $k\le K$ consecutive levels the conditional expectation bounds, summed at their group entries, are at most
$$
          4k-\frac{117}{512}k+O(\log N)
               =\frac{1931}{512}k+O(\log N).
$$
Partial periods of the credit table change the sum by an absolute constant.

Let $k=\min(g,K)$ and truncate each group duration, including singletons, at $U=\lceil(\log N)^{4/3}\rceil$. Each level has $e_i\le2+\log_2 N$. By the geometric estimate of Section 1, the probability of any truncation is at most $4K\,2^{-\lfloor U/4\rfloor+2+\lceil\log_2 N\rceil}$. Center each truncated duration by its conditional expectation at group entry, retaining the actual untruncated group boundaries. This gives martingale differences bounded by $U$. Truncating only decreases the conditional means. For large $N$ their sum is at most $3.776 K$. Azuma's inequality bounds the probability that the centered sum exceeds $0.004 K$ by
$$
              \exp\left(-\frac{(0.004)^2 K}{2U^2}\right).
$$
Both errors are $\exp(-\Omega((\log N)^{4/3}))$, proving the claim. The estimate can be applied to a proposed uninterrupted pair run at a stopping time. An actual interruption shortens that run. Conditioning on the absence of future interruptions is unnecessary.
