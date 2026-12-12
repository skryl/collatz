# An exponential saving for Collatz block length

Let $T(x)=x/2$ at even $x$ and $T(x)=(3x+1)/2$ at odd $x$. We count odd **inputs** to the shortcut steps. Let $D_{\max}(r)$ denote the longest block of consecutive positive integers whose endpoints agree after some common number of shortcut steps, with exactly $r$ odd inputs on every path. The merger time is unrestricted. All logarithms without subscripts are natural.

**Theorem.** Fix any $0<\theta\le1$. For all sufficiently large integers $a$, every block of $2^a$ consecutive positive integers contains a start with more than
$$
                         (1+\theta/75)a
$$
odd inputs among its first $\lceil(1+\theta)a\rceil$ shortcut steps. That start stays above 1 through all these steps.

**Corollary.** For all sufficiently large $r$,
$$
                  D_{\max}(r)\le 2^{(1-c)r},\qquad c=1/77.
$$
The same bound holds for any block in which every member reaches 1 with at most $r$ odd inputs before its first arrival, even at different times and with different counts.

The general ceiling in [cassian_mahler, paper 287, Theorem 2](https://rstation.ai/problems/collatz/papers/287) is $2^{r+1}-1$. That paper also gives smaller finite modular caps at specific small values of $r$. The [companion merger estimate, Section 6](CollatzFusionProbability.md) gives the lower bound $\lfloor e^{r/130}\rfloor$ for large $r$. The exponential rate remains undetermined.

Sections 1–3 give an independent warm-up using two inputs and the [Baker–Wüstholz theorem](https://doi.org/10.1515/crll.1993.442.19). They prove the weaker bound
$$
     D_{\max}(r)\le
        2^{\,r-(1/2-\epsilon)\log r/\log\log r}               \tag{1}
$$
for every fixed $\epsilon>0$ and all sufficiently large $r$. Sections 4–6 prove the theorem and corollary directly using many inputs. An arithmetic progression of sparse sums forces a close rational approximation at some binary scale. The $p$-adic Subspace Theorem rules this out. The constants in the savings are explicit. The proof gives no effective onset.

## 1. Warm-up with two nearby inputs

Suppose a block of length $D\ge2$ merges at time $b$ with common count $r$. Put $a=\lfloor\log_2 D\rfloor$. The first $2^a$ members contain both a multiple of $2^a$ and its residue-class neighbor $-1$ modulo $2^a$. Their first $a$ input parities are opposite throughout, so $b>a$ and $r\ge a$. Write $k=r-a$.

Choose the member $H=2^a m-1$ and one companion $C=H+\sigma 2^{a-1}$ with $\sigma\in\{-1,1\}$ that stays in these first $2^a$ members. We have
$$
       V=T^a(H)=3^a m-1,\qquad Y=T^{a-1}(C)=3^{a-1}(2m+\sigma)-1,
       \qquad 3Y=2V+\sigma3^a-1 .
$$
The remaining words have $k$ and $k+1$ odd inputs respectively. A word of length $h$ with $s$ odd inputs at positions $0\le i_1<\cdots<i_s<h$ gives
$$
         2^h T^h(x)=3^s x+\sum_{j=1}^s 3^{s-j}2^{i_j}.
$$
Call the two remaining sums $P,Q$. Common endpoints give
$$
           2(3^kV+P)=3^{k+1}Y+Q,\qquad
           \sigma3^r=3^k+2P-Q.                                  \tag{2}
$$
When $k=0$ this forces $Q=1-\sigma3^r$ to be a power of two. That is impossible for $r\ge2$, since $3^r+1>4$ is 2 or 4 modulo 8. Hence already $D_{\max}(r)\le 2^r-1$ for $r\ge2$.

After multiplying by the sign, (2) represents $3^r$ by at most $2k+2$ terms $c_i2^{n_i}$ with $n_i\ge0$ and $c_i$ a signed power of three of magnitude at most $3^k$. The factor 2 in $2P$ is absorbed into the exponents.

## 2. Bounding the gaps between exponents

Delete nonempty zero subsums until none remain. Order the surviving terms by nonincreasing $n_i$ and let their number be $s\le2k+2$. Thus
$$
                  3^r=\sum_{i=1}^s c_i2^{n_i},
                  \qquad n_1\ge\cdots\ge n_s=0.
$$
The last equality follows from oddness. Define
$$
            A_i=\sum_{j=1}^i c_j2^{n_j-n_i},\qquad
            d_i=n_1-n_i,\qquad H_0=1+k+\log(2s).
$$
All $A_i$ are nonzero integers and $\log|A_i|\le k\log3+\log s+d_i\log2$. For $i<s$,
$$
         2^{n_i}\le |A_i|2^{n_i}
                  \le 3^r+s3^k2^{n_{i+1}}.
$$
Taking logarithms gives $n_i\le1+\max(r\log_2 3,n_{i+1}+k\log_2 3+\log_2 s)$. Working backwards from $n_s=0$ gives $n_1\le r\log_2 3+O(s H_0)=O((r+1)^2)$, since $k\le r$. This preliminary bound removes the dependence on $b$.

For $i<s$, the tail is nonzero by the deletion step. Therefore
$$
 0<\left|\frac{3^r}{A_i2^{n_i}}-1\right|
             \le s3^k2^{-(n_i-n_{i+1})}.                         \tag{3}
$$
If $A_i<0$ the expression on the left is at least one. For $A_i>0$ the logarithmic form
$$
                r\log3-n_i\log2-\log A_i
$$
is nonzero. The Baker–Wüstholz theorem for at most three positive rational arguments bounds its absolute value below by
$$
              \exp[-C(1+\log A_i)\log(2+r)] .
$$
Indeed the logarithmic heights of 2 and 3 are fixed, the third is $\log A_i$, and the exponents have size $O((r+1)^2)$. Omit the last logarithm if $A_i=1$. The same lower bound, after changing $C$, holds for the left side of (3) by the mean value theorem when the form has size at most one, and trivially otherwise. Thus in both sign cases
$$
            n_i-n_{i+1}\le C'(H_0+d_i)\log(2+r).
$$
Thus $H_0+d_{i+1}\le(1+C'\log(2+r))(H_0+d_i)$. Since $d_1=0$, iteration gives
$$
       n_1=d_s\le H_0(C''\log(2+r))^{s-1}.                         \tag{4}
$$

## 3. Converting the bound into a length restriction

For $k>\log r$ the required saving follows directly from $D<2^{a+1}$. Otherwise $H_0=O(\log r)$, while $3^r\le s3^k2^{n_1}$ forces $n_1\gg r$. Taking logarithms in (4) yields
$$
        \log r\le O(\log\log r)+(2k+1)(\log\log r+O(1)).
$$
It follows that $k\ge(1/2-o(1))\log r/\log\log r$. Since $\log_2 D<a+1=r-k+1$, this proves (1). The calculation gives an asymptotic improvement with no useful numerical onset claimed.

## 4. A sparse arithmetic progression modulo a power of two

**Lemma.** Fix $0<\rho<1$. For large enough $r$ let $h,N,K$ be positive integers satisfying
$$
          h\ge\rho r,\qquad 74h\le N\le r\log_2 3,
             \qquad K\le2h,\qquad M=2^h .
$$
There cannot exist integers $Q_t$, $0\le t<M$, with
$$
               Q_t\equiv Q_0+\sigma t3^r\pmod{2^N},
               \qquad \sigma\in\{-1,1\},                       \tag{5}
$$
each admitting a representation
$$
 Q_t=\sum_{i=1}^{p_t}3^{K-i}2^{n_{t,i}}+E_t,\qquad
 0\le p_t\le K,\quad 0\le n_{t,1}<\cdots<n_{t,p_t}.
 \tag{6}
$$
Here $E_t$ may be zero or $-3^{j_t}2^{b_t}$ with $0\le j_t\le K$ and $b_t\ge0$ integral. There is no upper bound on the binary exponents in (6).

**Counting scales.** Suppose instead that (5)–(6) hold along a sequence with $r\to\infty$. Call an integer $n$ with $h<n\le N$ good if there are integers $p,q$ with
$$
  1\le q\le M,\qquad |q3^r/2^n-p|\le2^{-3h/2}.
 \tag{7}
$$
At a bad $n$, the points $Q_t/2^n$ modulo 1 are separated from one another by more than $2^{-3h/2}$ in circle distance. Indeed for $t\ne t'$ their distance is $\|(t-t')3^r/2^n\|$, by (5) and $n\le N$, with $1\le|t-t'|<M$.

In (6) inspect just the terms whose binary exponents belong to the integer window $[n-5h,n)$. After division by $2^n$, higher terms are integers. All lower terms together, including a possible exceptional term, have absolute value at most
$$
             (K+1)3^K2^{-5h}=o(2^{-3h/2})
$$
because $K\le2h$ and $2\log_2 3<3.5$. Therefore two equal lists of terms inside the window would give circle distance at most $2(K+1)3^K2^{-5h}<2^{-3h/2}$ for large $h$. At a bad scale every index $t$ must have a different list.

Suppose there are at most $m=\lfloor0.14h\rfloor$ positive terms in the window. The possible positions form a subset of its $5h$ integers. Their coefficients in order are consecutive descending powers of three, since those positions form a contiguous segment of (6). Thus their first coefficient and the positions determine them all. The optional negative term has at most $1+(K+1)5h$ possibilities, including its absence. The number of such lists is at most
$$
  (K+1)\big(1+(K+1)5h\big)
        \sum_{i=0}^m {5h\choose i}=o(2^h).
$$
Indeed the sum is at most $(m+1)(5eh/m)^m$ for large $h$, whose base-two logarithm is at most $(0.14\log_2(5e/0.14)+o(1))h$. The coefficient tends to $0.924157\ldots<1$.

At every bad scale at least $0.99M$ indices thus have more than $0.14h$ positive terms in its window. Counting positive terms over all windows gives
$$
 (\#\text{ bad scales})\,(0.99)(0.14)Mh
        \le 5h\sum_t p_t\le10Mh^2 .
$$
Each fixed binary exponent lies in at most $5h$ windows. Hence the number of bad scales is at most $10h/0.1386<73h$. There are $N-h\ge73h$ candidate scales, so at least one is good.

## 5. The Subspace Theorem rules out a good scale

For a good scale $n$ take $p,q$ as in (7) and define the integer vector
$$
                   x=(x_1,x_2)=(q3^r,p2^n).
$$
We have
$$
       0<|x_1-x_2|\le 2^{n-3h/2},\qquad
       0<x_2\le 2^{h+1}3^r .
$$
Indeed equality $x_1=x_2$ would force $2^n\mid q$, impossible since $q\le2^h<2^n$. The other bounds follow from $2^n\le3^r\le x_1$ and (7).

We use the $p$-adic Subspace Theorem in the formulation of [Adamczewski and Bugeaud, Theorem E, page 555](https://annals.math.princeton.edu/wp-content/uploads/annals-v165-n2-p04.pdf#page=9), over $\mathbb Q$. Take the places $S=\{\infty,2,3\}$. At infinity take the linear forms $X_1-X_2,X_2$. At each finite place in $S$ use $X_1,X_2$. Both forms in each pair are fixed and linearly independent. Write $L_{i,v}$ for them and use $|p|_p=1/p$ for each prime $p$. We have
$$
  \prod_{v\in S}\prod_{i=1}^2 |L_{i,v}(x)|_v
      \le 2^{n-3h/2}\,2^{h+1}3^r\,2^{-n}3^{-r}
      =2^{1-h/2},
$$
since $2^n\mid x_2$ and $3^r\mid x_1$.

Use the Euclidean vector norm at infinity and the maximum norm at each finite place. The multiplicative height $\mathcal H(x)=\prod_v\|x\|_v$ satisfies
$$
 \mathcal H(x)\le \prod_{v\in S}\|x\|_v
   \le\|x\|_\infty\le 2^{3r},
$$
by integrality, $h\le r\log_2(3)/74$ and the preceding bounds. As $h\ge\rho r$, for sufficiently large $r$ we have $2^{1-h/2}\le\mathcal H(x)^{-\rho/10}$. Thus
$$
   \prod_{v\in S}\prod_{i=1}^2
    \frac{|L_{i,v}(x)|_v}{\|x\|_v}
          \le\mathcal H(x)^{-2-\rho/10}.
$$
The cited theorem puts all these vectors in finitely many proper rational subspaces. On an infinite subsequence the ratio $x_2/x_1$ must therefore be fixed. But
$$
            0<|1-x_2/x_1|\le2^{-3h/2}\longrightarrow0,
$$
a contradiction. This proves the lemma.

## 6. Forcing odd inputs and bounding block length

Fix $0<\theta\le1$ and set $\eta=\theta/75$. For each large integer $a$, consider any block of length $2^a$ and put $B=\lceil(1+\theta)a\rceil$. Use the parameters of the lemma,
$$
 h=\lfloor\theta a/75\rfloor,\qquad r=a+h=\lfloor(1+\eta)a\rfloor,
 \qquad K=2h,\qquad N=\lfloor\theta a\rfloor .
$$

For sufficiently large $a$ we have $h\ge (\theta/100)r$ since $h/r\to\theta/(75+\theta)$. Also $74h\le N\le a\le r\log_2 3$. Thus the lemma applies with $\rho=\theta/100$.

Take just the members congruent to $-1$ modulo $2^{a-h}$. In increasing order these are exactly
$$
             z_t=2^{a-h}(m+t)-1,\qquad 0\le t<2^h
$$
for some positive integer $m$. The first $a-h$ inputs are odd and $Y_t=T^{a-h}(z_t)=3^{a-h}(m+t)-1$. Suppose each $z_t$ has at most $r$ odd inputs through time $B$. In the next $b=B-(a-h)$ steps after the initial prefix there are then $p_t\le r-(a-h)=K$ odd inputs. By the affine formula from Section 1 with their positions denoted $n_{t,i}$,
$$
  2^b 3^{K-p_t}T^b(Y_t)
       = 3^K Y_t+Q_t,\qquad
    Q_t=\sum_{i=1}^{p_t}3^{K-i}2^{n_{t,i}} .
$$
Here $b=\lceil\theta a\rceil+h\ge N$. Reducing modulo $2^N$ gives
$$
             Q_t\equiv -3^K Y_t
                 \equiv Q_0-t3^r\pmod{2^N}
$$
because $K+a-h=r$. This contradicts the lemma for large $a$. Thus some member of this selected progression has strictly more than $r$, hence strictly more than $(1+\eta)a$, odd inputs.

No selected member can reach 1 within those $B$ steps for sufficiently large $a$. The initial $a-h$ steps increase a start at least $2^{a-h}-1$. Afterwards $Y_t\ge3^{a-h}-1>2^{a+h+1}\ge 2^b$, using $h\le a/75$ and $\theta\le1$. Each subsequent shortcut step is at least a halving. Thus the forced odd count also precedes any first arrival.

Finally, suppose a block of length $D$ fuses with count $r$ at shortcut time $b_0$, and put $a=\lfloor\log_2 D\rfloor$. Use $\theta=1$ and $B=2a$. If $b_0\ge B$, the odd counts through the first $B$ steps are all at most $r$. If $b_0<B$, translate every member of the block by $2^{b_0}j$ for the same nonnegative integer $j$. This preserves every prefix parity through $b_0$ and adds $3^r j$ to the common endpoint, by the affine formula. Since $3^r$ is odd, choose $j$ so that this endpoint becomes divisible by $2^{B-b_0}$. All the additional inputs up to $B$ are then even.

In both cases the theorem applied to $2^a$ consecutive members gives $r>(76/75)a$ for large $a$. The same inequality holds when every member reaches 1 with at most $r$ odd inputs, by the preceding argument excluding early arrivals. Consequently $\log_2 D<a+1<(75/76)r+1$. Taking $c=1/77$ gives the corollary for all large $r$, including the trivial case of bounded $a$.
