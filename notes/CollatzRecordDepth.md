# How many odd steps a long Collatz block must contain

The [stride proof](CollatzStrideBound.md) sharpens the results below by counting many short parity words at each crossing. This earlier argument records a different use of separation.

Let $T$ be the shortcut Collatz map. An even input goes to $n/2$ and an odd input goes to $(3n+1)/2$. Count odd inputs before the first visit to 1, stopping at that visit if it occurs. Write $P_B(x)$ for this count through at most $B$ shortcut steps from $x$. The input 1 itself is never counted. Write
$$
 \alpha=\log_2 3,\qquad H_2(x)=-x\log_2x-(1-x)\log_2(1-x).
$$
Let $q_*$ be the unique root in $(0,1/2)$ of
$$
       H_2(q_*)+\alpha q_*=1 ,
       \qquad \xi=1-\alpha q_* .
$$
The left side is strictly increasing there. Numerically $q_*=0.189289624915\ldots$ and $\xi=0.699983042733\ldots<0.70$.

**Theorem.** Fix $\theta>0$. Uniformly over all blocks $I$ of $2^a$ consecutive positive integers, as $a\to\infty$ through integers,
$$
 \max_{x\in I}P_{\lceil(1+\theta)a\rceil}(x)
     \ \ge\
 \left(1+q_*\min\left\{\theta,\frac{\alpha}{\xi}\right\}-o(1)\right)a .      \tag{1}
$$
In particular a horizon of $4a$ forces at least $(1/\xi-o(1))a=(1.428606\ldots-o(1))a$ odd inputs on one path before its first visit to 1, if it ever visits 1.

**Consequences.** Let $D_{\max}(r)$ be the maximum length of a consecutive block that can reach the same value at a common shortcut time with the same count $r$ of odd inputs, allowing all horizons. Let $D_1(r)$ be the maximum length of a consecutive block in which every member reaches 1 using at most $r$ odd inputs, allowing different arrival times and different counts. Then
$$
       \max\{D_{\max}(r),D_1(r)\}
           \le 2^{(\xi+o(1))r}\le 2^{0.70r}                      \tag{2}
$$
for sufficiently large $r$. A common merger does not prescribe the eventual fate. An upper bound for $D_1$ alone would therefore leave a separate issue for $D_{\max}$.

The earlier [paper 287, Theorem 2](https://rstation.ai/problems/collatz/papers/287) gives the general bound $2^{r+1}-1$ on $D_{\max}$ and exact finite results at small $r$. The two-coordinate argument used below is a form of the arithmetic separation in [Weaver, paper 30 v2, Lemma 11.1](https://rstation.ai/problems/collatz/papers/30/v2) and [paper 28 v3, Section 7.3](https://rstation.ai/problems/collatz/papers/28/v3). We include its proof. Record depths are also used in [paper 191 v2](https://rstation.ai/problems/collatz/papers/191/v2). Here the key is to apply separation afresh at each record, so that a single segment of the parity word must distinguish almost every member of a selected progression. The [earlier sparse progression proof](CollatzCapacityUpper.md) gives a weaker saving. The only deep theorem assumed for (1)–(2) is the classical $p$-adic Subspace Theorem. There is no effective onset in this proof.

## 1. Arithmetic separation

For any fixed $\rho>0$ and $\lambda'>1$, the following holds for sufficiently large integers $R$ and positive integers $h,n$ satisfying
$$
                    \rho R\le h<n\le\alpha R .
$$
For every integer $1\le l\le2^h$, the distance to the nearest integer satisfies
$$
              \left\| l3^R/2^n\right\|>2^{-\lambda' h}.           \tag{3}
$$
Suppose to the contrary that an infinite sequence violates (3). With $p$ a nearest integer, put $x_1=l3^R,\ x_2=p2^n$. Both are positive since $2^n\le 3^R$, and
$$
     0<|x_1-x_2|\le 2^{n-\lambda' h},\qquad
        x_2\le 2^{h+1}3^R .
$$
Equality is impossible because $2^n$ cannot divide $l$. Use the [Subspace Theorem as stated by Adamczewski and Bugeaud, Theorem E, page 555](https://annals.math.princeton.edu/wp-content/uploads/annals-v165-n2-p04.pdf#page=9) over $\mathbb Q$, with places $\infty,2,3$. Use forms $X_1-X_2,X_2$ at infinity and the two coordinate forms at 2 and 3. All three pairs have full rank. With $|p|_p=1/p$ at primes,
$$
 \prod_{v\in\{\infty,2,3\}}\prod_{i=1}^2 |L_{i,v}(x)|_v
       \le 2^{n-\lambda'h}2^{h+1}3^R\,2^{-n}3^{-R}
       =2^{1-(\lambda'-1)h}.
$$
The multiplicative projective height $\mathcal H(x)$ is at most the product of the three vector norms and at most $2^{4R}$ eventually, using the Euclidean norm at infinity, the maximum norm at finite places and integrality. Divide by the squares of the three vector norms. The normalized product is at most $\mathcal H(x)^{-2-\epsilon}$ for some fixed $0<\epsilon<1$, since $h\ge\rho R$. Hence the vectors lie on finitely many rational lines. One ratio $x_2/x_1$ must recur on an infinite subsequence, contradicting $0<|1-x_2/x_1|\le2^{-\lambda'h}\to0$. This proves (3).

## 2. A family with a long initial string of odd inputs

Fix $0<q<q_*$. Choose constants
$$
              1<\lambda'<\lambda<\frac{1-\alpha q}{H_2(q)}.      \tag{4}
$$
Take a small fixed $0<\delta<1/4$, set $h=\lfloor\delta a\rfloor$ and $A=a-h$. The members in $I$ congruent to $-1$ modulo $2^A$ are exactly
$$
       z_t=2^A(m+t)-1,\qquad 0\le t<2^h,
$$
for some positive integer $m$. They start above 1 and their first $A$ inputs are odd. After these steps they become
$$
                    Y_t=3^A(m+t)-1 .
$$
There remain $B=\lceil\theta a\rceil+h$ shortcut steps in the horizon. For each path from $Y_t$, write $p(n)$ for the number of odd inputs through $n$ steps and set
$$
        d(n)=n-\alpha p(n),\qquad T^n(Y_t)=2^{-d(n)}Y_t+F(n).
$$
We may continue these formulas through a visit to 1, though we only use the counts before it. With $e_i$ the odd indicator of step $i$ numbered from one,
$$
                 F(n)=\frac12\sum_{i=1}^n e_i\,2^{d(i)-d(n)}.       \tag{5}
$$
This follows by multiplying each added half by the slopes of all later steps. At a record maximum of $d$ we have $0\le F(n)\le n/2$.

Let $n_0=0$. For integers $1\le j\le J$ define $n_j$ as the first $n$ with $d(n)\ge j\lambda h$, if there is one. Here
$$
                 J=\left\lfloor\frac{\alpha A-2}{\lambda h}\right\rfloor .
$$
Take $\delta$ small enough for $J\ge1$ eventually. Since a positive depth increment is exactly one, each such crossing is a record and
$$
                   j\lambda h\le d(n_j)<j\lambda h+1.            \tag{6}
$$
If the path hits 1, then at that visit its depth is at least $\log_2 Y_t\ge\alpha A-1$ by (5). Thus it reaches every one of these records by that visit. No record among the first $J$ requires counting any odd inputs after a first visit.

## 3. Counting the possible parity words between records

Fix $1\le j\le J$ and consider only the indices $t$ for which $n_j\le B$. An encoding of $t$ consists of
$$
  n_{j-1},\quad n_j,\quad p(n_j),\quad
  \text{the parity word for the steps from }n_{j-1}\text{ to }n_j .
$$
This encoding is injective for all large $a$, uniformly in the location of $I$. To see this, put $n=n_j$ and $R=A+p(n)$. At this record $h<n$ and $n\le\alpha R$ by (6) and the definition of $J$. Also $A\le R\le A+B=O_\theta(a)$, so $h\ge\rho R$ for a fixed $\rho>0$ depending only on $\delta,\theta$.

In (5) the part added during the final segment depends only on that segment's word. The earlier part is
$$
        2^{d(n_{j-1})-d(n_j)}F(n_{j-1})
                 \ \le\ (B/2)\,2^{1-\lambda h}.
$$
Consequently, for two indices $t,t'$ with equal encodings, subtracting the integer endpoints gives
$$
        \left\|\frac{(t-t')3^{R}}{2^n}\right\|
                 \le B\,2^{1-\lambda h}<2^{-\lambda'h}
$$
for large $a$. If $t\ne t'$ this violates (3). The estimate is applied to the difference of the two selected starting values. The possibly very large common translation $m$ cancels.

Let $w=n_j-n_{j-1}$ and $s=p(n_j)-p(n_{j-1})$. If $s\le q w$, then
$$
        (1-\alpha q)w\le w-\alpha s
                =d(n_j)-d(n_{j-1})\le\lambda h+1 .
$$
For each $w$, the number of such binary words is at most $2^{wH_2(q)}$ by the binomial entropy bound. The three integers in the encoding range over at most $(B+1)^3$ choices. Thus the number of indices with this sparse segment is bounded by
$$
          (B+1)^3 2^{(\lambda h+1)H_2(q)/(1-\alpha q)}
                                 =o(2^h)
$$
by (4). This count includes every possible choice of the two record times. Since $J=O_{\delta,\lambda}(1)$, all but $o(2^h)$ of the selected members have $s>qw$ at **every** one of the records reached by time $B$. We use one such member. In particular $p(n_j)\ge q n_j$ at each reached record by summing the segment bounds.

## 4. Finishing the count

If this member reaches the last record by $B$, then
$$
        p(n_J)\ge q n_J\ge \frac{q}{1-\alpha q}\,J\lambda h
              \ge \frac{q}{1-\alpha q}(\alpha A-2-\lambda h).
$$
The first inequality gives $d(n_J)\le(1-\alpha q)n_J$, proving the second. The steps through the record precede or end at the first visit to 1 if it exists.

Otherwise it cannot have visited 1 by time $B$. Let $n_i$ be the last reached record, including $n_0$ if needed. Then $d(B)-d(n_i)<\lambda h$. It follows that
$$
     p(B)\ge q n_i+\frac{B-n_i-\lambda h}{\alpha}
                \ge q B-\lambda h/\alpha ,
$$
since $q<1/\alpha$. Adding the initial $A$ odds yields in both cases
$$
 \max_{x\in I}P_{\lceil(1+\theta)a\rceil}(x)
  \ge a+q\min\{\theta,\alpha/(1-\alpha q)\}a-O_{q,\lambda}(h+1).
$$
First let $a$ grow with all parameters fixed. Then send $\delta$ to zero, and finally $q$ up to $q_*$. This proves (1). In particular the separation estimate was used with a fixed positive $\rho$ at every limiting stage.

## 5. Capacities, merger times and fast runs

Put $a=\lfloor\log_2 D\rfloor$ and apply (1) with $\theta=3$ to the first $2^a$ members. For a block reaching 1 with at most $r$ odd steps per member we obtain $r\ge(1/\xi-o(1))a$ directly.

For a balanced merger with common count $r$ at time $b$, if $b\ge4a$, the count through $4a$ on each path is at most $r$. If $b<4a$, translate the whole block by a multiple $2^b l$, $l\ge0$. The first $b$ parities on each member are unchanged. The common endpoint increases by $3^r l$, and we can choose $l$ so that the new endpoint is divisible by $2^{4a-b}$, since $3^r$ is odd. All further inputs through $4a$ are even. Apply (1) to this translated block. Either way $r\ge(1/\xi-o(1))a$. This proves (2), with bounded $a$ harmless. The strict comparison $\xi<0.70$ is checked with rational logarithm enclosures by [the accompanying verifier](../checks/verify_fusion_bounds.py).

There is a stronger bound on the **least possible merger time** $t_{\min}(D)$:
$$
      (1+\alpha/\xi-o(1))\log_2 D\ \le\ t_{\min}(D)
                            \ \le\ \lceil250\log D\rceil .         \tag{7}
$$
Here the leading lower coefficient is $3.26428699\ldots$. The upper bound is the [early merger construction](CollatzFusionProbability.md), with natural logarithm on the right.

To prove the lower bound, we may assume $b\le4a$ since otherwise it already holds. Take the progression $z_t$ from Section 2, all with $A=a-h$ initial odd inputs. A balanced merger cannot occur through step $a$, because the block also contains the two opposite initial parity strings of length $a$. Put $l=b-A>0$. At the common endpoint the remaining $p(l)$ and hence $d(l)$ agree for all these members. By (5),
$$
       2^{d(l)}T^l(Y_t)=Y_t+
                    \frac12\sum_{i=1}^l e_i\,2^{d(i)}.
$$
The left side is independent of $t$. Comparing any $0\le t<2^{h-1}$ with $t'=2^h-1$, nonnegativity forces
$$
       (l/2)\,2^{\max_{i\le l} d(i)}
                    \ge Y_{t'}-Y_t\ge 3^A 2^{h-1}.
$$
Since $h$ is a fixed positive fraction of $a$ and $l\le4a$, every such path reaches the last record $J$ before or at time $l$ for large $a$. Choose one of these indices outside the exceptional $o(2^h)$ set of Section 3 with $\theta=3$. Then $p(n_J)\ge q n_J$ and
$$
             b\ge A+n_J\ge A+
                        \frac{\alpha A-2-\lambda h}{1-\alpha q}.
$$
The same order of limits gives (7). Since the common ordinary time corresponding to a balanced merger is $b+r$, its leading lower coefficient in units of $\log_2 D$ is at least $1+(1+\alpha)/\xi=4.692893\ldots$.

For actual visits let $\tau(x)$ be the ordinary time to first reach 1. A successful path with $s$ odd inputs has
$$
     \tau(x)=\log_2 x+(\log_2 6)s+
           \sum_{y\ {\rm odd\ input}}\log_2(1+1/(3y)).
$$
Thus a run with all members $x\ge X$ first reaching 1 by $\log_2 X+K$ has at most $(\log_2 6)^{-1}K$ odd inputs per member. By (2) its length is bounded above by
$$
                    2^{(\xi/\log_2 6+o(1))K}\qquad(K\to\infty).
$$
For $K=0.1\log_2 X$ this is $X^{0.02707904051+o(1)}$, rounding the bound upward. The same holds for individual deadlines $1.1\log_2 x$ in $[X,2X)$ by adding a bounded amount to $K$. The [polynomial run construction](CollatzPolynomialRuns.md) supplies a positive lower exponent with further preprint inputs. Neither bound gives universal convergence.
