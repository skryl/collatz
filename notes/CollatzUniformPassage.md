# A uniform power bound for late first passages

**Theorem.** Let $C$ be the ordinary Collatz map and $T$ its shortcut, which includes the halving after an odd input. Let $x=\lfloor\log_2 X\rfloor+1$ for integers $X\ge1$. There is an absolute $K>0$ such that for **every** integer barrier $B\ge1$ and every $X\ge1$,
$$
 \#\{1\le n\le X:C^t n>B\text{ for all }0\le t\le256x\}
          \le K X B^{-0.050044}.                                      \tag{1}
$$
The [ordinary-clock theorem](../formal/Collatz/PassageApplication.lean) allows any positive exponent $\eta$ with $2^\eta(0.9659067)<1$, that is, $\eta<0.0500442535\ldots$. In particular for every $d>0$ there is a threshold $B_0$ such that, simultaneously for every $B\ge B_0$ and every $X\ge1$, the exceptional count multiplied by $d$ is strictly below $X$. This applies to arbitrarily slowly growing barriers.

**First landings.** For $R\ge8$, $X\ge 2^R$, let $\tau$ be the first shortcut time at or below $2^R$, possibly zero or infinite. Fix any real $c>1$. For every finite set $A$,
$$
 \begin{aligned}
 &X^{-1}\#\{1\le n\le X:\tau>128x
          \text{ or }(\tau\le128x,\ T^\tau n\in A)\}\\
 &\hspace{25mm}\le K_c\, c^R\left(\rho^R+|A|2^{-R}\right),
       \qquad \rho=0.9659067.
 \end{aligned} \tag{2}
$$
The [Lean proof](../formal/Collatz/PassageUniform.lean) is uniform in $A,R,X$. For any property preserved by forward iteration, take $A$ to consist of the positive integers through $2^R$ with this property. This bounds its frequency in every larger sample. Examples include failure to reach 1 and membership in the basin of a cycle.

The [adaptive estimate](CollatzAdaptiveDescent.md), which sharpens the [earlier finite bound](CollatzFiniteDescent.md), loses a factor of order $x$. We remove it by comparing arithmetic progressions with ordinary samples after they have advanced together. The constants are very large. Neither estimate rules out an individual counterexample.

## 1. Finite ternary digits

Read $n$ fair parity bits in reverse chronological order as $b_1,\ldots,b_n$. Write $p_i=b_1+\cdots+b_i$, $p=p_n$, and
$$
       U_n=\sum_{i=1}^n b_i3^{p_{i-1}}2^{n-i},\qquad V_n=2^{-n}U_n .
$$
If the word comes from a start $y$ then $2^n T^n y=3^p y+U_n$. At fixed $n,p$, the numerator $U_n$ determines the word. For example its parity gives the final bit, since only that term can be odd. Subtract it, divide by two and repeat with the remaining count. [Words](../formal/Collatz/DigitWord.lean) · [Parity permutation](../formal/Collatz/DigitParity.lean)

A [test of digit $h$](../formal/Collatz/Digit.lean), numbering from zero, is a real function $f$ on nonnegative integers of period $3^{h+1}$ with $|f|\le1$ and
$$
          f(z)+f(z+3^h)+f(z+2\cdot3^h)=0.
$$
It can depend on every lower digit. For an offset $j\ge0$, define
$$
  b_n(p,j)=\sup_f|\mathbb E[\mathbf1_{\{p_n=p\}}f(U_n)]|,
       \qquad D_n(j)=\sum_{p=0}^n b_n(p,j),
$$
where the supremum uses tests of digit $p+j$. Retaining the count matters in the progression comparison below. We have $b_n(p,j)\le\Pr(p_n=p)$ and $D_n(j)\le1$.

**Product bound.** Split into independent blocks of lengths $m,n$ with counts $a,b$. The full numerator is $2^n U_m+3^a U'_n$. For a test of digit $a+b+j$, fix $U_m$ and average over the right block, including its count indicator. The absolute value is at most $b_n(b,j)$, by pulling the test back along the translation and the factor $3^a$. As a function of $U_m$ this average is periodic and centered at digit $a+b+j$, because $2^n$ permutes the three possible top digits. Applying the left block estimate after rescaling, then summing the counts, gives
$$
         D_{m+n}(j)\le\sum_{b=0}^n D_m(b+j)b_n(b,j)\le D_n(j).      \tag{3}
$$
The shift by $b$ is essential. The [finite check](../checks/results/digits.txt) includes a case where omitting it would require $81\le80$. [Product proof](../formal/Collatz/DigitProduct.lean)

## 2. Controlling a range of digits

For integers $L\ge3$, $n\ge L^{10}$ and $10k\le n$, we claim
$$
                        \sum_{j<k}D_n(j)\le25n/L.                    \tag{4}
$$
Discard counts outside
$$
               S=\{p:0\le p\le n,\ |2p-n|\le\lfloor n/L^4\rfloor\}.
$$
Their mass is at most $1/L$ by the [second moment](../formal/Collatz/DigitMass.lean) $\mathbb E(2p_n-n)^2=n$. Also discard $V_n>L^2$. Prepending a fair bit replaces $v$ by $v/2$ or $(1+3v)/2$. The sum of the two square roots is at most $1+(39/20)\sqrt v$, so $\mathbb E\sqrt{V_n}\le20$ and the [second discarded mass](../formal/Collatz/DigitReal.lean) is at most $20/L$. Together the losses cost at most $21k/L$.

Choose tests $f_{p,j}$ with their signs chosen to approach the separate suprema. Put $F_p=\sum_{j<k} f_{p,j}$. Summing over one full period eliminates every mixed product by centering on the higher digit. Padding to complete periods proves the [orthogonality estimate](../formal/Collatz/DigitMoment.lean)
$$
                  \sum_{0\le z<M} F_p(z)^2\le (M+3^{p+k})k .
$$
For $p\in S$ we have $8(p+k)\le5n$ and $3^5\le2^8$, hence $3^{p+k}\le2^n$. By injectivity the sum of $F_p(U_n)^2$ on the retained words at count $p$ costs at most $3L^2 2^n k$. Use
$$
                   2nL |F_p|\le n^2+L^2 F_p^2
$$
and sum, dividing by $2^n$. The right side costs at most $n^2+3|S|L^4 k\le7n^2$. Thus retained words cost at most $4n/L$. Restoring the discarded terms and taking the suprema proves (4). [Truncation](../formal/Collatz/DigitTruncate.lean) · [Typical counts](../formal/Collatz/DigitTypical.lean) · [Suprema](../formal/Collatz/DigitAverage.lean)

## 3. A variable block between two fixed blocks

Fix $N\ge r+n+l$. For each $0\le t\le l$, take a final block of $n$ bits, preceded by $t$ bits, preceded in turn by $r$ bits. Ignore the unused initial bits by (3). Condition on the counts $b$ in the final block and $s$ in the middle one. Applying (3) twice gives the bound
$$
  D_N(j)\le\sum_{b=0}^n b_n(b,j)\sum_{s=0}^t
            \Pr(p_t=s)D_r(s+b+j).
$$
For any fixed $s$, $\sum_{t=0}^l \Pr(p_t=s)\le2$, by the fair binomial recurrence. Summing in $t$ and interchanging the finite sums gives
$$
   (l+1)D_N(j)\le 2D_n(j)\sum_{i=0}^{n+l+j}D_r(i).
$$
Take $r=96n$, $l=n$, $j<n$. The sum contains at most $3n$ terms, so (4) applies. For $N\ge100n$ the cost is $D_N(j)\le(4800/L)D_n(j)$. Repeating with the same $j,L$ gives the [power bound](../formal/Collatz/DigitIteration.lean)
$$
  D_N(j)\le (4800/L)^d
   \quad (L\ge3,\ n\ge L^{10},\ j<n,\ N\ge100^d n).                \tag{5}
$$
The word length is fixed throughout each [average over the middle block](../formal/Collatz/DigitSpacer.lean). No independence of the different cuts is assumed.

## 4. An exact progression comparison

For $0\le b<3^g$, $M\ge1$ and any $0\le f\le1$, [Lean proves](../formal/Collatz/DigitTransfer.lean)
$$
 \left|
 \frac{\sum_{i<2^t M} f(T^t(b+3^g i))}{2^t M}
 -
 \frac{\sum_{y<3^g 2^t M} f(T^t y)}{3^g 2^t M}
 \right|\le\sum_{j<g}D_t(j).                                        \tag{6}
$$
Here and below sums without a displayed lower endpoint start at zero. We extend $T$ by $T(0)=0$.

The exact endpoint convention is useful. For $y<2^t q$,
$$
                      T^t y<3^{p_t}q.
$$
Indeed, the first step puts an even input below $2^{t-1}q$ and an odd input below $3\cdot2^{t-1}q$. Apply induction. Write $i=u+2^t z$ with $u<2^t$. As $u$ varies, the parity word of $b+3^g u$ is uniform by oddness of $3^g$ and the parity bijection. Its endpoint is exactly the least nonnegative solution $v$ of
$$
          2^t v\equiv U_t+3^p b\pmod{3^{p+g}},\qquad p=p_t.
$$
Lifting by $z$ gives the entire progression $v+3^{p+g}z$ for $0\le z<M$. Thus the first average in (6) is an expectation of $H_p(U_t+3^p b)$, where $0\le H_p\le1$ is periodic modulo $3^{p+g}$. There is no boundary error in this [row identity](../formal/Collatz/DigitSample.lean).

The second average further averages $b$ over all residues. To compare them at fixed $p$, average out the extra $g$ ternary digits one at a time from the top. At level $p+j$ the difference of consecutive conditional averages is a centered test of that digit with absolute value at most one. Translation by $3^p b$ preserves the test requirements. Sum the [telescoping bounds](../formal/Collatz/DigitMix.lean) over $p$ to obtain (6).

## 5. The descent recursion

Let $F_s(y)$ be one if $y>0$ and either the orbit has not crossed by time $s$ or its first crossing lands in $A$. Set it to zero otherwise. Write $P_s(N)$ for its average over $0\le y<N$. For $y\ge 2^{R+t}$, all values before step $t$ strictly exceed $2^R$, so $F_{s+t}(y)=F_s(T^t y)$. Thus shifting the clock by $t$ on a prefix has [absolute cost](../formal/Collatz/PassageShift.lean) at most $2^{R+t}/N$.

Suppose $2^{x-1}\le N\le 2^x$, $k\ge32$ and $R+t+2k+1\le x$. Put
$$
            M=\lfloor N/2^{k+t}\rfloor\ge 2^{R+k},
       \quad x'=x-\lfloor k/32\rfloor,\quad s=128x-k-t .
$$
Assume $P_{128x'}(Y)\le B_*$ whenever $2^R\le Y\le2^{x'}$, with $B_*\ge0$. We claim
$$
  P_{128x}(N)\le B_*+3\cdot2^{-k}
          +\sum_{j<k}D_t(j)+(99/100)^k .                           \tag{7}
$$
Dropping the incomplete final block of length less than $2^{k+t}$ and shifting forward $k+t$ steps cost at most $2\cdot2^{-k}$ together. Split the remaining starts by their residue $u$ modulo $2^k$. At time $k$, each row is exactly $b+3^g i$, $i<2^t M$, with $g$ the odd count and $b=T^k u<3^g$. Apply (6) with $f=F_s$ to compare the shifted row to the shifted ordinary sample of length $Y=3^g 2^t M$. Undo the $t$-step shift on that sample for at most $2^{R+t}/Y\le2^{-k}$. This leaves $P_{s+t}(Y)$, bounded by $P_{128x'}(Y)$ because $s+t\ge128x'$.

When $5g\le3k$ we have $2^{\lfloor k/32\rfloor}3^g\le2^k$, so $2^R\le Y\le2^{x'}$. The other residues have mass at most $(99/100)^k$ by the [parity weight](../formal/Collatz/PassageSlope.lean) $(6/5)^g$, since $(10/9)^5\le(6/5)^3$. On them use the trivial bound one. This proves the [recursive estimate](../formal/Collatz/PassageStep.lean).

## 6. Summing the errors uniformly

Fix a positive integer $a$ and use $t=ck$ in (7), writing $c=100^{10(a+2)}$ locally in this paragraph. For $k\ge3^{10}$ choose $L=\lfloor k^{1/10}\rfloor$. In (5) take $d=10(a+2)$, $n=k$. Since $k<(2L)^{10}$, the entire error in (7) is at most $C/k^{a+1}$ with, for instance,
$$
        C=4[100(a+2)]^{a+1}+9600^{10(a+2)} .
$$
For the other terms the [power estimate](../formal/Collatz/PassagePower.lean) uses $(m+1)(99/100)^m\le100$ at $m=\lfloor k/(a+2)\rfloor$.

Let $V\ge R$ be above a constant depending only on $a$. For $x>2V$ choose $k=\lfloor x/(4(c+2))\rfloor$. The [schedule](../formal/Collatz/PassageBudget.lean) ensures $V\le x'<x$ and that (7) applies, with
$$
       C k^{-a-1}\le D\big((x')^{-a}-x^{-a}\big),
          \qquad D=C[8(c+2)]^{a+1}.
$$
Indeed the difference is at least $x^{-a-1}$ for $a\ge1$. At ranks at most $2V$ the [finite bound](../formal/Collatz/PassageBase.lean) gives, for $2^R\le N\le2^x$,
$$
      P_{128x}(N)\le
      17\,920\,000(256V+1)(R+33)(\rho^R+|A|2^{-R})=:B_V .
$$
Here use the smallest binary prefix covering the sample, of size at most $2N$. Strong induction for $x\ge V$ gives
$$
             P_{128x}(N)\le B_V+D(V^{-a}-x^{-a}).
$$
When $x>2V$ but $N<2^{x-1}$ use the previous rank directly, since the event decreases with the deadline. Otherwise use (7) and the difference bound. For $x<V$ the initial bound suffices. This proves the [uniform estimate](../formal/Collatz/PassageUniform.lean) $B_V+D V^{-a}$.

Return to any prescribed $c>1$ from (2). Choose $1<d<c$, take $a$ with $d^a\ge2$ and set $V=V_0+R+\lceil d^R\rceil$, with $V_0$ sufficiently large in terms of $a$. Then $V=O_c(d^R)$, $V^{-a}\le2^{-R}$, and $(R+33)d^R=O_c(c^R)$. Taking $N=X+1$ and $x=\lfloor\log_2 X\rfloor+1$ costs at most a further factor two. This proves (2).

Set $A=\varnothing$ to obtain an upper fraction $O_r(r^R)$ for every $r>\rho$. Ranks below eight cost only a change of constant, and for $X<2^R$ the exceptional set is empty. For any $\eta>0$ with $2^{-\eta}>\rho$, use $r=2^{-\eta}$ and $R=\lfloor\log_2 B\rfloor$. Each shortcut step takes at most two ordinary steps. This gives (1), with $12511/250000=0.050044$ admitted by the [integer comparisons](../formal/Collatz/AdaptivePower.lean). The [finer conversion](CollatzFiniteCoverage.md) shortens the ordinary deadline to $\lfloor3968x/19\rfloor$.

## 7. Relation to prior work and verification

The first-passage decomposition builds on [Shaik](https://doi.org/10.5281/zenodo.22525724). The use of a base range followed by a recursion to remove the endpoint loss follows [Nashida](https://doi.org/10.5281/zenodo.22986671). His Theorem 1.1 gives a uniform bound with exponent about $3.5\cdot10^{-6}$ for staying above a fixed barrier forever. Here (1) improves that particular exponent, counts misses by a finite deadline, and has a short proof from finite words. This comparison does not assert priority among all manuscripts or formalizations.

The digit proof is related to [Leen's work on tilted Syracuse laws](https://doi.org/10.5281/zenodo.23268832) and to [Weaver and Wren, Theorem 6](https://rstation.ai/problems/collatz/papers/48/v2). The Lean argument uses the sum of centered test discrepancies and a second moment on complete ternary periods. It proves its inputs directly. The [progression note](CollatzProgressions.md) studies other parameter ranges using synchronization. Our comparison (6) only needs an extremely small fixed ratio of $g$ to $t$ for each requested power.

The [audit](../formal/Audit.lean) restates the ordinary map, first-landing condition and clocks. The [independent enumeration](../checks/verify_digits.py) checks the finite word identities, shifts, discrepancies and row equality including 194,400 exact row checks. [Output](../checks/results/digits.txt) · [Proof map](../formal/README.md) · [Plan 006](../plans/006-binary-blocks-and-uniform-descent.md)
