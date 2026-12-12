# How sparse can the residuals at ternary cuts be?

Sections 1–2 give an elementary estimate. Section 3 gives the sharper [Lean bound](CollatzCleanRuns.md). Sections 4–7 are paper arguments for sharpness, larger depths and the weight of possible escaping starts. [Numerical checks](../checks/results/residual_bounds.txt)

Use the shortcut map $T$, and write $Q_k(n)$ for the number of odd inputs in its first $k$ steps. At the cut $r=\lceil2^k/3^a\rceil$ in $[0,2^k)$ call $(y,s)$ **shared** if $(T^k n,Q_k(n))=(y,s)$ is attained on both sides $n<r$ and $n\ge r$. Here $k\ge0$ and $a\ge1$ are integers. See [the translation formula](CollatzTranslationCost.md), §6, and [the residual plan](../plans/021-shared-endpoint-residuals.md).

For integers $A,U\ge1$ let $N(A,U)$ count distinct pairs $(u,w)$ of integers with
$$
         0\le u\le U,\qquad w>2,\qquad
         (3^u+w,a+u)\text{ shared for some }1\le a\le A
                                      \text{ and some } k\ge0.
$$
Thus we take the union over **all** bit lengths, counting each pair only once.

**Theorem 1.** Suppose all positive starts below $M\ge2$ are known to reach 1, with $M$ an integer. There is a finite $C_M$ independent of $A,U$ such that
$$
     N(A,U)\le C_M+\frac{96}{M+2}
                         (2U+A+2\cdot3^{A-1}).                     \tag{1}
$$
In particular for every $A=A(U)$ with $3^A=o(U)$,
$$
          \limsup_{U\to\infty}\frac{N(A,U)}{U}
                         \le\frac{192}{M+2}.                       \tag{2}
$$
One may take $M=2^{35}$ by [the finite descent check](CollatzSimpleCorrection.md), §4, making this last bound less than $5.59\cdot10^{-9}$. The value $M=8194$ from the [small-range proof](../formal/Collatz/PhaseFloor.lean) already gives less than $.0235$. Later we give a refinement. Even the limsup in (2) bounds the upper density of **counts** $u$ that support any residual above 2 for any fixed finite set of cuts. Thus these counts cannot cover every sufficiently large integer. Their possible positive density, however small, is not excluded.

## 1. A probability bound for inverse offsets

For $A\ge0$ assign to a residue $y\bmod3^A$ the number $B_A(y)$ defined as follows. From $y$ take up to $A$ inverse moves $x\mapsto(2^e x-1)/3$ with $e$ any positive integer, requiring integrality at each step. Equivalently work modulo successively lower powers of three. The last state need not be a unit. Take the supremum of the offsets
$$
                B(v)=\sum_{i=1}^{|v|}3^{i-1}2^{-S_i},\qquad
                S_i=e_1+\cdots+e_i ,
$$
over all these words $v$, including zero for the empty word. Necessarily $B_A(y)\le(3/2)^A-1$. For a uniform residue put $P_A(z)=\Pr(B_A(y)>z)$. We claim
$$
                       P_A(z)\le\frac{64}{(z+3)^2}\quad(z\ge0).   \tag{3}
$$

The assertion is trivial at $A=0$ or $z\le5$. Each specified first exponent $e$ is legal on a fraction $1/3$ of all residues, giving a uniform child modulo $3^{A-1}$. Summing over $e$ and using induction, for $A\ge1$ and $z\ge5$,
$$
 P_A(z)\le\frac13\sum_{e\ge1}P_{A-1}((2^e z-1)/3)
       \le64\sum_{e\ge1}\frac{3}{(2^e z+8)^2}
       \le\frac{64}{(z+3)^2}.
$$
Indeed the sum after the first two terms is at most $1/(16z^2)$. With $t=z-5$ the difference
$$
 \frac1{(z+3)^2}-\frac3{(2z+8)^2}-\frac3{(4z+8)^2}-\frac1{16z^2}
 =\frac{3(t^5+28t^4+293t^3+1366t^2+2456t+332)}
           {4(t+5)^2(t+7)^2(t+8)^2(t+9)^2}
$$
is nonnegative. This proves (3). All bounds apply directly to finite tests. In particular the first sum can be truncated at any exponent beyond which the argument of $P_{A-1}$ exceeds $(3/2)^{A-1}$.

## 2. Reducing the whole union to a single periodic test

Take a left occurrence of a counted pair and stop just after the $a$-th odd departure. Denote the state by $Y$ and the remaining time by $j$. Reversing the first $k-j$ steps with successive gaps as in §1, including padding by initial even steps as needed, gives
$$
               n=2^{k-j}3^{-a}(Y-B(v)),\qquad |v|=a .
$$
Thus $Y-2^j<B(v)$. Put $z=Y-2^j$. The first $j$ parities of $Y$ and $z$ agree even if one extends $T$ to all integers. The affine formula gives
$$
        T^jY=3^u+T^j z,\qquad Q_j(z)=u,\qquad T^j z=w .
$$
Nonpositive integers stay nonpositive under $T$, so $z>0$. In particular
$$
        z<(3/2)^A-1,\qquad B_A(z+2^j)>z.                           \tag{4}
$$
Here only the left occurrence was needed.

The pairs from $z<M$ cost a finite constant $C_M$, for instance the sum of first visit times to 1 over these positive starts, since $w>2$. For $z\ge M$, the bound $T(v)\le 2v$ at odd positive $v$ gives
$$
                     1\le w\le 2^{2u-j}z .
$$
Hence $j<2U+A$ by (4). For each fixed $z$, every $j$ specifies just one $(u,w)$ regardless of $a,k$. The last condition of (4) is periodic in $j$ with period $P=2\cdot3^{A-1}$. Over a complete period $2^j$ runs through all units modulo $3^A$, by repeated cubing from $v_3(4-1)=1$. Translation by $z$ therefore bounds the successful fraction by $\tfrac32P_A(z)$. Rounding to full periods and summing (3) gives
$$
 N(A,U)-C_M
    \le (2U+A+P)\sum_{z\ge M}\frac{96}{(z+3)^2}
    \le \frac{96}{M+2}(2U+A+P),
$$
as required. The proof works on any interval of counts if $j$ is also constrained to a known interval. Without a time constraint, a long block of even steps on a single orbit may give many different residuals at just one count.

## 3. A uniform improvement verified in Lean

For the strongest Lean bound see the [later envelope](CollatzInverseEnvelope.md), which accounts for overlap between odd gaps. The [survival proof](CollatzResidualWalk.md) combines it with a forward restriction.

The [finite bound](CollatzCleanRuns.md) uses the following sharper form of (3), with the strict inequality inside $P_A$ as before.
$$
             P_A(x)\le\min\left(\frac23,\frac{150}{(4x+9)^2}\right)
                     \qquad(x\ge0).
$$
The first bound follows because a nonempty word needs a unit root. It suffices by itself for $x\le3/2$. At $x\ge3/2$ all child thresholds are nonnegative. Apply the same induction as in §1. After division by $150/(4x+9)^2$, set $t=1/(4x+9)$ and put
$$
   F_e(t)=\frac3{(2^e+(23-9\cdot2^e)t)^2}.
$$
Terms with $e\ge6$ sum to at most $1/(32-288t)^2$ by omitting $23t$ and summing the geometric series. On the first term we may also use the cap $2/3$ on the child, yielding $1/(675t^2)$. Thus it is enough to show
$$
   \min\left(F_1(t),\frac1{675t^2}\right)+\sum_{e=2}^5 F_e(t)
                          +\frac1{(32-288t)^2}\le1 .
$$
Use $F_1$ on $[0,1/20]$ and the other term on $[1/20,1/15]$. On each interval the expression is convex as a sum of inverse squares of positive affine functions with positive weights. Its values at $0,1/20,1/15$ are respectively
$$
     1,\quad\frac{31783023379548756451}{31803017789477880000},
     \quad\frac{3013777002099374995}{3582815545762295808}.
$$
This proves the induction. See the [real inequality](../formal/Collatz/CutTailScalar.lean) and the [residue induction](../formal/Collatz/CutTailRoots.lean).

The last step before $Y$ in §2 was odd. Thus the first inverse exponent is one, forcing $Y\equiv2\bmod3$ and
$$
                  B_{A-1}((2Y-1)/3)>(2z-1)/3 .
$$
For $z\equiv2\bmod3$ this is impossible. For either remaining class of $z$, exactly one half of the period passes the first congruence and, conditionally, $(2Y-1)/3$ is uniform modulo $3^{A-1}$. Hence the fraction for this $z$ is at most
$$
             \frac12\frac{150}{(4(2z-1)/3+9)^2}
                               =\frac{675}{(8z+23)^2}.
$$
For each triple $t,t+1,t+2$, at most two residues contribute. Use
$$
       \frac{1350}{(8t+23)^2}
            \le \frac{225}{4(8t+11)}-\frac{225}{4(8(t+3)+11)} .
$$
Summing over consecutive triples starting at $M$ shows that we may replace the coefficient $96/(M+2)$ in (1) by $225/(32M+44)$.

We can also improve the time allowance to $v_M U+A+O_M(1)$, where $v_M=\log_2(3+1/M)$. As long as a path stays at or above $M$ we may use $3+1/M$ in place of 4 at odd steps. Use this up to the first drop below $M$ or until time $j$ if earlier. At the drop the remaining time is bounded by the largest first-visit time to 1 among the lower positive starts, since $w>2$. The [formal version](CollatzCleanRuns.md) uses the fixed cutoff $8194$ for this time argument and the rational slope $233/147$, valid since $(3+1/8192)^{147}<2^{233}$. For $M=2^{35}$ the right side of (2) can therefore be replaced by $3.244\cdot10^{-10}$.

## 4. The inverse-offset exponent is sharp

We separate what the numerical test can exclude from what depends on the future of the integer trajectory. The order $1/M$ in §3 is **sharp for counting eligible launches**, before requiring their later residuals to exceed two.

For an integer $z\ge1$ with $z\not\equiv2\bmod3$, take $j$ uniformly modulo $2\cdot3^A$. Say $z,j$ pass if at $z+2^j$ there exists an inverse word of length at most $A$ beginning with gap one, ending at a unit and having offset greater than $z$. All intermediate points are necessarily units. The probability is bounded above by $675/(8z+23)^2$ by §3. We prove that, with absolute constants $c,C>0$,
$$
          \Pr(z,j\text{ pass})\ge c z^{-2}
                  \qquad (A\ge C\log(2z)).                       \tag{5}
$$
Here and below $\log$ is natural. Summing for $M\le z<2M$ gives the claimed sharpness for that count. It also gives the reverse order in (3) for uniform roots once $A\ge C\log(2z)$.

### 4.1. Choosing the words

First take $y$ uniform modulo $3^{A+1}$. Each positive word $v$ of length $d\le A$ is legal with terminal unit with probability $2\cdot3^{-d-1}$, by the affine inverse formula. For its prefix of length $i$ use
$$
   N_i=2^{S_i}\sum_{h=1}^i 3^{h-1}2^{-S_h},\qquad
   D_i=3^i2^{-S_i}.
$$
Legality through $i$ requires $2^{S_i} y\equiv N_i\bmod3^i$. At fixed length and total, $N_i$ determines the word. Indeed $N_i-3^{i-1}=2^{e_i}N_{i-1}$ with $N_{i-1}$ odd for $i\ge2$, so the last exponent is recovered and one proceeds inductively.

For large $z$ put
$$
  n=\left\lceil\frac{\log(6z)}{\log3-\frac43\log2}\right\rceil.
$$
Take all integer depths $d$ from $n$ through $n+\lfloor\sqrt n\rfloor$, and set $s_d=\lfloor\log_2(3^d/(6z))\rfloor$. Then $s_d=4d/3+O(\sqrt d)$. At total $S_d=s_d$, $6z\le D_d<12z$ and the last term of the offset alone exceeds $z$.

Give each gap $e\ge1$ probability $3\cdot4^{-e}$ independently. The mean is $4/3$. For some absolute $K$ choose the words at depth $d$ satisfying
$$
 \begin{gathered}
    S_d=s_d,\qquad e_1=1,\\
    S_{d-r}-S_{d-r-l}\le1.4l+.01r+K
            \qquad(0\le r<d,\ 1\le l\le d-r).
 \end{gathered}                                                    \tag{6}
$$
Their probability is $\asymp d^{-1/2}$. Indeed the total has mass $\binom{s_d-1}{d-1}3^d4^{-s_d}\asymp d^{-1/2}$ by Stirling's formula. The maximum atom for any sum of $h\ge1$ gaps is $O(h^{-1/2})$ by the same formula and the adjacent mass ratio $s/(4(s-h+1))$ at total $s$. Conditional on the prescribed total, the first-gap condition has probability $(d-1)/(s_d-1)$, bounded below.

For any interval of $l$ gaps as in (6), the unconditional probability of violating its upper bound is $O(e^{-c_1(l+r+K)})$ by the exponential moment inequality at a sufficiently small fixed positive parameter. Conditioning on the total costs a constant for $l\le d/2$, by the maximum atom on the independent complement. For $l>d/2$ it costs $O(\sqrt d)$, absorbable by decreasing $c_1$. Summing in $l,r$ and choosing $K$ large proves the probability assertion.

Consequently the number of chosen words at depth $d$ is
$$
        \asymp d^{-1/2}4^{s_d}3^{-d}
        \asymp 3^d z^{-2}/\sqrt d .
$$
For every such word and $i=d-r\ge1$, (6) gives
$$
      \frac{N_i}{3^i}
       =\frac13\sum_{l=0}^{i-1}3^{-l}2^{S_i-S_{i-l}}
       \ll 2^{.01r},                                              \tag{7}
$$
since $2^{1.4}<3$. In particular at $i=d$ the multiplicity on a given root is bounded by an absolute constant by (7), the congruence and integer injection. If $E_d$ is the event that at least one chosen word is legal with terminal unit, then
$$
                \Pr(E_d)\asymp z^{-2}/\sqrt n.
$$

### 4.2. Separation across depths

For $d<d'$ in the indicated range set $r=d'-d$. Fix the first $d+1$ trits of $y$, which determine $E_d$. For a word counted in $E_{d'}$ the total after $d$ letters has $O(1+r)$ possibilities, since the last $r$ sum to at most $1.4r+K$. By (7), the congruence and integer injection this leaves $O((1+r)2^{.01r})$ possible prefixes of length $d$. For each, the number of tails of length $r$ is at most $4^{1.4r+K}3^{-r}$. This follows by summing the gap probabilities above, each at least $3^r4^{-1.4r-K}$. The conditional probability that a fixed full word is legal with terminal unit is at most $2\cdot3^{-r}$, by counting the two allowed complete residue classes. Thus
$$
 \Pr(E_{d'}\mid y\bmod3^{d+1})
                 \ll(1+r)(2^{2.81}/9)^r .
$$
This is summable in $r$. Hence $Z=\sum_d\mathbf1_{E_d}$ satisfies $\mathbb E Z\asymp z^{-2}$ and $\mathbb E Z^2\ll z^{-2}$. Cauchy–Schwarz gives $\Pr(Z>0)\gg z^{-2}$.

Every successful root has $y\equiv2\bmod3$, since the first gap is one. For $z\not\equiv2\bmod3$ all these roots have $y-z$ a unit, so restricting $y$ to $z+2^j$ over the stated period multiplies their probability by $3/2$. For the finitely many smaller $z$ one can take any sufficiently long all-one word, legal with terminal unit at the residue $-1$. This proves (5).

## 5. Consequence of a hypothetical failure

If a positive $z$ fails and $z\not\equiv2\bmod3$, there is a periodic set of times $j$ of density $\gg z^{-2}$ with this property. For every $a\ge C\log(2z)$ and every sufficiently large $k$ one obtains the same residual pair
$$
                 (u,w)=(Q_j(z),T^j z),\qquad w>2 .
$$
Precisely, for each fixed $b>\kappa$ where $\kappa$ is the inverse slope of [the finite slope theorem](CollatzFiniteSlope.md), it suffices that $k\ge j+ba+C_b$, with $C_b$ independent of $z,a,j$. A least positive failure satisfies the congruence restriction, since if $z\equiv2\bmod3$ then $(2z-1)/3$ would be a smaller failure.

Indeed take $A=\lceil C\log(2z)\rceil$ large enough for §4 and keep the periodic set from its proof. The witnessing words have total at most $bd+O_b(1)$ at their length $d$. From their terminal units extend to length $a$ using the bounded-offset construction of [the moving cuts proof](CollatzMovingCuts.md), §3, at extra cost at most $b(a-d)+O_b(1)$. This gives offset greater than $z$ at $Y=z+2^j$. From the same $Y$, the first gap can be increased from one by a sufficiently large fixed multiple of six preserving the unit condition. Using a fresh bounded-offset completion then gives a second word of length $a$ with offset below one and the same cost bound. Fill both words by inverse doublings to total $k-j$. All resulting starts are positive, as every integral inverse move sends positive integers to positive integers. They lie below $2^k$ since the witnessing offset forces $z<(3/2)^d-1$ and hence $Y<3^a2^j$, and straddle the required cut by the formula in §2. Continuing from $Y$ for $j$ steps gives the claimed pair.

Distinct times yield distinct pairs. If two endpoints coincide, at least one odd step separates them, since even steps alone strictly decrease positive integers. In particular the number of persistent pairs with $u\le U$ is $\gg U/z^2$ as $U\to\infty$, by taking $j\le U$. It is enough in this assertion to require simultaneous sharing for every $a\ge C\log(2z)$ and every $k\ge U+ba+C_b$. This is a lower bound for **pairs**, not for the number of different counts $u$. The latter still has the bounded-gap lower consequence of the progression construction. The numerical upper bound of §3 is compatible with both conclusions. The sharpness statement of §4 concerns just the offset test without the extra orbit condition, and does not posit a counterexample.

## 6. Larger cuts and the mass of failing launches

Let $E$ be the set of starts not reaching 1 and $\mathcal S$ the subset whose shortcut paths never repeat a state. Suppose the integer $M\ge3$ has the property in Theorem 1. The limiting bound in §3 remains true uniformly for
$$
                     1\le A\le1.0971\log_3 U ,
$$
so the cut period can exceed the count range by a power. More precisely, in this range, with $v_M=\log_2(3+1/M)$, we have
$$
 \limsup_{U\to\infty}\frac{N(A,U)}U
       \le 675v_M\sum_{\substack{z\in E\\ z\not\equiv2\bmod3}}
                           \frac1{(8z+23)^2}
       \le \frac{225v_M}{32M+44}.                                        \tag{R1}
$$
For the count restricted to residuals $w\in\mathcal S$, the first bound holds with $\mathcal S$ in place of $E$. In both cases there is also the estimate
$$
                    \limsup_{U\to\infty}\frac{N(A,U)}{U}
                                    \ll M^{-1-\beta},               \tag{R2}
$$
where $\beta$ is any exponent in the [uniform minimum bound](CollatzDeadline.md), (2). The implicit constant in (R2) depends on that input. It is ineffective at the strongest available exponent.

### 6.1. A bound on long words

Write $p=27/20$ and put
$$
             \lambda=\frac{3^{p-1}}{2^p-1},\qquad
                    \lambda(3/2)^{.0971p}<1 .                       \tag{R3}
$$
For example $3^{7/20}<1.468901$ and $2^{27/20}>2.549121$ by taking twentieth powers. Use $.0971p<1311/10000$ and the integer comparison
$1468901^{10000}3^{1311}<1549121^{10000}2^{1311}$.

Take
$$
   r=\left\lfloor\log_3 U-\sqrt{\log_3 U}\right\rfloor,\qquad
   P=2\cdot3^{r-1}.
$$
For large $U$ we have $r\ge2$ and $P=o(U)$. If $y$ is uniform modulo $3^r$, the expected sum of $(3^r2^{-S_r})^p$ over all words of length $r$ legal from $y$, allowing a nonunit last point, is exactly
$$
       3^{-r}\sum_{e_1,\ldots,e_r\ge1}
               (3^r2^{-\sum_i e_i})^p=\lambda^r.
$$
Indeed each word requires exactly one residue modulo $3^r$. For $y=z+2^j$ with $j$ uniform modulo $P$ the corresponding expectation is at most $3\lambda^r/2$.

Fix $0<\epsilon<1/2$. If a word of length at most $A$ has offset greater than $z$, then its prefix of length at most $r$ obtained by truncation has offset greater than $(1-\epsilon)z$, or else the word has length greater than $r$ and
$$
                     3^r2^{-S_r}(3/2)^{A-r}>\epsilon z .
$$
This follows from the concatenation formula for the offsets and their elementary maximum. In the second case the fraction of $j$ modulo $P$ is at most
$$
          \tfrac32(\epsilon z)^{-p}\lambda^r(3/2)^{p(A-r)_+}
$$
by Markov's inequality. The sum of these bounds over all $z\ge M$ is $o(1)$ by (R3), since $(A-r)_+\le .0971r+O(\sqrt r)$ and $p>1$.


### 6.2. Restricting the sum to failing starts

By §§2–3 the finitely many $z<M$ contribute only $O_M(1)$ pairs. For all others we may use the interval
$$
                       0\le j\le v_M U+A+O_M(1)
$$
by stopping at a first drop below $M$ if present. Thus the cost per unit fraction in any period-$P$ bound, after division by $U$, is at most $v_M+o(1)$. This applies to the negligible second case of §6.1.

In the first case the truncated word begins with exponent one. As in §3, it requires $z\not\equiv2\bmod3$. Its next root is conditionally uniform modulo $3^{r-1}$ given the first congruence, so replacing $z$ by $(1-\epsilon)z$ only in the offset threshold gives the upper fraction
$$
              \frac{675}{(8(1-\epsilon)z+23)^2}.
$$
For fixed $z$ reaching 1 there are at most finitely many eligible times $j$, even over all $A,U$, since $w=T^j z>2$. Thus we can discard all such $z$ in the limiting upper bound. Formally first retain only $z\le Z$, then bound the discarded normalized tail by $O(1/Z)+o(1)$ by summing both cases of §6.1. Send $U\to\infty$, then $Z\to\infty$ and finally $\epsilon\downarrow0$. This proves (R1), using the same grouping by threes as in §3.

When $w\in\mathcal S$, necessarily $z\in\mathcal S$, so the argument applies with the restricted sum. One may then even replace $v_M$ by $\log_2 3$. Indeed each odd factor contributes at most $1/(3T^i z)$ to the natural logarithm of the correction, and the states are distinct. The reciprocal sum through $j$ is at most $1+\log(1+j)$, so $T^j z>2$ and $z<(3/2)^A$ give $j\le(\log_2 3)U+O(\log U)$ in our range.

Finally, for $Y\ge M$ the minimum bound at threshold $M-1$ implies
$$
                    |E\cap[1,Y]|\ll Y M^{-\beta},
$$
since every failing trajectory stays above that threshold. Bounded $M$ is harmless. Summing on successive doublings of $M$ gives $\sum_{z\in E}z^{-2}\ll M^{-1-\beta}$, proving (R2).

## 7. Matching lower bound for the escaping part

Write $N_{\mathcal S}$ for $N$ with the extra condition $w\in\mathcal S$. For any sequence $A=A(U)\to\infty$ in the range of §6,
$$
 \sum_{z\in\mathcal S}\frac1{z^2}
       \ \ll\ \liminf_{U\to\infty}\frac{N_{\mathcal S}(A,U)}{U}
       \ \le\ \limsup_{U\to\infty}\frac{N_{\mathcal S}(A,U)}{U}
       \ \ll\ \sum_{z\in\mathcal S}\frac1{z^2}.                    \tag{8}
$$
The point of the lower bound is that one can add the individual lower bounds of §5 **even when the corresponding trajectories eventually merge**. It also holds on counting only pairs simultaneously present at every sufficiently large cut and every admissible bit length as described below. We do not assert this lower bound with all failures in place of escaping starts.

The assertion is immediate when $\mathcal S$ is empty. Otherwise fix a nonempty finite subset $S\subseteq\mathcal S$ with $z\not\equiv2\bmod3$ on $S$. For $z\in S$ put $\ell=\lfloor\log_2 z\rfloor$ and align the times by
$$
                         j=h+\ell.
$$
Let $h$ be uniform modulo $2\cdot3^A$, for a fixed $A$ large enough for the following finite construction. Put $\alpha=\log_2 3$ and, for each $\ell$, use
$$
 n_\ell=\left\lceil\frac{\ell+3}{\alpha-4/3}\right\rceil,\qquad
 n_\ell\le d\le n_\ell+\lfloor\sqrt{n_\ell}\rfloor,\qquad
 s_{d,\ell}=\lfloor\alpha d\rfloor-\ell-3.
$$
Thus $8\cdot2^\ell\le3^d/2^{s_{d,\ell}}<16\cdot2^\ell$, and (6) with this total again provides words whose offset exceeds $z$. As in §4 their number is $\asymp 3^d z^{-2}/\sqrt{n_\ell}$ with uniform constants.

We may in the main argument take $\ell$ above a fixed absolute threshold to apply the large-$z$ comparisons of §4. For any remaining finitely many possible small $z$, (5) and §5 would already give a lower bound for their summed contribution by using the single largest term and adjusting the absolute constant. Combining two lower bounds loses at most a factor two.

For a fixed $d$, let $E_d$ mean that at least one selected word for some $z$ is legal at $z+2^{h+\ell}$ with terminal unit. The multiplicity is bounded uniformly, **summed over all** $\ell,z$ at this depth. Indeed, for the integer
$$
                       B_i=N_i-2^{S_i}z
$$
we have $|B_d|\ll3^d$ by (7) and
$$
                       B_d\equiv2^{\lfloor\alpha d\rfloor-3+h}
                                                        \pmod{3^d}.
$$
This leaves $O(1)$ possibilities. Each determines the word and $z$ without any knowledge of the total. For $i\ge2$, $B_i-3^{i-1}=2^{e_i}B_{i-1}$ with $B_{i-1}$ odd, and at the end $B_1=1-2z$ since $e_1=1$. Each eligible word for each $z$ individually costs probability $3^{-d}$ by §4. Consequently
$$
                   \sum_d\Pr(E_d)\asymp\sum_{z\in S}z^{-2}.
$$

For $d<d'$ again let $r=d'-d$. Fix $2^h\bmod3^{d+1}$, determining $E_d$. For a word at the later depth prescribe its suffix total $v$ on the last $r$ letters, with $r\le v\le1.4r+K$. Its depth-$d$ integer satisfies
$$
   B_d\equiv2^{h+\lfloor\alpha d'\rfloor-3-v}\pmod{3^d},\qquad
   |B_d|/3^d\ll 2^{.01r}+3^r2^{-v}.
$$
The first term in the bound is (7). For the second use $2^{S_d}=2^{s_{d',\ell}-v}$ and $z<2^{\ell+1}$. Thus for fixed $v$ there are $O(2^{.01r}+3^r2^{-v})$ choices of the entire prefix and $z$. There are at most $4^v3^{-r}$ tails, each costing at most $2\cdot3^{-r}$ conditionally by counting residue lifts. Accordingly
$$
 \Pr(E_{d'}\mid 2^h\bmod3^{d+1})
   \ll (1+r)\left((2^{2.81}/9)^r+(2^{1.4}/3)^r\right).
$$
Both ratios are below one. The second moment argument of §4 gives
$$
                 \Pr(\bigcup_d E_d)\gg \sum_{z\in S} z^{-2}.
$$

Return to nonnegative integers $h$. The last estimate concerns an actual periodic set of their values. For $0\le h\le U-\max_{z\in S}\lfloor\log_2 z\rfloor$ every success produces a pair with $u\le U$, simultaneously at every cut depth $a\ge A$ and every $k\ge U+ba+C_b$ by §5. Here $b>\kappa$ is arbitrary and fixed. Different successes may give the same pair, but for such a pair
$$
               h=u\alpha-\log_2 w+\log_2(z/2^\ell)+R_j(z)/\log2 ,
$$
where $R_j$ is the natural-log correction through $j$ steps.
By §4 of [the correction proof](CollatzSimpleCorrection.md), $0\le R_j<.392$, because the trajectory never repeats. Thus the possible integers $h$ lie in an interval of length less than two, and there are at most two. This proves the lower bound for each fixed finite $S$, with absolute constants. The threshold depth $A$ may depend on $S$, which suffices since $A(U)\to\infty$.

Finally the restriction $z\not\equiv2\bmod3$ costs at most an absolute factor in the sum of inverse squares. From $z\equiv2\bmod3$ repeatedly take $(2z-1)/3$, remaining in $\mathcal S$, until reaching an allowed start. The starts assigned to any single allowed point form a subset of its successive odd forward steps, with values increasing by at least $3/2$ each time. Their inverse squares sum geometrically. Taking the supremum over $S$ and applying the upper bound of §6 proves (8).
