# Moving ternary cuts and a prescribed odd count

[Plan](../plans/020-moving-ternary-cuts.md) · [Lean construction](../formal/Collatz/CutMoving.lean) · [Exact count](../formal/Collatz/CutPrescribed.lean) · [Limitations](../formal/Collatz/CutUniform.lean) · [Finite checks](../checks/results/moving_cuts.txt)

## 1. A test with one count per bit length

For each $k$, label $0\le n<2^k$ by $(T^k n,Q_k(n))$, where $T$ is the shortcut and $Q_k$ counts odd departures. Write $S(a,k)$ for the labels attained on both sides of $r=\lceil2^k/3^a\rceil$, using $[0,r)$ and $[r,2^k)$. By the [translation identity](CollatzTranslationCost.md), the number of these labels with a given odd count is the increase in the number of distinct labels at that count on translating the whole block by $r$.

**Theorem.** Set $s(k)=\lfloor3k/5\rfloor$. The Collatz conjecture is equivalent to the following integer statement.

For every $A,P,K\ge0$ there exist $k\ge K$ and $A\le a\le s(k)$ such that
$$
 \forall j\in[k,k+P]\qquad
 \#\{(y,q)\in S(a,j):q=s(j)\}=0.                              \tag{1}
$$
The upper cut depth, chosen at the start of the interval, is essential to the argument. Keep the chosen $a$ fixed on that interval. It may vary from one interval to the next.

The same result holds for any nonnegative integer sequence $s$ such that

* $s(k+1)\le s(k)+1$ and $2s(k)-k\to+\infty$,
* $s(k)\le\beta k$ eventually for some $0<\beta<1/\kappa$,
* for every $m$, some fixed $l$ gives $s(k+l)\ge s(k)+m$ eventually.

Here $\kappa=1.6417941207\ldots$ is the [inverse entropy root](CollatzFiniteSlope.md). In particular all slopes strictly between $1/2$ and $1/\kappa=0.6090897679\ldots$ work, using integer parts.

## 2. The bound uniform in the cut

If any positive start fails, there are integers $A,P$ such that for each real $b>\kappa$ some $D$ has the following property. For all $a,k,s$ satisfying
$$
 A\le a\le s,\qquad ba+\frac{233}{147}(s-a)+D\le k,             \tag{2}
$$
there is a label $(y,q)\in S(a,k)$ with $s\le q\le s+P$. The constants $A,P$ work for every such $b$. In particular, choose $\kappa<b<1/\beta$. Since $233/147<b$, this covers **all** $A\le a\le s\le\beta k$ for every sufficiently large $k$, with one common onset.

Doubling both starts adds an even departure and preserves the label across the new cut at $k+1$. Once a label has been realized, it therefore persists at the same depth for all larger bit lengths. From (2) a label with count between $s(k)$ and $s(k)+P$ is shared at $k$. At some $j\in[k,k+l]$ the schedule reaches that count exactly, using the growth condition for $m=P$ and the bound on upward jumps. This rules out (1) under failure. Conversely, under convergence the [fixed-cut reduction](../formal/Collatz/CutReduction.lean) bounds every shared count by $k/2+O_a(1)$. Choose any fixed $a\ge\max(1,A)$ and then a sufficiently late interval. This proves (1).

## 3. Keeping the offset bounded

The new ingredient for (2) is a [uniform inverse estimate](../formal/Collatz/CutOffset.lean). For any $b>\kappa$ there are absolute costs $C,L$ depending only on $b$. Given $3\nmid v$, $q\ge0$ and any integer $i\ge bq+C$, there is a start $w$ with
$$
 T^i w=v,\qquad Q_i(w)=q,\qquad
 0\le2^iv-3^q w\le 2^i L.                                     \tag{3}
$$
The coefficient $L$ is independent of $q$.

Let $M(n)$ be the worst minimal cost for $n$ inverse gaps. Choose a single $n\ge2$ for which $s_0=M(n)+19\le bn$, possible because $M(n)/n\to\kappa$. Since $M(n)>8n/5$ and $3^5<2^8$, we have $2\cdot3^n\le 2^{s_0}$. The [exact-cost theorem](../formal/Collatz/CarryExactLimit.lean) realizes $s_0$ with $n$ gaps from every unit, ending at a unit. Decode this word as a shortcut path. The [numerator bound](../formal/Collatz/CarryWords.lean) bounds its normalized error by $3^n$.

Take full blocks and a final remainder of $j<n$ odd departures. For the latter use $4j$ steps with padding and the elementary endpoint bound giving normalized error at most $3^j$. Adding a full block at the root increases the error to at most
$$
 3^n+\frac{3^n}{2^{s_0}}L\le L,\qquad L=2\cdot3^n.
$$
Induction gives this error at total cost at most $bq+4n$. Any extra cost can be paid in initial even steps by multiplying the final preimage by a power of two. This proves (3) with $C=4n$.

## 4. From a failed start to a shared label

Let $x$ be the least positive failure. Its shortcut orbit stays at least $x$. The [kernel-checked small cases](../formal/Collatz/PhaseFloor.lean) imply $x\ge8194$. Comparing step ratios using
$$
 (3\cdot8192+1)^{147}<2^{233}8192^{147}
$$
gives $147t\le233 Q_t(x)$ for all $t$. Thus $s-a$ odd departures occur at some $r\le\lceil233(s-a)/147\rceil$. Also $x\not\equiv2\bmod3$ because that class has a smaller positive odd predecessor.

As in the [binary congruence argument](../formal/Collatz/CutBinary.lean), fix $d,m$ with $d>0$, $0<2m<3^d$, $3\nmid m$ and $m+3^d=2^d(x+1)$. Choose $0\le h\le2\cdot3^{d+1}$ so that
$$
 3^d y=2^{d+r+h}+m,\qquad y\equiv2\bmod9.
$$
For every $a>d$ put $q=a-1-d$ and $i=k-(d+r+h)$. From $y$ take a first inverse gap of length $e=1$ or $e=6R+1$ with $R=3^d+3\cdot3^dL$. Both give a unit $v=(2^e y-1)/3$. Use (3) for $q$ further odd departures at cost $i-e$. All fixed costs can be paid by choosing $D$ in (2) large enough.

For the resulting $w$, multiplication gives
$$
 3^d\le \frac{2^k-3^a w}{2^{i-e}}+2^e m\le 3^d+3\cdot3^d L .
$$
Consequently $3^a w<2^k$ for $e=1$ and $3^a w\ge2^k$ for $e=6R+1$. Both starts are below $2^k$ by $3^{q+1}w\le2^iy$ and $y<3\cdot2^{d+r+h}$. After reaching $y$, the next $d$ steps are odd and lead to $x+2^{r+h}$. Its remaining $r+h$ departures have the same parities as those of $x$. The final odd count is $a+Q_{r+h}(x)$, between $s$ and $s+2\cdot3^{d+1}$. This proves (2).

## 5. How far can the cut move?

The [uniform estimates](../formal/Collatz/CutUniform.lean) give restrictions on possible proofs of (1). Let $E(a,k)$ count the shared labels with $20q\ge11k$.

* Under failure there are $A,c,K$ such that $k\le c E(a,k)$ simultaneously for every $k\ge K$ and $A\le a\le3k/5$. Thus Collatz is equivalent to finding, for every $A,c,K$, a $k\ge K$ and $A\le a\le3k/5$ with $c E(a,k)<k$.
* Unconditionally, $k\le5700E(a,k)$ for every sufficiently large $k$ and $3k/10\le a\le3k/5$. Also, when $14k/25\le a\le3k/5$, some $j\in[k,k+30]$ always hits $s(j)=\lfloor3j/5\rfloor$. These choices cannot witness arbitrarily long gaps.
* If $2^k\le3^a$ there are no shared labels at all. The left part contains only zero. This prevents a uniform converse beyond $a/k=1/\log_2 3$. The precise upper boundary between this obstruction and $1/\kappa$ is open.

For the unconditional bounds repeat §4 with $x=1$, $d=m=1$ and $t\le2Q_t(1)$. This gives (2) with $A=2$, $P=18$ and $233/147$ replaced by 2. Take $b=821/500$. For the excess use every $s$ from $\max(a,\lceil11k/20\rceil)$ through that value plus $\lfloor k/300\rfloor$. Each distinct label covers at most 19 counts. For the exact-count test use $s=\lfloor3k/5\rfloor$, which rises by 18 in 30 steps. For the conditional excess apply (2) on the same interval of counts using $\beta=61/101$.

The [checker](../checks/verify_moving_cuts.py) recomputes both image sizes at the prescribed count through 17 bits and tests persistence by doubling. It also constructs explicit shared labels using the orbit of 1 at depths 2 through 128. Finite gaps do not settle the unbounded quantifiers in (1).
