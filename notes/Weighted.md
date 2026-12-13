# A smaller sufficient bound for mismatches

Let $E_x=\{x,T(x),T^2(x)\}$ be an unordered Collatz triple for the ordinary map $T$. Advance $E_x$ to $E_{T(x)}$. Let $A(X)$ count **positive even** $n<X$ such that the edges indexed by $n$ and $n+1$ never agree under simultaneous advancement. Write $L=\log_2 X$.

The following implication is proved in [Lean](../density/ComponentDensity.lean). For any fixed real $s>3/2$,

$$
\boxed{
 A(X)=O\!\left(\frac{X}{\sqrt L\,\log_2 L\,(\log_2\log_2 L)^s}\right)
 \quad\Longrightarrow\quad
 \text{every positive integer reaches 1}.
}
$$

The same implication holds for the [odd-rank count](EvenStarts.md) at positive even starts. In both cases the converse follows from an empty exceptional set under Collatz. For a finite test, count pairs still disagreeing after any chosen number of steps per start. An upper bound of the displayed form is sufficient for that count too. A second version uses the simpler denominator $\sqrt L\,(\log_2 L)^q$ for any $q>1$.

**The displayed upper bound remains open.** The [unconditional estimate](BinaryPairs.md) has denominator $\sqrt L$. Compared with the [earlier criterion](Rate.md), the extra factor required here grows more slowly than $L^\varepsilon$ for every fixed $\varepsilon>0$. The proof gives no claim of optimality for the powers of iterated logarithms.

## A series that allows uneven error counts

For a label $n$ let $b(n)$ be the least nonnegative integer $b$ with $n<2^{4^b}$. Define

$$
 a_b=1+\left\lfloor\sqrt{2(\lfloor\log_2 b\rfloor+1)}\right\rfloor,\qquad
 w(n)=\frac{a_{b(n)}}{2^{b(n)}(n+1)} .
$$

Use $\lfloor\log_2 0\rfloor=0$ at $b=0$. For large $n$ the weight has order

$$
 \frac{\sqrt{\log_2\log_2\log_2 n}}{n\sqrt{\log_2 n}} .
$$

Theorems `conjecture_iff_weighted_edges` and `conjecture_iff_weighted_parity` say that **convergence of the sum of $w(n)$ over either exceptional set is equivalent to Collatz**. The theorem `proper_cut_diverges` proves divergence over adjacent changes of every proper invariant coloring.

To deduce the displayed counting criterion, group $n$ in $[2^j,2^{j+1})$, then $4^b\le j<4^{b+1}$, then $2^k\le b<2^{k+1}$. The count estimate at the upper endpoint of each interval, together with $w(n)\le a_b/(2^b 2^j)$, gives at most $64C/k^{s-1/2}$ per outer group. [WindowSeries](../density/ComponentDensity/WindowSeries.lean), [GroupSeries](../density/ComponentDensity/GroupSeries.lean) and [IteratedRate](../density/ComponentDensity/IteratedRate.lean) check these estimates and both versions of the saving.

## Proof of the weighted obstruction

As in the [critical exponent argument](Rate.md), let $S$ be an invariant color and $P$ a predicate with

$$
 S(n)\land S(n+1)\ \Longrightarrow\ P(n)\ \Longrightarrow\ S(n).
$$

Suppose that for an exceptional set $E$, $2n\notin E$ implies $P(2n)=P(2n+1)=P(n)$. For the edge test take $P=S$ to mean membership in the component of 1, with dummy zero included. If both sides of $S$ occur, each has positive lower density by the [density extension](../density/README.md). We will contradict convergence of the weighted sum over $E$.

### 1. What one scale costs

For each sufficiently large $b$ put $v=2^b$, $K=v^2$, $a=a_b$ and $u=a^2$. Write $E(X)$ for the count below $X$. Define

$$
 Q_b(E)=\frac{a}{v}
 \sum_{j=0}^{162K}\frac{E(2^{j+1})}{2^j}.
$$

Convergence of $\sum_{n\in E} w(n)$ implies $\sum_b Q_b(E)<\infty$. The inner sum is at most four times the reciprocal sum over $E$ below $2^{162K+1}$. An individual $n$ is included only for $b\ge b(n)-4$. The ratio of successive $a_b/2^b$ lies between $1/2$ and $3/4$, so these weights sum to at most $64a_{b(n)}/2^{b(n)}$. The [regrouping](../density/ComponentDensity/WeightSum.lean) and [denominator calculation](../density/ComponentDensity/WeightBridge.lean) use finite sums and an integer Cauchy test.

A position $i$ is marked if $P(i)\ne P(i+1)$ or $2i\in E$. Let $F$ be the marked set. The variation recursion from the copying rule gives

$$
 \sum_{j<162K}\frac{F(2^{j+1})}{2^j}
 \ \le\ 4+14\sum_{j\le162K}\frac{E(2^{j+1})}{2^j}.
$$

In [ChargeTotal](../Collatz/ChargeTotal.lean) the term involving changes one scale lower costs at most half the total. This is where adding over scales avoids a bound by the worst scale.

### 2. Many usable times

The shortcut takes one ordinary step from even labels and two from odd labels. Write its exact prefix identity as $2^t C^t(n)=3^{q_t}n+e_t$, with $q_t$ the number of odd shortcut inputs. Work with $t=2m$ and $8K\le m\le16K$.

* **Odd counts.** On any interval of $2^t$ inputs the proportion with $|2q_t-t|\ge128av$ is at most $2^{-a^2}$. The integer generating function with weights $(w+1)^2,w^2$ for $w=\lceil v/a\rceil$, and the same weights reversed, gives this [tail bound](../Collatz/NarrowBand.lean). It uses the two extensions of each binary residue.
* **Translations.** Put $R_t=\lfloor\sqrt{e_t/2^t}\rfloor$. Among the times $t,\ldots,t+256u-1$, more than $64u$ have $R<1000$, except on a fraction at most $2^{1-u}$ of each full interval of $2^{t+256u}$ inputs. To see this, multiply $R+1000$ at the end by the product of factors 98 at good times and 100 otherwise. The [paired root estimate](../Collatz/PrefixMoments.lean) makes the total grow by at most 198 per new bit. At most $64u$ good times would make the product at least $98^{64u}100^{192u}\ge2^u99^{256u}$. [GoodTimes](../Collatz/GoodTimes.lean) proves the count without assuming independence.

Set $J=512av$. Except for a proportion at most $6/2^u$ of the large prefix, every candidate odd count is in $[m-J,m+J]$ and more than a quarter of the times have translation below $10^6$ in endpoint coordinates.

### 3. The comparison

Choose $Y$ in $[2^h,2^{h+1}]$ and $X=\lfloor Y 2^{2m}/3^{m+J}\rfloor$. Compare the two prefixes at equal relative positions. If the larger prefix gives index $n$, the smaller index is within two positions to the right of the top entry of the following array.

$$
 z_{d,i}=\left\lfloor \frac{3^i n}{2^{2m+d}}\right\rfloor,\qquad
 0\le d\le256u,\qquad m-J\le i\le m+J .
$$

Start at $z_{0,m+J}$. The [copying rule](../Collatz/TimeRows.lean) carries a true value down the last column by halving unless a mark is encountered nearby. At a good time $d$, the [comparison across a factor of three](../Collatz/AcrossThree.lean) carries it along row $d$ to $i=q_{2m+d}$. This position is within $10^6$ of the actual endpoint. If the row is free of nearby marks, $S(n)$ follows by invariance. Exclude a change of $S$ at $n$ to obtain $P(n)$. Such changes cost $O(1/v)$ by the unconditional pair bound.

Thus failure after a successful column would require marks on **every** good row. [Averaging over the rows](../Collatz/TimeRows.lean) costs a factor of four, independent of their number.

The positions in any one row, or in the last column, use distinct binary scales. Indeed, the prefix length sampled at $(d,i)$ is within a factor eight of $2^j$ for

$$
 j=h+1-d-\lfloor\log_2(3^{m+J-i})\rfloor .
$$

For each entry the number of labels seeing a mark within $r$ positions is at most $16rX F(2^{j+1})/2^j$. [ChargeGrid](../Collatz/ChargeGrid.lean) and [AdaptiveStep](../Collatz/AdaptiveStep.lean) sum these bounds. The entire array uses a window of $4096av$ exponents ending at $h+1$.

### 4. Choosing the exponents and iterating

For each $r=40,45,\ldots,155$ choose $h$ between $rK$ and $rK+K/4$. A [disjoint window argument](../Collatz/LightWindow.lean) makes the nearby sum at most $32768a/v$ times the total in Step 1. For consecutive choices $h,z$ the interval $[2^z,2^{z+1}]$ can be reached by the prescribed formula for $X$ for some $8K\le m\le16K$. Indeed increasing $m$ by one multiplies the unrounded length by $4/3$. The [endpoint inequalities](../Collatz/GridLanding.lean) also permit the last move to the first window for $4K$.

After [24 comparisons](../Collatz/WeightedIteration.lean) we may advance from $b$ to $b+1$. The total additional fraction of sites losing their initial true color is bounded by a fixed constant times

$$
 2^{-a_b^2}+a_b/2^b+Q_b(E).
$$

The first two terms are each at most $1/b^2$ for large $b$. By Step 1 the sum of all three has arbitrarily small tails. The [integer proof](../Collatz/WeightedTail.lean) uses a common denominator $2^M$ for each finite run.

On the other hand, the initial prefix has a positive fraction of true $P$ positions. In each of those cells the complementary invariant color occupies a uniform positive fraction of every sufficiently fine subdivision. Its threshold can depend on the cell. Only finitely many initial prefixes are possible once the first $b$ is fixed, so one can take a maximum over all their cells. This gives a positive loss lower bound, contradicting the small tails. [WeightedObstruction](../Collatz/WeightedObstruction.lean) checks the quantifiers, and [WeightedCriterion](../Collatz/WeightedCriterion.lean) applies the result to the two tests.
