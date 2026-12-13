# The critical logarithmic exponent

Write $r_n$ for the [minimum deficit](Rank.md) of the three consecutive labels $n,n+1,n+2$ in the unordered Collatz hypergraph. The minimum runs over all finite sets containing those labels and subtracts the number of distinct contained triples from the number of vertices. Define

$$
A(X)=\#\{1\le n<X:\ 2\mid n,\ r_n\text{ odd}\}.
$$

The [density project](../density/ComponentDensity.lean) proves the following dichotomy for **every real exponent $s$**.

$$
\boxed{
A(X)=O\left(\frac{X}{(\log_2 X)^s}\right)
\quad\Longleftrightarrow\quad
s\le\tfrac12\ \text{ or every positive integer reaches 1.}
}
$$

The unconditional estimate at $s=1/2$ comes from a [finite binary counting argument](BinaryPairs.md). If the graph is disconnected then, for every $\varepsilon>0$ and $C>0$, there are arbitrarily large $X$ with $A(X)>CX/(\log_2 X)^{1/2+\varepsilon}$. In the presence of another cycle, rank one alone forces those large counts. In the remaining disconnected case, rank three does.

**Proving any fixed positive improvement over $1/2$ is open.** For example, an upper bound with exponent $0.501$ would suffice. Summing that bound directly over dyadic intervals does not give convergence in the [earlier harmonic test](EvenStarts.md). The argument below uses the arithmetic of the Collatz map.

## Proof

### 1. A color and its approximation

If disconnected, we can choose an invariant color $S$ and a color $P$ with

$$
S(n)\land S(n+1)\ \Longrightarrow\ P(n)\ \Longrightarrow\ S(n).
$$

Outside a set $E$ of exceptional even starts, the two children $2n,2n+1$ copy the value $P(n)$. More precisely, $2n\notin E$ implies $P(2n)=P(2n+1)=P(n)$.

* If a different cycle exists, take $S$ to mean membership in the union of basins of all other cycles. Put $P(n)=S(n)\land S(n+1)$ and let $E$ be the even starts of rank one.
* Otherwise take $P=S$ to mean membership in the component of 1, also true at the dummy index 0. Let $E$ be the even starts of rank three.

The [even-start argument](EvenStarts.md) proves these implications. Positive lower density of every component gives positive lower density of both colors of $S$. The difference between $P$ and $S$ is confined to changes of $S$, a [uniformly sparse set](../Collatz/UniformSparsity.lean). Thus $P$ has positive lower density too.

The same method works with any proper invariant coloring and the exceptional set of its adjacent changes.

### 2. Counting failures to copy

Assume for a contradiction that $E$ satisfies a bound with exponent $s>1/2$. Take an integer $p\ge4$ with $1/2+2/p\le s$. For any sufficiently large integer $u$, put

$$
v=u^p,\qquad K=v^2,\qquad U=uv,\qquad L=2^K,\qquad W=u^{p+4}=Uu^3 .
$$

Write $E(X)$ for the number of exceptions in $[0,X)$ and $V(X)$ for the number of changes $P(i)\ne P(i+1)$ there. Then $W E(X)\le CX$ for all $X\ge L$. Inspecting adjacent pairs in the two-child subdivision gives

$$V(2m)\le V(m)+3E(2m+2).$$

Indeed an even change requires an exception at that start. An odd change requires a change between the parents or an exception in one of their two pairs. [Iterating](../Collatz/CopyRate.lean) gives $W V(X)\le WL+18CX$. Mark $z$ if $P$ changes at $z$ or $2z\in E$. For every $X\ge L^2$, the number of marked positions below $X$ is at most $(1+20C)X/W$.

### 3. One large change of scale

Take $t=16K$, $B=2^t$, $A=3^{8K+U}$ and $Y\ge 2^{32K}$. Set $X=\lfloor YB/A\rfloor$. The inequality $3^9<2^{15}$ gives $X\ge 2^K Y$.

Match the two prefixes by relative position. On a common grid of $XY$ sites, let $n=\lfloor i/Y\rfloor$ and $m=\lfloor i/X\rfloor$. We claim that except for $O(X/u)$ possible values of $n$,

$$P(m)\quad\Longrightarrow\quad P(n).$$

The constant is independent of $u,X,Y$. All the sites with the same good $n$ satisfy the implication.

Use the shortcut $C_0$ that combines the odd rule with its forced halving. Its first $t$ steps have the [affine identity](../Collatz/BinaryPrefix.lean)

$$B C_0^t(n)=3^q n+e,$$

with $q$ odd inputs and $e\ge0$. On any block of $B$ consecutive labels, the average of $(2q-t)^2$ is at most $t$ and the average of $\lfloor\sqrt{e/B}\rfloor$ is at most 100. The [proof](../Collatz/PrefixMoments.lean) pairs labels differing in the next binary digit. The odd counts extend by 0 and 1. The two new translations are $e$ and $3e+2^j$ at step $j+1$. The square-root contraction from the pair bound controls their mean. [Discarding at most $232X/u$ starts](../Collatz/Outliers.lean) leaves

$$8K-U\le q\le8K+U,\qquad 0\le e<u^2 B.$$

For each candidate exponent $j$ in this band put $z_j=\lfloor 3^j n/B\rfloor$. Discard $n$ if a mark occurs among the $R=u^2+12$ positions starting at **any** $z_j$. For each fixed $j$ the [resampling bound](../Collatz/Resampling.lean) charges at most $8R(1+20C)X/W$ such starts. To see why, the contracted range has length about $3^j X/B$, at least $L^2$. Each integer in it has at most $2B/3^j$ preimages. Charge each position that can see a mark to one of the $R$ possible offsets. Summing over at most $2U+1$ exponents costs $O(X/u)$ since $W=Uu^3$. This union bound permits arbitrary dependence of the odd count on the exceptional set. Also discard the $O(X/u)$ adjacent changes of $S$ from the pair estimate.

At the top of the band, [rounding](../Collatz/ScaleGrid.lean) gives $z_{8K+U}\le m\le z_{8K+U}+2$. Thus $P(m)$ gives $P(z_{8K+U})$. To pass down one level write $z=z_j$, $w=z_{j+1}$. Then $3z\le w\le3z+2$. Choose $a$ among $z,z+1,z+2,z+3$ with $a\equiv2\bmod4$. The index $3a+2$ lies from $w$ through $w+11$. Consequently

$$
P(w)\ \Longrightarrow\ P(3a+2)\ \Longrightarrow\ S(2a)\land S(2a+1)
\ \Longrightarrow\ P(2a)\ \Longrightarrow\ P(a)\ \Longrightarrow\ P(z).
$$

The middle step uses the ordinary rule. The labels $2a,2a+1$ merge in three ordinary steps and the latter visits $3a+2$ in two. This is the [arithmetic comparison](../Collatz/AcrossThree.lean).

Continue down to $z_q$. The actual endpoint $C_0^t(n)$ lies between $z_q$ and $z_q+u^2$, hence has color $P$. It follows that $S(n)$ holds by invariance, and then $P(n)$ since a change of $S$ was excluded. This proves the [one-step transfer](../Collatz/ScaleTransfer.lean).

### 4. Accumulating the errors

Fix a large initial prefix of length $N$. Let $D(N,X)$ be the fraction of the common $NX$ grid on which the $N$-prefix has color $P$ but the $X$-prefix does not. Working on an $NXY$ grid to compare all three gives

$$D(N,X)\le D(N,Y)+C_1/u.$$

[The Lean proof](../Collatz/ScaleStep.lean) clears denominators. Start at $Y=N$ with discrepancy zero. Given $u$, repeat $J=32\cdot2^{2p}$ scale changes. This reaches at least $2^{32(2u)^{2p}}$, so we may double $u$. The successive batches cost at most

$$
\frac{JC_1}{u_0}+\frac{JC_1}{2u_0}+\frac{JC_1}{4u_0}+\cdots
=\frac{2JC_1}{u_0}.
$$

[Integer induction](../Collatz/Iteration.lean) proves the estimate for every finite number of batches. We may choose $u_0$ arbitrarily large and then $N\ge2^{32u_0^{2p}}$. Thus a fixed sufficiently large initial prefix can have arbitrarily distant refinements with discrepancy below any preassigned tolerance.

### 5. The contradiction

Choose $N$ with a fixed positive fraction of true $P$ labels. In each true cell, the complementary invariant color $\neg S$ occupies a uniform positive fraction of every sufficiently fine subdivision by [uniform relative density](../Collatz/RelativeDensity.lean). Its threshold may depend on the cell. There are only finitely many initial cells, so take the maximum. Since $\neg S$ implies $\neg P$, this gives a positive lower bound for $D(N,X)$, independent of $N$, for all sufficiently large $X$. [The rounding estimates](../Collatz/LossFloor.lean) allow any integer grid size. Choose the tolerance in Step 4 smaller than this lower bound.

This rules out the assumed saving. If the hypergraph is connected then $A(X)=0$, giving every exponent.

## Formal statements

* [RateCriterion](../Collatz/RateCriterion.lean) proves `parity_upper`, `rate_criterion` and `parity_peaks` with integer counts. The lower bounds use the hypothesis `DenseComponents`.
* [LogRate](../density/ComponentDensity/LogRate.lean) passes to real exponents. [ComponentDensity](../density/ComponentDensity.lean) discharges the density hypothesis and proves `parity_rate`, `conjecture_iff_power_saving` and `cut_critical_exponent`.
* For scope and prior inputs see [PriorWork](PriorWork.md). This argument supplies a direct Lean proof of the critical exponent for the rank test. It gives no exact leading coefficient or positive lower bound at every sufficiently large scale.
