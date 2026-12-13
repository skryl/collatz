# Testing only three consecutive labels

Keep the unordered edges $\{x,T(x),T^2(x)\}$. Three consecutive **labels**
$n,n+1,n+2$ are terminals for the following count. They need not form an edge.

For a finite set $S$ of positive integers let $e(S)$ count the distinct edges wholly contained in $S$. Write

$$
r_n=\min_{\{n,n+1,n+2\}\subseteq S,\ S\ \mathrm{finite}}\bigl(|S|-e(S)\bigr).
$$

For example, $r_1=2$. The four vertices $1,2,3,4$ contain one edge, so they give only the bound $r_1\le3$. Add $5,8,10,16$ and there are six edges on eight vertices, giving $r_1\le2$. The [rank formula](Rank.md) gives the lower bound from 1 and 2 alone.

**Theorem.** The following are equivalent.

1. Every positive integer reaches 1.
2. $r_n=2$ for every $n\ge1$.
3. $\displaystyle\sum_{n\ge1,\ r_n\ne2}\frac1{n+1}<\infty$.

The root project proves [`harmonic_criterion`](../Collatz/Consecutive.lean) under `ThreeBlockDensity`, the statement that in each component, starts of three consecutive labels in that component have positive lower density. The optional project supplies this input and proves `conjecture_iff_harmonic_rank` for the ordinary real series. The Lean definitions include the harmless extra index zero. Replacing $1/(n+1)$ by $1/n$ for positive indices gives the same convergence test.

The criterion does not supply a finite algorithm for distinguishing rank two from three. One finite extension gives an upper bound. To establish rank three one must exclude every extension of deficit two or less.

## Why a counterexample would violate the summability test

The [rank formula](Rank.md) gives (1) implies (2), and (2) gives (3) immediately. For the reverse direction, separate the two ways connectivity could fail.

* If there is another cycle, a positive lower density of triples of consecutive labels lies inside its component. All those triples have rank zero. Their reciprocal sum diverges.
* If there is no other cycle, and a vertex escapes, color the component of 1 red and its complement blue. Each color has positive lower density. Where $n$ and $n+1$ differ in color, the three terminals span at least two components. All components now have capacity two in the rank formula, so the rank is three. It remains to show that the reciprocal sum over changes of color diverges.

This last statement is a property of **every** invariant coloring in which both colors have positive lower density. Its proof in [HarmonicChanges](../Collatz/HarmonicChanges.lean) uses integer counts.

## From switches to scales

Let $F(X)$ count red labels in $[0,X)$ and $B(X)$ count indices $n$ in that interval where the colors of $n,n+1$ differ. Take any color for zero. The [local rules](../Collatz/Variation.lean) give

$$
|F(2X)-2F(X)|\le B(2X),\qquad F(6X)\le6F(X)+12B(6X).
$$

Even labels $2i$ have the color of $i$. Odd labels $2i+1$ have the color of $6i+4$. Hence the count in a six-term block is controlled by the color of $i$ except for possible changes in the corresponding two- and six-term blocks.

Assume for contradiction that the reciprocal sum of changes converges. Then $B(X)=o(X)$. Suppose $F(X)\ge X/d$ eventually. For each fixed integer $a>0$, [RelativeDensity](../Collatz/RelativeDensity.lean) chooses $U=2^i,V=6^j$ such that

$$
(a+\tfrac12)V\le aU\le(a+1)V.
$$

Iterate the two inequalities, using monotonicity of $F$ between the two resulting arguments. This gives $U F(aL)\le V F((a+1)L)+o(L)$. Thus $F((a+1)L)-F(aL)\ge L/(4d)$ for sufficiently large $L$. The same works for blue. The threshold depends on $a$, but the positive proportion is independent of $a$.

## Adding the cells

Use $L=2^k$. In the cell $[a2^k,(a+1)2^k)$, at least a fixed fraction of the labels eventually have the color opposite to $a$. Each such label descends from $a$ by repeated choices of $i\mapsto 2i$ or $2i+1$. Its color must have changed at some level. A change at level $j$ can account for at most $2^{k-j}$ labels in the last cell.

Sum over the first $m$ cells, holding $m$ fixed until $k$ is sufficiently large. For some $c>0$ independent of $m$, this gives

$$
\sum_{j=1}^{k}\frac{B(m2^j)}{m2^j}\ge c.
$$

For $m$ a sufficiently large power of two, this is a tail of a convergent series and must be less than $c$, a contradiction. The integer version of the tail argument is [`HarmonicFinite.tails`](../Collatz/Harmonic.lean). In the optional project `harmonicFinite_iff` compares the dyadic sum and the ordinary reciprocal sum by grouping terms in dyadic blocks.
