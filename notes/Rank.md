# A minimum determined by the unordered triples

Let $S$ be a finite set of positive integers. Count a hyperedge once if its three vertices belong to $S$. Write $e(S)$ for that count. For a finite set of required vertices $A$, define

$$
\delta(S)=|S|-e(S),\qquad r(A)=\min_{S\supseteq A,\ S\text{ finite}}\delta(S).
$$

All the inputs to this count are visible in the unordered three-node hypergraph. [Deficit](../Collatz/Deficit.lean) defines an edge by its membership predicate, so permuting the vertices or presenting the same edge several times cannot change the count. For example, $\{1,2,4\}$ has one triple and deficit two. Adding 8 gives one more triple, $\{8,4,2\}$, leaving the deficit unchanged.

## The formula

Take at most two distinct required vertices from each component that reaches 1 or escapes. Take none from a component with a different directed cycle. **The maximum number that can be taken is $r(A)$.** Equivalently, each component $C$ contributes

$$
\begin{cases}
0 & \text{if } C \text{ contains a directed cycle disjoint from 1},\\
\min(2,|A\cap C|) & \text{otherwise}.
\end{cases}
$$

This is the rank formula for a partition matroid. In Lean, [`Independent`](../Collatz/RankLower.lean) states the selection constraints using the order on labels just to list three distinct choices in increasing order. [`rank_basis` and `rank_formula`](../Collatz/Rank.lean) give the maximum characterization, including existence of a finite superset attaining the minimum. No assumption about the number of components is used.

### Two counts at a single vertex

Let $K=\{1,2,4\}$, the unique triple through the vertex singled out by the [bare-pair test](Triples.md).

| Component of $x$ | $r(\{x\})$ | $r(K\cup\{x\})$ |
| --- | ---: | ---: |
| Reaches 1 | 1 | 2 |
| Feeds another cycle | 0 | 2 |
| Escapes | 1 | 3 |

The classification is [`rank_trichotomy`](../Collatz/Losses.lean). Its second test uses just $2,4,x$ because adding 1 to a set already containing 2 and 4 adds a vertex and an edge at the same time. See [`rank_triangle_iff`](../Collatz/RankUpper.lean) and [`reaches_one_iff_ranks`](../Collatz/Rank.lean).

### A criterion with no distinguished vertex

[`conjecture_iff_rank_two`](../Collatz/Rank.lean) proves

$$
\text{Collatz}\quad\Longleftrightarrow\quad r(\{x,y,z\})=2
\quad\text{for all distinct positive }x,y,z.
$$

The three required vertices are arbitrary. Requiring only actual hyperedges would miss escape. Three vertices in a component with another cycle have rank zero. Two vertices in the known component and a third in an escaping component have rank three.

The minimum ranges over **all** finite supersets. A single finite example supplies an upper bound. A finite search failing to attain a smaller value does not establish a lower bound.

## Why the formula holds

### Counting losses

The indexed triples $E_x=\{x,T(x),T^2(x)\}$ are different except for the three presentations of $K$. Indeed, if $E_x=E_y$ and $x\ne y$, each is one or two steps downstream of the other. The return time is between two and four. Only the known three-cycle qualifies.

Count $K$ using 1, reserving 2 and 4 as unused indices. Each $x\in S$ now contributes exactly one edge unless

* $x=2$ or $x=4$, or
* $T(x)$ or $T^2(x)$ is absent from $S$.

The number of these **lost indices** is $\delta(S)$. This proves nonnegativity and connects the incidence definition to an arithmetic count. The choice of index for $K$ has no effect on $\delta$.

### The upper bound

For required vertices feeding another cycle, take a finite closed set containing them and that cycle. There are no losses in this set. For the known component, finite forward closure costs at most the two reserved indices.

A finite collection of vertices in an escaping component has a common forward vertex $a$. This follows by combining pairwise meetings one at a time. Include all the finite paths down to $a$, as well as $T(a)$. Only $a$ and $T(a)$ can be lost. If only one vertex was required, take its singleton instead. See [RankTools](../Collatz/RankTools.lean) and [RankUpper](../Collatz/RankUpper.lean).

### The lower bound

Consider a component reaching 1 or escaping, and a vertex $x\in S$ in it. If $x$ contributes a triple, there must be **two** distinct lost indices from that component. To see this, consider the first downstream index $u$ that fails to contribute. If none failed, the forward path would stay in the finite set forever while avoiding 2 and 4, hence would feed a different cycle.

At this first failure $u$ and $T(u)$ are still in $S$ because the previous triple was present. If $u$ is unreserved then $T^2(u)$ is missing and $T(u)$ is also lost. If $u=4$ then $T(u)=2$ is reserved. If $u=2$, either 1 fails to contribute or the presence of its triple puts the other reserved index 4 in $S$.

Consequently a component containing one required vertex costs at least one, and one containing two distinct required vertices costs at least two. [Losses](../Collatz/Losses.lean) proves the alternatives and [RankLower](../Collatz/RankLower.lean) injects an arbitrary independent selection into the lost indices.
