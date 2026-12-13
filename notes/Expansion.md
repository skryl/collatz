# A sharp boundary constant for unordered triples

Two different vertices are neighbors when they occur together in a triple. The **outer boundary** $\partial S$ consists of all vertices outside $S$ neighboring at least one member of $S$. Each vertex counts once, regardless of how many triples meet it.

Keep all vertices coprime to three and just the triples whose three vertices remain. Call this the **unit core**. It contains the entire forward path from any of its vertices, since $3\nmid x$ implies $3\nmid T(x)$. A component's unit vertices stay connected to each other, since they have a common forward vertex.

For every nonempty finite set $S$ in this core,

$$
\boxed{\quad |\partial S|/|S| \ \ge\ 2/5.\quad}
$$

The constant is sharp in **every component**. In the full hypergraph the infimum is zero in every component. This distinction concerns the three-node hyperedges throughout.

Lean represents finite sets by duplicate-free lists. An upper bound for the boundary can use any covering list, including one with extra entries. A lower bound holding for every cover applies in particular to the exact boundary.

## Lower bound by an integer weight certificate

In [`core_expansion`](../Collatz/Expansion.lean), each unit $y$ sends $u(y)$ to $T(y)$ and $v(y)$ to $T^2(y)$. These vertices share an unordered triple with $y$. The following table gives the baseline weights by residue modulo 18.

| Residue | 1 | 2 | 4 | 5 | 7 | 8 | 10 | 11 | 13 | 14 | 16 | 17 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $u$ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 |
| $v$ | 3 | 5 | 5 | 3 | 2 | 5 | 3 | 5 | 2 | 2 | 5 | 4 |

Replace $(u,v)$ by $(0,4)$ at residue 8 modulo 54, and by $(1,4)$ at residues 16 and 52 modulo 54. Each vertex sends at most five in total.

For a weight function $w$, the incoming one-step weight is

$$
Aw(x)=w(2x)+\mathbf 1_{x\bmod18\in\{4,16\}}w(\lfloor x/3\rfloor).
$$

The two indicated residues are exactly the vertices with an odd predecessor coprime to three. For every unit $x$, Lean checks

$$Au(x)+A^2v(x)\ \ge\ u(x)+v(x)+2.$$

It suffices to test the units modulo 162. In computing $Av$ the odd predecessor, when present, has weight determined by its residue modulo 18. Thus $Av$ depends only on the input modulo 54. One further inverse step requires only the input modulo 162. Integer optimization was used to find weights. The proof checks the table and its period directly, with no optimizer dependency.

Sum over $S$. Contributions internal to $S$ cancel. Each outside vertex contributing anything belongs to the boundary and sends at most five in total, even if both destinations lie in $S$. This proves $2|S|\le 5|\partial S|$.

## Why the bound is sharp

[`Rich.core_strip`](../Collatz/Sharpness.lean) gives sets of $5n$ distinct unit vertices with at most $2n+5$ exterior neighbors. We may choose the set in any rich piece after any fixed cutoff, still counting its outer neighbors in the **original** unit core.

Choose a sufficiently large even $a$ satisfying $13a\equiv16\pmod{3^{n+2}}$. A suitable progression exists and the [window theorem](../Collatz/TailWindows.lean) places a vertex of it in the requested piece. For $n>0$ put $b=(a-1)/3$. Then $b\equiv7\pmod{18}$. Add the five vertices

$$a,\quad b,\quad 2b,\quad 4b,\quad 8b.$$

Each vertex after the first maps to its predecessor. Continue at $a'=16b$, which maps to $8b$. The identity $13a'-16=16(13a-16)/3$ leaves one fewer required digit for the remaining sections. The new section is disjoint from the old one. In particular its smallest possible vertex is greater than $4b$ and each of its even vertices exceeds $8b$.

Only $a$ has two unit predecessors in the section's inverse construction. The unused branch at $a$ contributes at most $2a,4a$ to the boundary. At the two ends of the whole strip, at most five further vertices suffice. Thus $|\partial S|/|S|\le 2/5+1/n$. [`core_optimal`](../Collatz/Sharpness.lean) states the resulting failure of every larger rational bound.

For instance, $a=76$ allows two sections, $76,25,50,100,200$ followed by $400,133,266,532,1064$. The two unused side branches start at 152 and 800.

## The full hypergraph

A multiple of three has no odd predecessor. A segment $a,2a,\ldots,2^{L-1}a$ with $3\mid a$ has at most four outer neighbors, covered by $T(a),T^2(a),2^La,2^{L+1}a$. Every component, even every surviving piece after an initial deletion, contains such segments of arbitrary length.

[`small_boundaries_iff`](../Collatz/Amenability.lean) gives the converse for any prescribed vertex set $P$. There exist nonempty finite subsets of $P$ with arbitrarily small boundary ratio in the full graph **if and only if** $P$ contains such segments of every length.

Indeed, at most $5|\partial S|/2$ vertices of a finite $S$ are units. If $S$ contains no such segment of length $L$, doubling from each multiple of three in $S$ must reach a vertex outside $S$ within $L$ steps. This vertex lies on the boundary, and each boundary vertex can account for at most $L$ such starts. Consequently $2|S|\le (2L+5)|\partial S|$.
