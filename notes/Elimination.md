# Finite tests for extra cycles

Call two different vertices adjacent if they occur in a common triple. When testing a finite vertex set $S$, count the neighbors in $S$ even when a third vertex witnessing adjacency is outside $S$.

## Cliques and triples

Every three pairwise adjacent vertices form a triple. Every triple has at least one pair that occurs in no other triple, so no fourth vertex can be adjacent to all three. Thus the maximal cliques are exactly the unordered hyperedges. The graph of co-occurrence inherits [rigidity](Triples.md).

In [Cliques](../Collatz/Cliques.lean), a co-occurring pair is one or two forward steps apart in some direction. If one of the three vertices points within two steps to both others, they are its two successors. Otherwise the three links form a directed circuit of three to six steps. The only possible returns in this range are on the known triangle. The checks at five and six steps use the affine formula on each residue class modulo $2^5$ and $2^6$ respectively. This checks finitely many slopes and offsets for all positive integers.

## Finite cores

| Minimum number of neighbors inside a finite set | Consequence |
| ---: | --- |
| 2 | Every vertex has such a witness, its own triple. |
| 3 | Every vertex in the set lies **on** a cycle disjoint from 1. Each vertex of such a cycle has a witness. |
| 4 | Exactly the finite unions of whole cycles disjoint from 1 qualify, including the empty union. |
| 5 | Only the empty set qualifies. |

See [FiniteCore](../Collatz/FiniteCore.lean). A finite set with a nonperiodic vertex contains a vertex with no strictly upstream vertex in that set. It can have at most the two successors as neighbors there. Among periodic vertices, the only possible neighbors are the previous two and next two positions on the same cycle. The known triangle supplies just two, while every other cycle would supply four different ones. Requiring all four forces the whole cycle to be included.

This is a test for a **periodic vertex**. A nonperiodic predecessor in the same component need not pass it. The [minimum-deficit test](Rank.md) applies to the whole component.

## Removing vertices

[Elimination](../Collatz/Elimination.lean) proves that the following are equivalent.

1. Every directed cycle contains 1.
2. Every nonempty finite set contains a vertex having at most two neighbors in the set.
3. Every nonempty finite set contains a vertex whose remaining neighbors fit together with it in one triple.

The third condition lets one peel any finite set down to the empty set, choosing such a vertex at each stage. In [`conjecture_iff_elimination`](../Collatz/Elimination.lean) the complete conjecture is equivalent to this finite elimination property together with [isolation by finite rooted neighborhoods](Neighborhoods.md) at every positive vertex. The two conditions address extra cycles and escape separately.
