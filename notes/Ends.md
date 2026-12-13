# Counting pieces and ends

Delete $1,\ldots,N$ and every triple touching one of those vertices. [Tail](../Collatz/Tail.lean) is connectivity in the remaining three-uniform hypergraph. The ordinary step is recovered from [unordered triples](Triples.md). Whenever $x$ and $T(x)$ both survive, the triple starting at $2x$ survives as well. Thus losing a different triple cannot disconnect that pair.

## Exactly how many pieces?

Take any union $S$ of original components. Count the vertices of $S$ in the half-open interval $(N/2,N]$. Add one for every original component of $S$ whose directed cycle has no vertex in $[1,N]$. **A component without a cycle always contributes this extra one.** The result is the number of pieces left in $S$.

For example, cutting at $N=10$ gives five guaranteed pieces in the whole hypergraph, represented by $12,14,16,18,20$. They are pairwise disconnected after the cut. The pieces of $12$ and $18$ are single doubling rays. The other three each contain arbitrarily long consecutive blocks. Any further piece would belong to a component whose cycle misses the deleted interval or which has no cycle.

[CutCount](../Collatz/CutCount.lean) uses finite lists of representatives to handle even the possibility of infinitely many original components. Write $G_N(S)=|S\cap(N/2,N]|$. For **every** natural $K$, `cut_equation` proves

$$
\begin{aligned}
&\text{at most }G_N(S)+K\text{ pieces of }S\text{ survive}\\
&\quad\iff\text{at most }K\text{ original components of }S
   \text{ lack a periodic vertex in }[1,N].
\end{aligned}
$$

For a single component the correction is zero or one by `component_cut_count`. If it ever vanishes, it stays zero. In the whole graph $G_N=\lceil N/2\rceil$. [`conjecture_iff_cut_counts`](../Collatz/CutCount.lean) says that attaining this minimum for every positive $N$ is equivalent to Collatz. A single positive cutoff suffices if all its deleted vertices belong to the component of 1. The formula does not prove these minimum counts.

### Proof of the formula

An arrow crossing from a surviving vertex to a deleted vertex goes from $2a$ to $a$ with $N/2<a\le N$. Call $a$ a **gate**. First entry at a particular gate is invariant across each surviving triple. All vertices entering at $a$ are connected to $2a$ above the cutoff. Thus distinct gates give distinct pieces.

Any remaining vertex stays above the cutoff forever. Two such vertices in the same original component have a common forward vertex and hence are connected above the cutoff. If a cycle vertex was deleted, every vertex of that component eventually visits it. Otherwise either the cycle survives intact or a forward path eventually stays above $N$. See [Exits](../Collatz/Exits.lean) and [`avoiding_iff`](../Collatz/ForwardEnds.lean).

The piece of $2a$ is a thin doubling ray precisely when $3\mid a$. The other gate pieces and every extra piece contain a vertex coprime to three. We call these **rich**. Each rich piece has [whole blocks in every sufficiently large relative interval](../Collatz/TailWindows.lean).

## Ends of a component

An [end](../Collatz/Ends.lean) chooses one surviving piece at each cutoff, nested as the cutoff increases. At level zero it chooses the original component of the base vertex. The cutoffs exhaust the finite subsets of positive integers in the sense that every finite subset is contained in one cutoff. Agreement at one cutoff fixes the choices at every smaller cutoff.

| Kind of end | Exact test or count |
| --- | --- |
| Isolated | Some cutoff fixes the end uniquely. Exactly the doubling rays with an odd root divisible by three, one end per such root in the component. |
| Nonisolated | Every chosen piece is rich. There are as many such ends in each component as infinite binary sequences. |
| Forward | Every chosen piece is closed under $T$. At most one per component. It exists exactly for a component without a cycle, and is nonisolated. |

There are countably infinitely many isolated ends in each component. They are dense in the sense that for each end and each cutoff there is an isolated end sharing that piece. For a rich piece choose an odd multiple of three inside it and keep doubling. A thin piece already specifies an isolated end.

For [the lower bound on nonisolated ends](../Collatz/Splitting.lean), find a block in $(X,2X]$ in the chosen rich piece. Take two vertices coprime to three in the block. At cutoff $2X$ they are distinct gates, and their doubles belong to distinct rich subpieces. Repeating the split embeds infinite binary sequences. In the other direction, `endCode_injective` codes all the membership decisions for all cutoffs in a binary sequence.

[ForwardEnds](../Collatz/ForwardEnds.lean) gives a separate test for divergence. Every end other than the possible forward one chooses a piece with a unique gate at every sufficiently large cutoff. The forward end, if it exists, chooses the extra piece at every cutoff.

An **isolated end** is a statement about nested pieces. An **isolated rooted neighborhood type** is a statement about recognizing a vertex from a finite ball. The two notions differ even in the component of 1. Each of its vertices has a [unique finite rooted type](Neighborhoods.md), yet it has both isolated and nonisolated ends.
