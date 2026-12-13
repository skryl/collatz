# Parity at even starts

Use the unordered three-node edges of the original hypergraph. For each positive integer $n$, take the minimum

$$
r_n=\min_{S\supseteq\{n,n+1,n+2\},\ S\text{ finite}}\bigl(|S|-e(S)\bigr),
$$

where $e(S)$ counts distinct fully contained edges. The three numbers in the subscript condition are required vertices, whether or not they form an edge. The [rank formula](Rank.md) shows $0\le r_n\le3$.

## The criterion

Keep only even starts and test one bit of the minimum. Let

$$
P=\{n\ge 1: 2\mid n,\ r_n\text{ odd}\}.
$$

Two conclusions hold.

1. **$P$ has zero upper Banach density.** For every $\epsilon>0$ there is an $N$ such that every interval of length at least $N$ has a fraction less than $\epsilon$ in $P$. This holds without any assumption on connectivity.
2. **Collatz is equivalent to $\sum_{n\in P}1/(n+1)<\infty$.** In particular, even one counterexample forces a divergent sum over this uniformly sparse set.

The first result, [`parity_sparse`](../Collatz/RankParity.lean), uses only Lean's standard library. For the second, [`parity_criterion`](../Collatz/EvenStarts.lean) uses positive lower density of each component. The [density project](../density/README.md) proves that hypothesis from the AxiomMath theorem and proves `conjecture_iff_even_rank` with the ordinary real series.

Uniform sparsity alone leaves the summability question open. For example, a set could have about $2^j/j$ evenly spaced members in each interval $[2^j,2^{j+1})$.

## Which obstructions are detected?

Write $E=\{n\ge1:r_n\ne2\}$, which also keeps rank zero and all odd starts.

| Global situation | Frequency of $E$ | Contribution to the reciprocal sum over $P$ |
| --- | --- | --- |
| All vertices reach 1 | Empty | Zero |
| A different cycle exists, with or without escaping components | Positive lower density | Rank one alone forces divergence |
| No different cycle, but some vertex escapes | Zero upper Banach density | Rank three forces divergence |

In particular a different cycle exists exactly when the rank-one contribution diverges. The table makes no assertion about the size of the rank-three contribution in the second row.

To see the frequency column, three labels from the same component have rank zero if that component contains a different cycle, and rank two otherwise. Every component contains a positive lower density of whole three-label blocks. Meanwhile, starts for which the three labels span several components have zero upper Banach density by [the pair estimate](BinaryPairs.md). The same argument proves the stronger uniform sparsity of **all** odd ranks, including odd starts.

## Why the sum must diverge

### A copying lemma

Suppose a binary color $Q$ has both colors in positive proportions in every sufficiently large dyadic cell $[a2^k,(a+1)2^k)$. The proportion bound is uniform in $a$, although the threshold for $k$ may depend on $a$. For an invariant color with both sides of positive lower density, this follows from [the two dilation estimates](Consecutive.md) and the sparsity of changes along the integer line. Modifying the color on a uniformly sparse set preserves this property.

Suppose further that $Q(2a)$ and $Q(2a+1)$ both equal $Q(a)$ unless $2a\in F$. Then the reciprocal sum over $F$ diverges. The proof is the [dyadic cell argument](Consecutive.md) with one modification. Each exception at $2a$ now pays for up to two children with the wrong color. See [`CopiesExcept.diverges`](../Collatz/Copying.lean).

### Rank one

Let $B(x)$ indicate that $x$ feeds a cycle disjoint from 1. If there is any such cycle, $B$ and its complement have positive lower density. Use the color

$$
Q(a)=B(a)\land B(a+1).
$$

This differs from $B$ only at a change of color, a uniformly sparse set. By invariance, the three bits at the even start $2a$ are

$$
(B(a),\ B(2a+1),\ B(a+1)).
$$

$Q(a)$ is the conjunction of the two exterior bits, and the two child colors are the conjunctions of the adjacent pairs. These three conjunctions agree unless exactly two of the bits are true. When exactly two are true, those two vertices cost zero in the rank formula and the remaining one costs one. So every copying failure is a rank-one even start. Apply the copying lemma.

### Rank three

Assume there are no other cycles. Color a vertex by whether it reaches 1. If some vertex escapes, both colors have positive lower density. Every copying failure at $2a$ has different colors on $2a$ and $2a+1$, since $2a$ has the color of $a$. The three labels then span at least two components, each with rank capacity two. Their rank is three. Again apply the copying lemma.

The converse to the test is immediate. If all labels reach 1 then all the ranks in question are two.

## Finite certificates

[`odd_rank_square`](../Collatz/RankFrequency.lean) bounds the number of odd ranks in **every** interval of length $2^{H^2}$ by $C2^{H^2}/H$. It does this by covering them with the finite-time set `Unresolved`. An unresolved start may still have even rank. Likewise, a finite superset gives only an upper bound on the minimum. Neither test establishes a counterexample.
