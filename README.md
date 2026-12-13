# Collatz hypergraph in Lean

**The unordered triples recover the entire directed Collatz map.** Even after discarding all edge indices, orders and multiplicities, the only permutation preserving every triple is the identity. See [the reconstruction and rigidity proof](notes/Triples.md).

**Count vertices minus distinct contained triples.** For any three distinct required vertices, minimize that difference over all finite sets containing them. [The minimum is exactly two for every choice of three vertices if and only if Collatz holds](notes/Rank.md). The minimum has an exact formula even if the hypergraph is disconnected.

**Finite sets detect additional cycles.** In the graph where sharing a triple makes two vertices neighbors, a vertex belongs to a finite set of minimum degree three exactly when it lies on a cycle disjoint from 1. The finite sets of minimum degree four are exactly unions of whole such cycles. See [cliques and finite elimination](notes/Elimination.md).

**The unit core has sharp vertex expansion $2/5$.** Keep only triples on vertices coprime to three. Every nonempty finite set in this core has at least two exterior neighbors per five vertices, with examples approaching this ratio in every component. In the full hypergraph, arbitrarily small boundary ratios arise exactly on sets containing arbitrarily long segments of doubling multiples of three. See [the weight certificate and the sharpness construction](notes/Expansion.md).

**Deleting $1,\ldots,N$ leaves at least $\lceil N/2\rceil$ pieces.** Add exactly one piece for each original component with no periodic vertex among the deleted labels. Every component has continuum many ends, but at most one of these can be closed under following the Collatz step at all cutoffs. [Cuts and ends](notes/Ends.md) explains how this distinguishes forward escape from inverse branching.

**Finite neighborhoods detect the cycle versus escape alternative.** A vertex is singled out globally by one finite rooted neighborhood exactly when its component contains a directed cycle. Otherwise every finite neighborhood at that vertex occurs arbitrarily far out in every component. Among labels below $2^k$, radius $\lceil5k/3\rceil+11$ suffices for separation. [Neighborhoods](notes/Neighborhoods.md) explains the bounds and how the two results fit together.

**Every component contains consecutive blocks of any fixed length in every sufficiently large relative interval.** The first term may be restricted to any arithmetic progression. For targets coprime to three, all starts in a block reach the target at a common time within a constant of the halving lower bound. See [synchronization and location](notes/Synchronization.md) for the exact quantifiers and proof.

A consequence is [finite-state rigidity](Collatz/Automata.lean). No finite digit automaton can distinguish the two sides of a proper invariant cut, even when restricted to one arithmetic progression, in any integral base greater than one and with finitely many initial errors allowed.

**Selecting the indices.** A digit rule accepting a positive upper density of indices still allows whole blocks in every component. Collatz is equivalent to having at least one convergent term in each sufficiently late selected block. The [sampling theorem](notes/AutomaticSampling.md) also classifies when a fixed deadline synchronizes a positive fraction of selected affine families.

**Counting individual vertices.** Fix a positive vertex $x$ and a progression $r+mk$ with $m>0$ and $r,k\ge 0$. There is a constant $C$ depending on $x,m,r$ such that, for every integer $d\ge 0$, at least $2^d$ distinct positive terms at most $C\cdot 22^d$ lie in the component of $x$.

This is [`component_growth`](Collatz/Growth.lean). The proof uses congruences and the two local Collatz rules. It requires no trajectory search or assumption of convergence.

**Connectivity remains open.** To prove Collatz via the neighborhood theorem one would need to prove isolation at every vertex and exclude cycles disjoint from 1. The [exact reduction](Collatz/Isolation.lean) is `conjecture_iff_isolation`.

## Model and exact reductions

On the positive integers let $T(n)=n/2$ for even $n$ and $T(n)=3n+1$ for odd $n$. Give each $n$ the unordered hyperedge

$$E_n=\{n,T(n),T^2(n)\}.$$

All three vertices are distinct. Consecutive triples share $T(n)$ and $T^2(n)$. They coincide precisely for $n\in\{1,2,4\}$. Indices may thus label the same edge. [Basic](Collatz/Basic.lean) and [Overlap](Collatz/Overlap.lean) formalize these facts and the two connectivity relations.

| Lean theorem | What it proves |
| --- | --- |
| [`points_iff`](Collatz/Orientation.lean) | The arrow from each vertex is definable using only triple incidence and equality. |
| [`triple_rigidity`](Collatz/Rigidity.lean) | Every permutation of the vertices preserving the unordered triples in both directions fixes all vertices. |
| [`optimal_length_iff`](Collatz/Arity.lean) | Three is the unique consecutive window length with distinct entries everywhere and at least two common vertices in consecutive windows. |
| [`triple_iff_triangle`](Collatz/Cliques.lean) | Every three pairwise co-occurring vertices form a triple. No four vertices occur pairwise. |
| [`conjecture_iff_elimination`](Collatz/Elimination.lean) | Collatz is equivalent to finite vertex elimination together with isolation of each rooted type. |
| [`degree_four_iff`](Collatz/FiniteCore.lean) | Finite sets of minimum degree four consist of whole cycles disjoint from 1. |
| [`rank_formula`](Collatz/Rank.lean) | The minimum deficit is the maximum number of required vertices selectable subject to the component constraints. |
| [`rank_trichotomy`](Collatz/Losses.lean) | Two counts distinguish the known component, the basin of a different cycle, and escape. |
| [`core_expansion`](Collatz/Expansion.lean) and [`core_optimal`](Collatz/Sharpness.lean) | The outer vertex boundary constant on the unit core is exactly $2/5$ in every component. |
| [`small_boundaries_iff`](Collatz/Amenability.lean) | Characterization of all sets supporting arbitrarily small boundary ratios in the full hypergraph. |
| [`cut_equation`](Collatz/CutCount.lean) | Exact count after deletion, also within any union of components. |
| [`component_ends`](Collatz/Splitting.lean) and [`escapes_iff_forward`](Collatz/ForwardEnds.lean) | Uncountably many nonisolated ends per component. A forward end exists exactly in an escaping component. |
| [`ball_frequency`](Collatz/Frequencies.lean) | Each fixed finite neighborhood type has a rational frequency with bounded counting error. |
| [`ball_separates`](Collatz/Isolation.lean) | A logarithmic radius distinguishes bounded labels. [A lower bound](Collatz/LongRays.lean) shows this order is necessary. |
| [`isolated_iff_cyclic`](Collatz/Isolation.lean) | A vertex has a globally unique finite rooted neighborhood exactly when its component contains a directed cycle. |
| [`escaping_copy`](Collatz/Acyclic.lean) | Every finite neighborhood of an escaping vertex occurs arbitrarily far out in every component. |
| [`tail_dichotomy`](Collatz/TailWindows.lean) | After deleting the first $N$ vertices, each component is either a single ray of doublings or still contains whole blocks in every sufficiently large relative interval. |
| [`local_cut_constant`](Collatz/Locality.lean) | A fixed-radius neighborhood rule cannot separate surviving components, even with finitely many exceptional labels. |
| [`linked_iff_meet`](Collatz/Connectivity.lean) | Vertices are connected exactly when their paths share a vertex, possibly at different times. |
| [`chain_iff_linked`](Collatz/Overlap.lean) | A chain of triples sharing at least two vertices per link induces the same partition as ordinary vertex connectivity. |
| [`connected_iff_conjecture`](Collatz/Connectivity.lean) | Global connectivity is equivalent to every positive integer reaching 1. |
| [`connected_iff_noProperCut`](Collatz/Connectivity.lean) | Connectivity is equivalent to constancy of every predicate satisfying $S(n)\iff S(T(n))$ on positive integers. |
| [`conjecture_iff_progression`](Collatz/Coverage.lean) | It suffices to prove convergence for all terms after any fixed cutoff in a single progression. |
| [`conjecture_iff_sparse`](Collatz/Growth.lean) | It suffices to rule out the stated lower bound for nonconverging terms in a single progression. |
| [`family_supply_iff`](Collatz/Windows.lean) | Compatible slopes for simultaneous affine families are exactly those whose ratios are integer powers of six. |
| [`located_block`](Collatz/Windows.lean) | A block of a fixed length can be placed in any sufficiently distant relative interval with simultaneous arrival at a prescribed target coprime to three. |
| [`conjecture_iff_automatic`](Collatz/Automata.lean) | Collatz is equivalent to eventual finite-state recognition of the convergent indices on a chosen progression. |
| [`automatic_sync_iff`](Collatz/Deadlines.lean) | Exact criterion for positive-density synchronization at one fixed deadline under a digit restriction. |
| [`conjecture_iff_automatic_blocks`](Collatz/Deadlines.lean) | It suffices to have one convergence witness per sufficiently late selected block. |

## How the counting bound works

### 1. A uniform supply of predecessors

Fix $m,r$ and a cutoff $K$. [`uniform_progression`](Collatz/Coverage.lean) proves

$$\exists B\;\forall x\ge 1,\quad 3\nmid x\ \Longrightarrow\ \exists k>K,\;\exists j\le B,\quad T^j(r+mk)=x.$$

The same $B$ works for all those targets. The theorem gives no numerical value for $B$. The restriction on $x$ matters. Every predecessor of a multiple of three is itself a multiple of three, so a progression such as $1+3k$ could never reach such a target.

For a fixed residue class, let $P(b,n)$ mean that no positive start in that class reaches $n$ within $b$ steps. [Barrier](Collatz/Barrier.lean) records two properties. A failure persists for smaller budgets, and a failure at $T(n)$ for $b+1$ steps implies a failure at $n$ for $b$ steps.

Suppose there were failures for arbitrarily large budgets at targets coprime to three. [`Barrier.every_residue`](Collatz/Progressions.lean) would put failures in every residue class, even at budget zero. This contradicts the choice of starting class. A narrower class excludes the first $K+1$ terms.

### 2. Why failures would spread

* For odd $m$, choose $d>0$ with $2^d\equiv1\pmod{3m}$ and write $q=2^d-1$. Some class modulo $q$ coprime to three carries failures for arbitrarily large budgets.
* [Lifting](Collatz/Lifting.lean) shows the same for every refinement modulo $q3^k$. Cubing the multiplier adds one base-three digit of precision. Zero, one or two applications of the new multiplier select any value of the next digit.
* [Transport](Collatz/Transport.lean) shows how doubling and taking an odd predecessor move these classes. Dropping a factor of three from $q$ costs one digit. Extra doublings let us keep the next seed coprime to three.
* Once the modulus is coprime to six, $D(a)=2a$ and $A(a)=3a+1$ are permutations. Closure in one direction around each finite cycle gives closure in both. Since $D(A(a))=6a+2$ and $A(D(a))=6a+1$, the classes are closed under adding one. [Permutation](Collatz/Permutation.lean) proves this gives every residue.
* [Dyadic](Collatz/Dyadic.lean) restores factors of two. For an even target residue modulo $2m$, double a representative modulo $m$. For an odd residue $r$, double a representative of $(3r+1)/2$ modulo $3m$ and undo the odd rule.

### 3. Counting distinct vertices

Choose a vertex $a\equiv 1\pmod 6$ in the component. [Branching](Collatz/Branching.lean) gives every odd parent $u$ coprime to three two odd children $v$ with $3v+1=2^j u$, $1\le j\le6$. The two children have residues 1 and 2 modulo three. Each is at most $22u$. The odd part of $3v+1$ determines its parent, so distinct parents cannot share a child. Counts are within a single level, since different levels may overlap.

Level $B+d$ supplies $2^{B+d}$ targets up to $22^{B+d}a$. Transfer them into the progression using the uniform bound. A start is at most $2^B$ times its target, and [one start can cover at most $B+1$ targets](Collatz/Count.lean). Since $B+1\le2^B$, there are at least $2^d$ distinct starts. One admissible constant is $C=2^B22^B a$.

## The unresolved estimate

By [`cut_growth`](Collatz/Growth.lean), both sides of any proper invariant cut must satisfy the lower bound, with possibly different constants. In particular, if even one positive integer fails to reach 1, the set of all such integers satisfies the bound in **every** progression.

For a chosen progression, the exact remaining condition in `conjecture_iff_sparse` is that **for every** $C$ there exists a depth $d$ with **fewer than** $2^d$ nonconverging terms up to $C\cdot22^d$. A zero-density estimate alone would allow the lower bound. Checking that a value has not reached 1 by a finite deadline does not establish nonconvergence.

## Build and verify

This standalone branch uses Lean 4.35.0-rc2, matching the toolchain on `main` at `6f250a4`. It imports only Lean's standard library and its own modules. With [Elan](https://github.com/leanprover/elan) installed, run

```sh
lake --wfail build
lake env leanchecker Collatz
```

On Linux with Bash, Bubblewrap and user namespaces available, [`./verify.sh`](verify.sh) runs both checks above, exports the public theorems with their dependencies and runs `lake check --paranoid --from-export` on that file. This checks the proofs with six kernels and rejects nonstandard axioms. The script identifies public theorem declarations at the start of a line in the `Collatz` namespace.

If a minimal Linux image lacks the `/run/user` mount point required by Lake, a temporary mount namespace can provide it for the check.

```sh
bwrap --bind / / --tmpfs /run --dir /run/user --dev /dev --proc /proc --die-with-parent ./verify.sh
```

To inspect specific statements and dependencies, run

```sh
lake env lean --stdin <<'LEAN'
import Collatz
open Collatz
#print Many
#check points_iff
#check triple_rigidity
#check isolated_iff_cyclic
#check ball_separates
#check escaping_copy
#check triple_iff_triangle
#check degree_four_iff
#check rank_formula
#check conjecture_iff_rank_two
#check core_expansion
#check core_optimal
#check cut_equation
#check escapes_iff_forward
#check uniform_progression
#check component_growth
#check located_block
#check conjecture_iff_automatic
#check conjecture_iff_sparse
#print axioms chains_iff_conjecture
#print axioms cut_growth
#print axioms conjecture_iff_sparse
LEAN
```

## Prior work

Arithmetic progression sufficiency is a known result. See Kenneth M. Monks, *The sufficiency of arithmetic progressions for the 3x+1 conjecture*, Proc. Amer. Math. Soc. **134** (2006), 2861–2872. For affine permutations and uniform inverse bounds, see K. Monks, K. G. Monks, K. M. Monks and M. Monks, [*Strongly sufficient sets and the distribution of arithmetic sequences in the 3x+1 graph*](https://arxiv.org/abs/1204.3904), §§3–4. Their map combines the odd step with one halving, and their sequence length counts inverse odd steps. Here the bound counts all ordinary steps. For comparison with work on the main branch, see [the window literature review](https://github.com/skryl/collatz/blob/6f250a458fba31f78de1d3bdb733f16055850c3a/notes/CollatzWindowLiterature.md) and the [close-powers argument](https://github.com/skryl/collatz/blob/6f250a458fba31f78de1d3bdb733f16055850c3a/formal/Collatz/MeanPowers.lean). The proof here uses integer arithmetic throughout, with a prescribed exponent period and one-sided approximation. No optimality or priority claim is made.
