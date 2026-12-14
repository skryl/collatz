# Collatz hypergraph in Lean

The vertices are positive integers. Each unordered edge consists of exactly three vertices, a label and its next two ordinary Collatz iterates. **Global connectivity remains open.** The following results describe the structure any counterexample must have.

## First agreement among three starts

For any fixed offsets $d,e$ and any interval of $2^k$ labels, the number of $n$ for which $n,n+d,n+e$ still give three distinct unordered edges after $2k$ steps is $O_{d,e}(2^k/(k+1))$. The [first agreement proof](notes/FirstMerge.md) gives more. Fix any window length $w+1$ and advance every label from $n$ through $n+w$ by two ordinary steps per binary digit of $n$. The starts leaving at least three distinct labels have **finite reciprocal sum**. These bounds are unconditional.

If there is a counterexample, then for every fixed $w\ge2$ the [weighted series](notes/Weighted.md) must diverge already over positive even starts with these properties. The two exterior labels $n,n+2$ have merged by the deadline, $n+1$ is in a different component, and the entire window has exactly two labels left. The missing step is to rule out that frequency of two-label windows.

## A finite test on unordered edges

At time $t$, count the even starts $0<n<X$ whose two labels $n,n+1$ have advanced to different unordered edges. [The comparison theorem](notes/Clocks.md) gives a uniform $O(X/\sqrt{\log X})$ bound once $t\ge 2\log_2 X$. Proving a bound with any fixed extra logarithmic power, even with $t$ chosen separately for each sufficiently large $X$, would prove connectivity. The count is executable in Lean as `finiteMiss t X`.

Replacing the edges by individual labels makes that improvement **impossible**, even with unlimited waiting. The edge test removes the disagreements caused by different phases on $\{1,2,4\}$.

## A smaller sufficient improvement

Write $L=\log_2 X$. The [weighted criterion](notes/Weighted.md) shows that even

$$
O\!\left(\frac{X}{\sqrt L\,\log_2 L\,(\log_2\log_2 L)^s}\right),\qquad s>3/2,
$$

would suffice for the edge comparison, including at any prescribed deadline per start. It would also suffice for the odd-rank count below. This bound remains open. The proof allows uneven counts across scales through an equivalent weighted series.

## The critical power of the logarithm

For $n\ge1$ define $r_n$ as the minimum of **vertices minus distinct contained edges** over finite vertex sets containing $n,n+1,n+2$. Let $A(X)$ count even $n<X$ with $r_n$ odd. The [critical exponent theorem](notes/Rate.md) gives

$$
A(X)=O\left(\frac{X}{(\log_2 X)^s}\right)
\quad\Longleftrightarrow\quad
s\le\tfrac12\ \text{ or Collatz holds}.
$$

This is checked for every real $s$. The bound at $1/2$ holds unconditionally. An upper bound with $s=0.501$, for example, would prove connectivity. The remaining task is to establish such a saving. The minimum itself need not be decidable by any prescribed finite search.

## An exact answer to a 2017 inverse problem

At every fork of the Collatz shortcut, the two branches eventually have unequal numbers of preimages. The first unequal counts differ by exactly **one**. The [proof and examples](notes/InverseLevels.md) answer both parts of [Palcoux's MathOverflow question](https://mathoverflow.net/questions/288807), including the conjectured list of record holders $2,20,182,1640,\ldots$. This comparison recovers the original three-node edges from the unlabeled shortcut arrows. The [prior work notes](notes/PriorWork.md) distinguish the proposed formulas, the proof and earlier related results.

## A one-bit test on three consecutive labels

The three consecutive labels defining $r_n$ need not form an edge. A second criterion uses the reciprocal sum over the same set of starts.

$$
\text{Collatz}\quad\Longleftrightarrow\quad
\sum_{\substack{n\ge 1,\ 2\mid n\\ r_n\text{ odd}}}\frac{1}{n+1}<\infty .
$$

[Even starts](notes/EvenStarts.md) explains why the parity of the minimum suffices. Any other cycle would force divergence from rank one alone. In the absence of other cycles, escape would force divergence from rank three. The [rank formula](notes/Rank.md) computes the minimum in terms of components. The [density project](density/README.md) supplies positive lower density of every component using AxiomMath's endpoint theorem and checks the equivalence for the real series.

**The set in the sum has zero upper Banach density unconditionally.** In fact, for every positive integer $H$ the number of odd ranks in any interval of $2^{H^2}$ labels is at most $C2^{H^2}/H$. The [binary counting proof](notes/BinaryPairs.md) works with integers in the root project. Proving convergence of the sum remains open. The [earlier criterion](notes/Consecutive.md) uses all starts with $r_n\ne2$.

## Structural results

* [Reconstruction and rigidity](notes/Triples.md). The unordered triples determine every directed arrow. The only incidence-preserving permutation is the identity.
* [Cliques and elimination](notes/Elimination.md). Finite sets of minimum degree three in the adjacency graph detect exactly the vertices on cycles disjoint from 1. Minimum degree four characterizes unions of whole such cycles.
* [Sharp expansion](notes/Expansion.md). Keep only triples on vertices coprime to three. Every nonempty finite set in this core has at least two exterior neighbors per five vertices, with examples approaching this ratio in every component. In the full hypergraph, arbitrarily small boundary ratios characterize sets containing arbitrarily long segments of doubling multiples of three.
* [Cuts and ends](notes/Ends.md). Deleting $1,\ldots,N$ leaves $\lceil N/2\rceil$ pieces plus one for every component with no periodic vertex among the deleted labels. Every component has continuum many ends, at most one of which can be closed under following the Collatz step at every cutoff.
* [Finite neighborhoods](notes/Neighborhoods.md). A vertex is singled out globally by one finite rooted neighborhood exactly when its component contains a directed cycle. Otherwise every finite neighborhood at that vertex occurs arbitrarily far out in every component. For labels below $2^k$, radius $\lceil5k/3\rceil+11$ suffices for separation.
* [Synchronization](notes/Synchronization.md). Every component contains consecutive blocks of any fixed length in every sufficiently large relative interval, with first term in any fixed arithmetic progression. For targets coprime to three all members can arrive together within a constant of the halving lower bound.
* [Automatic sampling](notes/AutomaticSampling.md). A digit rule accepting a positive upper density of indices still allows whole blocks in every component. No finite automaton can distinguish both sides of a proper invariant cut, even on one arithmetic progression with finitely many initial errors allowed.
* [Positive density](density/README.md). The optional project strengthens existence to linearly many disjoint blocks in every sufficiently large relative interval. It also gives a logarithmic common arrival bound and positive lower density of errors for any finite-state prediction of a proper invariant cut.

## Model and exact reductions

On the positive integers let $T(n)=n/2$ for even $n$ and $T(n)=3n+1$ for odd $n$. Give each $n$ the unordered hyperedge

$$E_n=\{n,T(n),T^2(n)\}.$$

All three vertices are distinct. Consecutive triples share $T(n)$ and $T^2(n)$. They coincide precisely for $n\in\{1,2,4\}$. Indices may thus label the same edge. [Basic](Collatz/Basic.lean) and [Overlap](Collatz/Overlap.lean) formalize these facts and the two connectivity relations.

| Lean theorem | What it proves |
| --- | --- |
| [`first_split`](Collatz/FirstSplit.lean) | Exact first unequal inverse count, its sign and its size at every shortcut fork. |
| [`champion_iff`](Collatz/Champions.lean) | The strict records from 2 onward are precisely $(9^r-1)/4$ for $r\ge1$, with scores $2r+2$. |
| [`shortcut_rigidity`](Collatz/Restore.lean) | Every permutation commuting with the shortcut is the identity. |
| [`points_iff`](Collatz/Orientation.lean) | The arrow from each vertex is definable using only triple incidence and equality. |
| [`triple_rigidity`](Collatz/Rigidity.lean) | Every permutation of the vertices preserving the unordered triples in both directions fixes all vertices. |
| [`optimal_length_iff`](Collatz/Arity.lean) | Three is the unique consecutive window length with distinct entries everywhere and at least two common vertices in consecutive windows. |
| [`triple_iff_triangle`](Collatz/Cliques.lean) | Every three pairwise co-occurring vertices form a triple. No four vertices occur pairwise. |
| [`conjecture_iff_elimination`](Collatz/Elimination.lean) | Collatz is equivalent to finite vertex elimination together with isolation of each rooted type. |
| [`degree_four_iff`](Collatz/FiniteCore.lean) | Finite sets of minimum degree four consist of whole cycles disjoint from 1. |
| [`rank_formula`](Collatz/Rank.lean) | The minimum deficit is the maximum number of required vertices selectable subject to the component constraints. |
| [`rank_trichotomy`](Collatz/Losses.lean) | Two counts distinguish the known component, the basin of a different cycle, and escape. |
| [`Trio.first_merge`](Collatz/FirstMerge.lean) | For three affine labels driven by one binary input, the sum of the proportions still pairwise unmerged is bounded independently of the horizon. |
| [`three_edges_bound` and `wide_harmonic`](Collatz/ThreeClocks.lean) | An inverse-logarithmic bound for three distinct edges and a finite harmonic sum for windows with three surviving labels. |
| [`conjecture_iff_excursions`](density/ComponentDensity.lean) | It suffices to prove convergence of the weighted series on the two-label windows above. |
| [`pair_square`](Collatz/PairCount.lean) | Uniform square-root bound on pairs still separated at a fixed ordinary deadline. |
| [`sparse_switches`](Collatz/UniformSparsity.lean) | The boundary of every invariant coloring along the integer line has zero upper Banach density. |
| [`odd_rank_square`](Collatz/RankFrequency.lean) | In every interval of length $2^{H^2}$ the fraction of odd ranks is at most $C/H$. |
| [`clock_rate`](density/ComponentDensity.lean) | Even starts that never meet on labels at equal times have critical logarithmic exponent exactly $1/2$. |
| [`edge_exponent`](density/ComponentDensity.lean) | The improved count for unordered edge agreement is equivalent to connectivity. |
| [`weighted_edges` and `weighted_parity`](Collatz/WeightedCriterion.lean) | Under positive component densities, a finite weighted sum over either exceptional set is equivalent to connectivity. |
| [`conjecture_iff_iterated_edges` and `conjecture_iff_iterated_parity`](density/ComponentDensity.lean) | The density input and real series estimates give the smaller sufficient improvement above. |
| [`finite_edge_criterion`](Collatz/EdgeTest.lean) | The time can be chosen separately on each prefix in the finite counting test. |
| [`rate_criterion`](Collatz/RateCriterion.lean) | Under positive component densities, any fixed extra logarithmic power in the even-start count suffices for Collatz. |
| [`parity_rate`](density/ComponentDensity.lean) | Uses the proved component density input and identifies exactly which real exponents give upper bounds. |
| [`conjecture_iff_even_rank`](density/ComponentDensity.lean) | The reciprocal sum over even starts of odd rank converges exactly when the hypergraph is connected. |
| [`harmonic_criterion`](Collatz/Consecutive.lean) | With positive density of three-label blocks, a finite reciprocal sum of consecutive rank exceptions suffices. |
| [`conjecture_iff_harmonic_rank`](density/ComponentDensity.lean) | The optional project supplies the density theorem and checks the criterion for a real series. |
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

## Counting with only the standard library

Fix a positive vertex $x$ and a progression $r+mk$ with $m>0$ and $r,k\ge0$. [`component_growth`](Collatz/Growth.lean) gives a constant $C$ depending on $x,m,r$ such that, for every integer $d\ge0$, at least $2^d$ distinct positive terms at most $C\cdot22^d$ lie in the component of $x$.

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

### 4. What remains for this bound

By [`cut_growth`](Collatz/Growth.lean), both sides of any proper invariant cut must satisfy the lower bound, with possibly different constants. In particular, if even one positive integer fails to reach 1, the set of all such integers satisfies the bound in **every** progression.

For a chosen progression, the exact remaining condition in `conjecture_iff_sparse` is that **for every** $C$ there exists a depth $d$ with **fewer than** $2^d$ nonconverging terms up to $C\cdot22^d$. This elementary bound alone is compatible with zero density. The [optional project](density/README.md) strengthens the lower bound to positive lower density. Checking that a value has not reached 1 by a finite deadline does not establish nonconvergence.

## Build and verify

The root project uses Lean 4.35.0-rc2, matching the toolchain on `main` at `6f250a4`. It imports only Lean's standard library and its own modules. The [separate density extension](density/README.md) pins Mathlib and the external endpoint proof. With [Elan](https://github.com/leanprover/elan) installed, run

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
#check first_split
#check champion_iff
#check shortcut_rigidity
#check points_iff
#check triple_rigidity
#check isolated_iff_cyclic
#check ball_separates
#check escaping_copy
#check triple_iff_triangle
#check degree_four_iff
#check rank_formula
#check conjecture_iff_rank_two
#check harmonic_changes
#check harmonic_criterion
#check pair_square
#check sparse_switches
#check odd_rank_square
#check parity_criterion
#check rate_criterion
#check parity_peaks
#check even_clock_obstruction
#check phase_or_face
#check late_upper
#check finite_edge_criterion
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

Arithmetic progression sufficiency is a known result. See Kenneth M. Monks, *The sufficiency of arithmetic progressions for the 3x+1 conjecture*, Proc. Amer. Math. Soc. **134** (2006), 2861–2872. For affine permutations and uniform inverse bounds, see K. Monks, K. G. Monks, K. M. Monks and M. Monks, [*Strongly sufficient sets and the distribution of arithmetic sequences in the 3x+1 graph*](https://arxiv.org/abs/1204.3904), §§3–4. Their map combines the odd step with one halving, and their sequence length counts inverse odd steps. Here the bound counts all ordinary steps. For comparison with work on the main branch, see [the window literature review](https://github.com/skryl/collatz/blob/6f250a458fba31f78de1d3bdb733f16055850c3a/notes/CollatzWindowLiterature.md) and the [close-powers argument](https://github.com/skryl/collatz/blob/6f250a458fba31f78de1d3bdb733f16055850c3a/formal/Collatz/MeanPowers.lean). The root project uses integer arithmetic throughout, with a prescribed exponent period and one-sided approximation. No optimality or priority claim is made.
