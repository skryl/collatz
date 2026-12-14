# The density extension

The [root project](../README.md) uses only Lean and its standard library. This separate Lake project connects it to the proved [AxiomMath endpoint theorem](https://github.com/AxiomMath/CollatzPositiveDensity/blob/c2e1f71e5ac8f54292d633cda70d23853c4e2c42/CollatzPosDens/Main/EndpointNotThreeDvd.lean) and Mathlib. The hypergraph still has the same unordered three-node edges. All statements below are proved without assuming Collatz.

## First agreement and two remaining labels

The [first agreement argument](../notes/FirstMerge.md) gives three unconditional convergent reciprocal series in [ComponentDensity](ComponentDensity.lean). `three_outcomes_summable` concerns any fixed length of window with at least three labels left after two steps per bit of its left endpoint. `three_phases_summable` and `three_components_summable` concern three fixed offsets with distinct equal-time classes or distinct components. `conjecture_iff_excursions` and `conjecture_iff_iterated_excursions` reduce connectivity to controlling a specific two-label configuration.

## The exact logarithmic exponent

Let $A(X)$ count the even positive starts below $X$ with odd rank, as defined below. [ComponentDensity](ComponentDensity.lean) proves `parity_rate` for every real $s$.

$$
A(X)=O(X/(\log_2 X)^s)\quad\Longleftrightarrow\quad s\le1/2\ \text{or Collatz holds}.
$$

The constant and the threshold for $X$ can depend on $s$. See [the proof](../notes/Rate.md) and [the real power comparisons](ComponentDensity/LogRate.lean). For any proper invariant coloring, `cut_critical_exponent` says that the number of adjacent changes has such a bound exactly when $s\le1/2$.

## Equal-time tests

[Clocks and unordered edges](../notes/Clocks.md) uses the same positive density input. For positive even starts, `clock_rate` and `clock_deadline` rule out a fixed improvement beyond $1/2$ when comparing individual labels at any common time. For comparison of unordered edges, `edge_exponent` shows that the improvement is equivalent to Collatz. The form `conjecture_iff_finite_count` uses an executable count. The proof leaves the improved upper bound open.

## Weighted series and iterated logarithms

The [weighted test](../notes/Weighted.md) applies to the even-start count for both unordered edges and odd ranks. With $L=\log_2 X$, an upper bound of $O(X/(\sqrt L\,\log_2 L\,(\log_2\log_2 L)^s))$ for any $s>3/2$ would suffice to prove Collatz. See `conjecture_iff_iterated_edges`, `conjecture_iff_iterated_parity` and `iterated_deadline`. The real series versions are `conjecture_iff_weighted_edges` and `conjecture_iff_weighted_parity`. The stronger upper bound is open.

## Odd ranks at even starts

For positive $n$, take $r_n$ to be the minimum, over finite supersets of $n,n+1,n+2$, of vertices minus distinct contained three-node edges. The [even-start theorem](../notes/EvenStarts.md), `conjecture_iff_even_rank` in [ComponentDensity](ComponentDensity.lean), gives

$$
\text{Collatz}\quad\Longleftrightarrow\quad
\sum_{\substack{n\ge 1,\ 2\mid n\\ r_n\text{ odd}}}\frac1{n+1}<\infty .
$$

The root project proves that even the larger set of all odd ranks has zero upper Banach density. Here `no_other_iff_one_summable` proves that the rank-one part of this sum converges exactly when there is no other cycle. In the absence of other cycles, any escaping vertex would force divergence of the rank-three part. Existence of a different cycle is also equivalent to positive lower density of $r_n\ne2$ by `exceptional_frequency` and `no_other_iff_exceptional_sparse`.

## Consecutive terminals

Let $r_n$ be the minimum of vertices minus distinct contained edges over finite supersets of $n,n+1,n+2$. [`conjecture_iff_harmonic_rank`](ComponentDensity.lean) proves

$$
\text{Collatz}\quad\Longleftrightarrow\quad
\sum_{\{n\ge 1:\ r_n\ne 2\}}\frac1{n+1}<\infty .
$$

The proof has two independent ingredients. First, `three_block_density` supplies the density hypothesis for the [elementary argument](../notes/Consecutive.md). Second, [`harmonicFinite_iff`](ComponentDensity/Harmonic.lean) converts a dyadic integer bound into convergence of a nonnegative series. The Lean statement includes $n=0$, which contributes at most one.

A related theorem, `harmonic_cut`, shows that any partition into two nonempty unions of components has divergent reciprocal sum over the indices where $n$ and $n+1$ are on opposite sides. Taking one side to be the component of 1 gives `conjecture_iff_harmonic_switches`.

## Blocks and components

Fix a component, block length $L+1$, progression $r+mk$ with $m>0$, and integer $d>0$. There is a $D>0$ such that for every $X\ge D$ there are at least $X/D$ **disjoint** blocks $u,\ldots,u+L$ in the component with

$$
u=r+mk,\qquad X<u,\qquad u+L\le(1+1/d)X .
$$

The constant may depend on all the fixed parameters. The proof gives no useful numerical size for it. See [`Packed`](../Collatz/Packing.lean) for the integral formulation and [ComponentDensity](ComponentDensity.lean) for these consequences.

| Result | Scope |
| --- | --- |
| `component_packing` | Every component, however many there are. |
| `timed_packing` | For a fixed $t$ coprime to three, the members of each chosen block merge by one constant deadline $B$ and all reach $t$ at a common time at most $B+\lfloor10.46\log(u/t)\rfloor$. |
| `Rich.packed` and `rich_iff_dense` | After deletion of $1,\ldots,N$, exactly the pieces containing a unit modulo three have positive lower density. Such pieces still admit the disjoint blocks. |
| `automatic_component_density` | Restrict indices $k$ by any eventually automatic set of positive upper density. A positive lower density of all indices still yields whole blocks in the component. |
| `timed_automatic_iff` | A common fixed merger deadline and logarithmic arrival at $t$ on a positive lower density of selected affine families are possible exactly for positive upper density selection and pairwise slope ratios that are integer powers of six. |
| `escapes_iff_dense_copies` | A positive vertex escapes exactly when each of its finite rooted neighborhoods occurs at a positive lower density of vertices in every component. |
| `dense_prediction_errors` | A digit automaton predicting the side of a cut separating two rich pieces makes a positive lower density of whole-block errors, even on a same-base automatic sample of positive upper density. |
| `conjecture_iff_sparse_errors` | A single eventual digit rule with whole-block error rate tending to zero along a subsequence of cutoffs would suffice to prove Collatz. |

## How the external input is used

[Input](ComponentDensity/Input.lean) applies `positive_density_collatz_and_collatzAccel_reaches_of_not_three_dvd`. Only the ordinary-step estimate is used. It supplies many odd starts reaching $t$ in logarithmic time. [Bridge](ComponentDensity/Bridge.lean) verifies agreement of the maps and the counting conventions. Sending an odd start $n>t$ to $3n+1$ gives an injective supply of intermediate targets coprime to three, with the first ordinary step already completed.

[Delivery](ComponentDensity/Delivery.lean) combines these targets with the uniform inverse bounds from the root project. A bounded number of initial steps sends all members of each selected block to a common intermediate target, after which the endpoint estimate applies. The fixed merger deadline and the logarithmic arrival deadline are separate. The latter uses the natural logarithm. The arrival time can differ between blocks.

## Build and audit

Both projects use Lean 4.35.0-rc2. The [manifest](lake-manifest.json) pins AxiomMath and Mathlib. From this directory with Elan installed, run

```sh
lake --wfail build
./verify.sh
```

The first build can be substantial. To warm only the relevant Mathlib cache before building, the following Bash commands use the pinned dependency checkout.

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
mapfile -t deps < <(grep -rhoE 'import Mathlib\.[a-zA-Z0-9_.]+' .lake/packages/CollatzPosDens/CollatzPosDens --include='*.lean' | awk '{print $2}' | sort -u)
lake exe cache get "${deps[@]}"
```

The verification script replays this library with `leanchecker` and checks the axioms of each public theorem. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The proof imports the actual endpoint theorem. No challenge stubs enter the dependency chain.

`./verify.sh --paranoid` additionally exports the public theorems with their transitive dependencies and requests the six-kernel check. This requires Linux with Bubblewrap and working user namespaces. The proof export includes a large part of Mathlib and the upstream proof, so this check is much more expensive than the root audit.
