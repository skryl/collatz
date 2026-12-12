# Lean development

The project uses Lean 4.35.0-rc2. The ordinary map comes from the pinned [AxiomMath implementation](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42). The [manifest](../lake-manifest.json) pins Mathlib at `065356127b1dc0016f66b7283ce0ce2c4055aa55` and fixes all transitive package revisions.

**Status.** The positive lower density implication has a checked proof. Universal convergence remains open. The three hypotheses of the main implication are visible in [Coverage.lean](Collatz/Coverage.lean). No unconditional theorem named `collatz_conjecture` is claimed.

## What has been proved

* [Orbit](Collatz/Orbit.lean) proves that ordinary and shortcut convergence agree, including the time-zero visit. A failing positive orbit has a failing target coprime to three. Descent below every start above 1 would suffice by strong induction.
* [Density](Collatz/Density.lean) and [Predecessors](Collatz/Predecessors.lean) derive `failure_positive_density`. If one positive integer fails, there are positive integers $d$ and a cutoff $N$ such that $X\le d\,\#\{1\le n\le X:n\text{ fails}\}$ for every $X\ge N$. The proof uses [the actual endpoint theorem](https://github.com/AxiomMath/CollatzPositiveDensity/blob/c2e1f71e5ac8f54292d633cda70d23853c4e2c42/CollatzPosDens/Main/EndpointNotThreeDvd.lean), its positive real density constant, and a floor inequality. It also proves positive lower density of convergence.
* [Counts](Collatz/Counts.lean) and [Gaps](Collatz/Gaps.lean) count anchors from 1 through $X$. A width-$D$ window includes offsets $0$ through $D-1$. For $D\ge1$ the relevant hits run through $X+D-1$. The sum of the excesses of successive gaps over $D$, using sentinels 0 and $X+D$, equals the number of misses.
* [Budget](Collatz/Budget.lean) and [DecideBudget](Collatz/DecideBudget.lean) handle the number of odd inputs before first arrival. The Boolean checker is proved equivalent to the existential visit predicate. For a positive start $n$ and budget $k$ it needs at most $\lfloor\log_2 n\rfloor+2k$ shortcut steps. Kernel examples include 12 missed anchors at $(X,D,k)=(64,4,3)$ and none at $(100,5,7)$.
* [Gains](Collatz/Gains.lean) proves the exact change when both sample and width double, the product of conditional survival fractions, and a second-moment lower bound for each gain. It derives a vanishing subsequence **if** cumulative gains are unbounded. Each row keeps its budget fixed. A zero denominator contributes gain zero.
* [Parity](Collatz/Parity.lean) proves the parity-word bijection, affine lifting, and periodicity of balanced mergers. [PrefixTransfer](Collatz/PrefixTransfer.lean) gives the finite lower bound for missed windows by counting failures on merged residue classes, including incomplete final periods.

## Remaining proof obligations

[Reduction.lean](Collatz/Reduction.lean) defines all three estimates in the implication `conjecture_of_critical_windows`.

| Hypothesis | Meaning | Status |
| --- | --- | --- |
| `UniformPrefixTransfer` | Under a positive lower density of failures, some fixed fraction of the input bits may be prescribed, retaining a positive lower proportion of failures in every resulting class. | [Paper argument](../notes/CollatzUniformCoverage.md). Lean proof pending. |
| `MergerAbundance` | At each fixed coefficient and fixed prefix fraction, a positive fraction of binary prefixes give a balanced merger by the prefix length. | [Paper argument](../notes/CollatzFusionProbability.md). Lean proof pending. |
| `SparseWindows (criticalWidth A)` | For one fixed $A>0$, the missed fraction at width $\lfloor\exp(A\sqrt{\log X})\rfloor$ becomes arbitrarily small at arbitrarily large $X$. | Open. |

## Reproduce

With Git and [Elan](https://github.com/leanprover/elan) installed, run from the repository root. The Mathlib cache is optional. The first build compiles over a thousand files from the density project and can take significant time and disk space.

~~~sh
lake exe cache get
make check-lean
~~~

The default project builds the [Collatz library](Collatz.lean). Four previous standalone standard-library proofs are also checked, with warnings as errors. Use `make check-std` to run only those four. Set `LEAN_NUM_THREADS` to limit parallel jobs on smaller machines.

[Audit.lean](Audit.lean) independently restates the target map and quantifiers, checks the density implication's type and rejects imports of the upstream statement-only challenge. It collects transitive axiom dependencies for every declaration in the imported project and density modules. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. A conditional theorem can pass this audit while still having hypotheses. The audit does not discharge them.

For a separate replay of all imported and project declarations into an empty kernel environment, run `make replay-lean`. This uses Lean's own kernel. It is a more expensive check than building the project and listing axioms.
