# 001 · Research plan for proving the full Collatz conjecture

Approved 12 December 2026. [Plan index](README.md) · [Implementation plan](002-implementation-and-archive.md)

## 1. Objective and proof strategy

The final deliverable is an unconditional, end-to-end Lean proof of the following statement for the ordinary Collatz map.

~~~lean
theorem collatz_conjecture :
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, collatz^[k] n = 1
~~~

Lead with coverage while pursuing independent approaches in parallel.

1. A counterexample implies a positive lower density of counterexamples.
2. A positive density of counterexamples forces a positive proportion of long intervals containing exclusively counterexamples.
3. Almost every interval of the required length contains an integer that reaches 1.
4. Derive universal convergence by contradiction.

**Step 3 is the principal unresolved mathematical problem.** Steps 1 and 2 also require integration into the formal proof.

## 2. Establish the formal foundation

### Phase 1 — Reproduce the external density theorem

- Create a Lake project and migrate compatible proofs from Lean 4.19.
- Pin [AxiomMath’s CollatzPositiveDensity](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42), using its Lean 4.35.0-rc2 and Mathlib versions.
- Build the implementation from source and audit the generalized predecessor-density theorem.
- Derive positive lower density of counterexamples. Every failing orbit contains a positive target coprime to three and all its predecessors fail.

This gives an alternative to Mazur’s predecessor-density release, whose archive returned download errors during planning. Phase 1 ends when Lean checks the implication and its mathematical dependencies.

### Phase 2 — Formalize the coverage reduction

For positive integers $X,D$, let $M_X(D)$ be the fraction of anchors $1\le n\le X$ for which every member of $n,\ldots,n+D-1$ fails to reach 1. The block may extend past $X$.

Formalize in order the equivalence of ordinary and shortcut convergence, binary parity words and residue lifting, affine trajectory formulas, pair and block synchronization estimates, positive probability of merger at critical widths, and transfer of failure density to binary residue classes. Use elementary arguments where possible.

Derive the contradiction from

$$
 M_X\!\left(\left\lfloor e^{A\sqrt{\log X}}\right\rfloor\right)\longrightarrow 0
$$

for a single fixed $A>0$ along an unbounded sequence of $X$. Phase 2 ends when the only remaining hypothesis of the conditional Lean theorem is this coverage estimate.

## 3. Attack the coverage estimate in parallel

| Team | Approach | Immediate target |
| --- | --- | --- |
| Coverage | Conditional probabilities across enlarging windows | Cumulative elimination of uncovered intervals |
| Inverse | Inverse-tree geometry and gap distribution | Total mass of long gaps |
| Arcs | Fourier analysis and Diophantine approximation | Spatial distribution of convergent starts |
| Clock | Real inverse offsets and rotation dynamics | Coverage at progressively shorter scales |
| Lower | Density transport and arithmetic progressions | Reduce modular routing and conditional sampling losses |
| Source | Literature, review and counterexamples | Audit assumptions and find stronger existing inputs |

Coordinate the approaches, develop the formal proof and combine compatible results.

### Phase 3A — Convert coverage into an exact gap problem

Set $X=2^L$ and $D=2^{\lfloor\sqrt L\rfloor}$. Let $S_k$ consist of the integers reaching 1 with at most $k$ odd inputs. Begin with $k=3L$ and expand the budget as necessary. Sort the members of $S_k$ through $X+D-1$, adding boundary points $0$ and $X+D$. Write $g_i$ for successive gaps. Target

$$
 \sum_i(g_i-D)_+=o(X).
$$

This controls the contribution of isolated large gaps. Develop exact computational certificates, then seek asymptotic bounds using the recursive inverse tree.

### Phase 3B — Derive a recursive coverage inequality

Use $T(2m)=m$ and $T(2m+1)=3m+2$. A missed window of length $2d$ requires simultaneous failure of its even and odd branches. Derive exact recurrences for these joint events, including the odd-step budgets.

For each doubling, let $r_j$ be the conditional fraction of missed windows acquiring a certified convergent member. The remaining missed fraction is

$$
 M_{\mathrm{final}}=M_{\mathrm{initial}}\prod_j(1-r_j).
$$

Seek lower bounds on cumulative conditional gains. Develop first and second moment estimates restricted to surviving windows and account for trajectory mergers.

### Phase 3C — Improve spatial coverage progressively

| Milestone | Window length | Goal |
| --- | --- | --- |
| Starting benchmark | $X/(\log X)^{0.296}$ up to a constant | Existing manuscript guarantee for every sufficiently large location |
| 1 | $X/(\log X)^B$ | Improve the exponent $B$ |
| 2 | $X\exp(-(\log X)^\delta)$ | Vanishing missed fraction for some $\delta>0$ |
| 3 | $X^{1-\delta}$ | Vanishing missed fraction for some $0<\delta<1$ |
| 4 | $X^\lambda$ | A power saving for sufficiently small fixed $\lambda>0$ |
| 5 | $\exp(A\sqrt{\log X})$ | Vanishing missed fraction for one fixed $A>0$ |

Milestone 5 closes the primary proof with Phase 2. Milestone 4 can also suffice if the saving exceeds the exponent required by the polynomial coverage criterion. Record dependencies, location uniformity and the order of limits.

## 4. Maintain independent routes

### Route B — Direct descent

Prove $\forall n>1,\ \exists k>0:\ T^k(n)<n$ and apply strong induction. Investigate variable-length parity certificates, residue trees and Diophantine restrictions on infinite paths avoiding descent that correspond to positive integers.

### Route C — Inverse-branch exhaustion

Partition convergent trajectories other than powers of two by the last odd input greater than 1, $u_j=(4^j-1)/3$ for $j\ge2$. Seek certified lower bounds for the densities of these disjoint predecessor sets whose finite partial sums approach one. Combine with Phase 1.

### Route D — Invariant-set rigidity

For the failure indicator $f$, use $f(2n)=f(n)$ and $f(2n+1)=f(3n+2)$. Investigate whether synchronization and multiplicative rotation estimates force zero density of failures. A zero-one law for bidirectionally invariant sets, together with positive lower density of convergence and Phase 1, would suffice.

## 5. Verification and publication

For each candidate advance, obtain two independent reviews, test exact inequalities and boundary cases, formalize the proof and its dependencies, and publish verified progress to skryl/collatz. Test methods on related maps with known nontrivial cycles. Keep the research record, references and reports current.

Final acceptance requires a clean source build, independent comparison of the statement, and an audit allowing only Lean’s standard foundational axioms of propositional extensionality, classical choice and quotient soundness. Exclude admitted proofs and unproved mathematical assumptions throughout the dependency graph.

## 6. Execution priorities

Start formal density integration, the exact gap recurrence and inverse-tree work together. Prioritize results that reduce the coverage problem or eliminate a formal dependency. After each cycle, reassess which route has made the strongest rigorous advance. Preserve obstructions and failed approaches that constrain future work. Completion requires the universal theorem to pass end-to-end verification.
