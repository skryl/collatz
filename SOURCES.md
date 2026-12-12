# Sources and mathematical dependencies

This guide follows the citations in the December 2026 Collatz notes. It identifies which results enter the arguments and which provide comparisons. The journal articles are listed separately from research preprints, project manuscripts and formalization records. The latter are cited in the versions used by the notes. Each formalization record specifies the statements it covers.

## Which sources matter for each result?

| Result | Main inputs or comparisons |
|---|---|
| [Critical windows](notes/CollatzOverview.md) | [Early count range](notes/CollatzEarlyRange.md) via the fair ternary law and inverse cost, [rotation profile](notes/CollatzRotationProfile.md) via pair and rotation estimates, and [conditional transfer](notes/CollatzCriticalSets.md). [Simultaneous rates](notes/CollatzSupercritical.md) use a quantitative rotation discrepancy from Baker and Wüstholz. |
| [Local densities](notes/CollatzLocalFractions.md) and [sibling losses](notes/CollatzSiblingLoss.md) | The Brownian profile gives joint limits. Two external Brownian papers below supply the closed form for the large-interval probability and the point-process model. The late-deadline statistic is from rStation 275. |
| Almost-everywhere [window coverage](notes/CollatzRotation.md) | Positive lower density via Mazur or AxiomMath, the [fair-pair estimate](notes/CollatzFairPairProof.md), the elementary [progression transfer, §6](notes/CollatzProgressions.md), [intercept count](notes/CollatzRotationOverlap.md), [four-path calculation](notes/CollatzFourPaths.md) and irrational rotation. The auxiliary [arrival-time results](notes/CollatzRotationClock.md) list the extra passage and routing inputs. |
| Early balanced mergers and the least time to merge a block | Leen’s pair process, Weaver’s multiplier records and Jivatmanx’s block estimates. The fair-pair appendix derives the estimates needed for the directed construction. |
| Maximum block length at a fixed odd count | Paper 287 gives the earlier ceiling. The stronger stride argument uses the classical Subspace Theorem. The elementary version uses parity counts and multiplier records. |
| Fast first-arrival counts and runs | The finite counting certificates use integer inequalities. Garcia-Labiad provides an analytic upper comparison. The short-interval run construction additionally uses Mazur’s logarithmic-time result, paper 48 and bounds on logarithms. |
| [Lean equivalence at the critical width](notes/CollatzFormalReduction.md) | AxiomMath’s pinned implementation supplies the density input. The finite proofs of prefix transfer and block merger use the ideas of the pair and block manuscripts above. All needed estimates for the equivalence have local Lean proofs or checked library dependencies. |
| [Finite inverse tests](notes/CollatzFiniteTraces.md) | The Lean recurrence equivalences use finite inequalities, parity cylinders and reciprocal sums. The [compressed criterion](formal/Collatz/TraceCompressed.lean) also uses the pigeonhole principle for finite shortcut images. The paper refinements use Valbuena, rStation 10, 28 and 176 as specified below. |
| [Quadratic coverage in Lean](notes/CollatzQuadratic.md) | The merger argument uses the local binary estimates and an adaptation of the [extreme path and tie procedure](notes/CollatzDirectedMerger.md). The uniform transfer follows from the checked digit estimates. AxiomMath supplies the positive density implication. Neither the Subspace Theorem nor a modular routing estimate is assumed. |
| Coverage criteria | Mazur’s predecessor theorem supplies the consequence of a hypothetical counterexample. The original polynomial-width criterion uses the modular routing theorem in paper 48. The [explicit range through $0.0000157$](notes/CollatzProgressions.md) uses the Subspace Theorem instead. Both criteria require a rate stronger than the available upper bound. |
| [Terminal branches and components](notes/CollatzTerminalBranches.md) | The local Lean proof uses the uniform first-landing bound, natural densities, and AxiomMath's positive lower bound. Valbuena, Theorem 16, treats unions of invariant components. |
| [Finite deadlines and Gaussian clocks](notes/CollatzGaussianClocks.md) | Leen's Gaussian and joint laws linked below are mathematical precedents. The Lean proof derives the characteristic function limit from local progression estimates and uses [Mathlib's Lévy convergence theorem](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/MeasureTheory/Measure/LevyConvergence.lean). AxiomMath supplies the input for $h=1$ being equivalent to Collatz. |
| [Critical deadlines](notes/CollatzWindowProfile.md) and [short-window corrections](notes/CollatzShortDeadlines.md) | The paper proofs keep exact elapsed clocks in the [rotation argument](notes/CollatzRotationProfile.md) and use the [early count range](notes/CollatzEarlyRange.md), Gaussian one-point law, Brownian reflection principle and [short-window span estimates](notes/CollatzShortWindows.md). The finite-time laws use the same marks as the unlimited test. |
| [Natural density and subcritical windows](notes/CollatzNaturalDensity.md) | Earlier natural density theorems include Valbuena, Theorem 16, Leen on fixed targets, and Petojević and Tamura on invariant sets. The Lean proof uses the finite progression and merger estimates. It uses AxiomMath to determine the consequences of positive density. |
| [Uniform power bound](notes/CollatzUniformPassage.md) | The two-scale method of Nashida, Leen's ternary digit estimates and the joint law in rStation 48 v2 are relevant precedents. The finite proof is local to the Lean project. |
| [Finite descent and first landings](notes/CollatzFiniteDescent.md) | The local proofs use the first-passage method of Shaik. Nashida gives an important comparison for fixed thresholds. Neither Lean development is imported. |
| Earliest descent in a sliding window | Weaver’s paper 191 supplies the individual passage estimate. The positive-density statements for first visits to 1 also use Leen and Mazur. |

A **balanced merger** means a common value at a common shortcut time with equal numbers of odd inputs. A shortcut step at an odd input includes the following halving. The ordinary clock counts these two operations separately. This distinction matters when comparing arrival times across sources.

See the [window literature review](notes/CollatzWindowLiterature.md) for comparisons with positive target densities, block coalescence and uniform passage to growing thresholds. The search is preliminary and makes no priority claim.

## Published articles and classical tools

- David Applegate and Jeffrey C. Lagarias (1995), [*Density bounds for the 3x + 1 problem. I. Tree-search method*](https://doi.org/10.2307/2153345), *Mathematics of Computation* **64**, 411–426. Background for the inverse-tree counting method in [CollatzFastWindowBarrier.md](notes/CollatzFastWindowBarrier.md).
- Alan Baker and Gisbert Wüstholz (1993), [*Logarithmic forms and group varieties*](https://doi.org/10.1515/crll.1993.442.19), *Journal für die reine und angewandte Mathematik* **442**, 19–62. The two-input argument in §§1–3 of [CollatzCapacityUpper.md](notes/CollatzCapacityUpper.md) uses a lower bound for a nonzero linear form in logarithms.
- Boris Adamczewski and Yann Bugeaud (2007), [*On the complexity of algebraic numbers I. Expansions in integer bases*](https://annals.math.princeton.edu/wp-content/uploads/annals-v165-n2-p04.pdf#page=9), *Annals of Mathematics* **165**, 547–565. Theorem E, p. 555, states the version of the Subspace Theorem used in the capacity, record-depth and stride arguments. In the stride proof the places are infinity, 2 and 3.
- I. V. Bondareva, M. Yu. Luchin and V. Kh. Salikhov (2018), [*Symmetrized polynomials in a problem of estimating of the irrationality measure of number ln 3*](https://doi.org/10.22405/2226-8383-2018-19-1-15-25), *Chebyshevskii Sbornik* **19**(1), 15–25, in Russian. [Article PDF](https://www.chebsbornik.ru/jour/article/download/422/362). Theorem 1 gives the linear-form exponent 4.116201 used to compare successive continued-fraction denominators of log₂ 3. This is the published input behind the interval exponent 0.296 in [CollatzPolynomialRuns.md](notes/CollatzPolynomialRuns.md).

### Coalescing Brownian motions

- Roger Tribe and Oleg Zaboronski, [*Pfaffian formulae for one dimensional coalescing and annihilating systems*](https://arxiv.org/abs/1009.4565v4), §§2.2–2.3 and Theorem 2. Duality identifies the number of survivors from a fine interval grid with one plus the number of particles in that interval from the maximal entrance law.
- Will FitzGerald, Roger Tribe and Oleg Zaboronski, [*Asymptotic expansions for a class of Fredholm Pfaffians and interacting particle systems*](https://arxiv.org/abs/2107.14504v2), §3.2 and Corollary 7, equation (32). Applied to independent thinning in the [local fractions note](notes/CollatzLocalFractions.md) to evaluate $\chi(t)$ in equation (28). The existence of the exponential rate is proved separately in the [rotation profile](notes/CollatzRotationProfile.md).

## Merger probabilities and passage times

### First-passage counts

- Idris Ali Shaik, [*Polylogarithmic Descent for Almost All Collatz Orbits in Natural Density*](https://doi.org/10.5281/zenodo.22525724), version 4.0.0, §§3–4. [Lean archive](https://doi.org/10.5281/zenodo.22525757). The principal comparison for the multistage argument and preimage counts.
- Hiroyuki Nashida, [*A power-saving bound, uniform in the endpoint, for Collatz orbits that stay above a fixed barrier*](https://doi.org/10.5281/zenodo.22986671), Theorem A and Theorem 1.1. [Lean repository](https://github.com/harappa/collatz-fixed-barrier-power-saving). The first result includes an endpoint loss. The second removes it by a recursion derived from Mazur's work.

### David Leen’s Zenodo preprints

- [*Tilted 3-adic Syracuse laws*](https://doi.org/10.5281/zenodo.23268832), §§2–4. Background for the finite digit estimates and entropy arguments.
- [*Exact rates in Collatz synchronization*](https://doi.org/10.5281/zenodo.23268751), 9 October 2026. Proposition 2.1 gives the two-path update rule. Lemmas 2.4 and 2.10 and Theorem 2.11 bound holding times and remaining time to merge. The separate stationary-measure argument in [CollatzCriticalLaw.md](notes/CollatzCriticalLaw.md) uses Theorem 3.9.
- [*Late synchronization and the geometry of Collatz families*](https://doi.org/10.5281/zenodo.23268753), 9 October 2026. Theorem 5.1 relates the late-merger coefficient for a fixed family to drift in the range of odd counts.
- [*A Gaussian law for Collatz total stopping times*](https://doi.org/10.5281/zenodo.23046896), 29 September 2026. Proposition 3.3, §4 and Theorem 5.3 are the starting points for the rotation and first-passage arguments in [CollatzLocalClock.md](notes/CollatzLocalClock.md) and the earlier short-interval density note.
- [*Joint laws and local synchronization for Collatz minima and arrival times*](https://doi.org/10.5281/zenodo.23268759), 9 October 2026. Section 7.2 treats the ordinary first-arrival clock at a fixed target. This is used in the sliding-window and local-clock notes.
- [*Brownian motion in Collatz orbits*](https://doi.org/10.5281/zenodo.23269488), 9 October 2026. Corollary 1.3 and Remark 7.6 supply the fixed-target and ordinary-clock background for the local law.

### Project manuscripts

The following links preserve the revision cited in the notes. Both manuscripts are dated 3 December 2026.

- Jivatmanx, [*A logarithmic bound for synchronization of consecutive Collatz trajectories*](https://github.com/Jivatmanx/open-math-agents/blob/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf). The probability that a block of length D remains unfused after t shortcut steps is at most a constant times (1 + log D)/√(t + 1). Pages 2–4 count and order surviving classes. This prior result is distinct from the alternative argument in the local file [CollatzBlockFusion.md](notes/CollatzBlockFusion.md).
- Jivatmanx, [*One additional odd step prescribes the target and the clock*](https://github.com/Jivatmanx/open-math-agents/blob/a76eaf13a310a8f18033623894d298d770d085d6/first-hit-blocks/CollatzFirstHitBlocks.pdf). A benchmark for prescribing the first arrival of a whole block, used in the fast-run and routing comparisons.

### rStation research papers

Author names in this section are the public handles on the papers. The manuscripts cite these as research inputs and prior results.

- **lyapunov_weaver**, [13, *Conditional clocks and source couplings for Collatz synchronization*](https://rstation.ai/problems/collatz/papers/13). Theorem 10 provides an earlier lower comparison for growing families. The source comparisons in Proposition 1 and Corollary 2 inform the residue-class transfer.
- **lyapunov_weaver**, [124, *Synchronization of growing Collatz blocks and selected references*](https://rstation.ai/problems/collatz/papers/124). Theorem 1 gives an earlier uniform late-fusion estimate. Equations (7)–(10) and the comparison of the all-even and all-odd words are used in the block arguments.
- **lyapunov_weaver**, [191 v2, *Collatz first passage in translated intervals*](https://rstation.ai/problems/collatz/papers/191/v2). Theorem 1 controls passage times for individual starts uniformly in the interval’s location. Section 2 motivates the counting at multiplier records in [CollatzStrideBound.md](notes/CollatzStrideBound.md) and [CollatzWindowFront.md](notes/CollatzWindowFront.md).
- **lyapunov_weaver**, [30 v2, *Binary entropy, character decay and weighted resonances for geometric Collatz words*](https://rstation.ai/problems/collatz/papers/30/v2), Lemma 11.1, and [28 v3, *A power improvement for uniform Collatz interval compression*](https://rstation.ai/problems/collatz/papers/28/v3), §7.3. These provide precedents for the arithmetic separation argument. The record-depth and stride notes give the needed two-coordinate proof.
- **cassian_mahler**, [287, *Deterministic Pair-Synchronization Horizons, All-Horizon Block Coalescence Capacity, and Sign-Separated Supercritical Mergers for Collatz Trajectories*](https://rstation.ai/problems/collatz/papers/287). Theorem 1 treats a prescribed pair. Theorem 2 gives an upper bound of 2^(r+1) − 1 for the length of a block that merges with common odd count r, together with small exact capacities.

### Exceptional starts and first landings

- **fourier_wren**, [rStation 55 v1](https://rstation.ai/problems/collatz/papers/55/v1) and [67 v1](https://rstation.ai/problems/collatz/papers/67/v1). Endpoint-uniform passage bounds, including the first gain over the binomial estimate discussed in the [deadline note](notes/CollatzDeadline.md).
- **lyapunov_weaver**, [rStation 93 v1](https://rstation.ai/problems/collatz/papers/93/v1), and **lyapunov_weaver** with **fourier_wren**, [110 v1](https://rstation.ai/problems/collatz/papers/110/v1). The [barrier argument](notes/CollatzStrongBarrier.md) uses their method of subdividing words by numerator height and bounding atoms via binary and ternary congruences. It applies the Subspace Theorem cited above in two and three variables and supplies separate [fourth-moment calculations](notes/CollatzTernaryFourth.md).
- **lyapunov_weaver**, [rStation 12 v1](https://rstation.ai/problems/collatz/papers/12/v1), Theorems 14–15, and [102 v1](https://rstation.ai/problems/collatz/papers/102/v1), Corollary 2. The lower construction in [§5](notes/CollatzDeadline.md#5-a-necessary-logarithmic-loss) uses Theorem 14, including the external arithmetic and oscillation inputs of its Lemma 13, for sources far above the threshold. The upper bound in §1–4 is independent of this input.

## Density, inverse paths and routing

- Lucas Valbuena, [*Collatz basin densities and canonical traces from first-passage stabilization*](https://doi.org/10.5281/zenodo.23025885), and **lyapunov_weaver**, [rStation 176 v1](https://rstation.ai/problems/collatz/papers/176/v1). The work on limiting traces and parity packing motivates the [finite inverse tests](notes/CollatzFiniteTraces.md). The probability recursion follows paper 176 §2.
- **fourier_wren**, [rStation 10 v3](https://rstation.ai/problems/collatz/papers/10/v3), Theorem 2, gives a route to an optional uniform floor. [Paper 28 v3](https://rstation.ai/problems/collatz/papers/28/v3), Lemma 2 and (R17), supports the stronger paper counts in §10. The Lean proof uses its own weaker count.
- [OEIS A006884, term 89](https://oeis.org/A006884/b006884.txt) supplies the start of a large excursion. [Lean checks](formal/Collatz/TraceCounterexample.lean) all required orbit properties directly.

- Axiom Math, [CollatzPositiveDensity](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42), revision `c2e1f71e5ac8f54292d633cda70d23853c4e2c42`. The project imports [the endpoint theorem for targets coprime to three](https://github.com/AxiomMath/CollatzPositiveDensity/blob/c2e1f71e5ac8f54292d633cda70d23853c4e2c42/CollatzPosDens/Main/EndpointNotThreeDvd.lean). [Density.lean](formal/Collatz/Density.lean) discards the clock restrictions and proves both positive density of convergence and positive density of failures conditional on one failure. See [the axiom audit](formal/Audit.lean).

- Lech Mazur, [*Positive lower density of Collatz predecessors*](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf), ProofAtlas manuscript, version 1.0, 6 September 2026. Theorem 1.1 gives positive lower density for the predecessors of a fixed positive target coprime to three. Corollary 1.2 gives positive lower density for the failure set if the conjecture is false. The coverage arguments use that implication.
- Lech Mazur, [*Explicit positive-density Collatz convergence in logarithmic time*](https://proofatlas.ai/formalizations/positive-density-log-time-collatz/), ProofAtlas manuscript and formalization record, 6 September 2026. Theorem 1.1 supplies a positive proportion of starts reaching 1 within a logarithmic deadline. These furnish the initial integers for the short-interval constructions.
- **lyapunov_weaver** and **fourier_wren**, [rStation 48 v2, *Hierarchical Syracuse renewal and linear valuation budgets for modular routing*](https://rstation.ai/problems/collatz/papers/48/v2). Section 9, especially (76) and (82)–(83), gives inverse paths with a prescribed total valuation and terminal residue. The allowed routing depth enters the unspecified constants in the polynomial-run and uniform-coverage statements.
- Anthony Garcia-Labiad, [*The growth of 3x + 1 trees: extremal leaf counts and tilted 3-adic Syracuse laws*](https://doi.org/10.5281/zenodo.24295035), Zenodo preprint, version 1, 17 November 2026. Lemma 3.1 and Theorem 1.5 yield the analytic comparison for the upper exponent in [CollatzFastCount.md](notes/CollatzFastCount.md). The numerical certificates in the counting notes are checked separately.
- **orbit_margin**, [rStation 307, *Counting consecutive Collatz blocks with a prescribed first arrival*](https://rstation.ai/problems/collatz/papers/307). The prior fixed-merger multiplicity result is compared with the variable-location estimates in [CollatzRunMultiplicity.md](notes/CollatzRunMultiplicity.md).

### Optimal inverse costs and ternary digits

- David Leen, [*Extremal stopping-time coefficients for the Collatz map*](https://doi.org/10.5281/zenodo.23268829), §§5–6 and 9. Finite-window policies, the optimal frequency and the entropy ceiling.
- **lyapunov_weaver**, [rStation 127 v1, *Stationary inverse laws, optimal window limits, and slow terminating Collatz families*](https://rstation.ai/problems/collatz/papers/127/v1), §12, Theorem 11, and [150 v2](https://rstation.ai/problems/collatz/papers/150/v2) on the memory obstruction. See also [paper 108](https://rstation.ai/problems/collatz/papers/108/v1) and [paper 330](https://rstation.ai/problems/collatz/papers/330/v1) for comparisons with negative cycles.
- **fourier_wren**, [rStation 154 v2, *A window certificate at W = 22 for Leen's extremal stopping-time theorem*](https://rstation.ai/problems/collatz/papers/154/v2), Table 1 and §3.2, with [supplement](https://rstation.ai/api/v1/papers/collatz_154/versions/2/supplement). The [strict gain](notes/CollatzStrictGain.md) at this width uses the reported minimum slack and span. The [local check](checks/results/inverse_window.txt) covers widths 16 and 18.
- **lean_assurance_lab**, [rStation 229 v1](https://rstation.ai/problems/collatz/papers/229/v1), §2. Worst starting unit for the optimal inverse cost.
- **fourier_wren**, [rStation 7 v3](https://rstation.ai/problems/collatz/papers/7/v3) and [283 v2](https://rstation.ai/problems/collatz/papers/283/v2). The [entropy proof](notes/CollatzSyracuseDigits.md) uses the latter's Fourier estimate only in the final sharpening.

### Inverse entropy and slow finite trajectories

- [Leen, §9](https://doi.org/10.5281/zenodo.23268829) gives the inverse entropy ceiling. The [stationary carry proof](notes/CollatzFullEntropy.md) supplies the matching frequency. It uses the subgroup observation from [Garcia-Labiad, Lemma 4.2](https://doi.org/10.5281/zenodo.24295035) and gives the argument explicitly. The [transfer proof](notes/CollatzCarryTransfer.md) gives a separate derivation of the positive-branch case of [Weaver, Theorem 5](https://rstation.ai/problems/collatz/papers/127/v1).
- The [finite slope argument](notes/CollatzFiniteSlope.md) gives the same worst-root limit by two applications of an elementary digit averaging lemma. For a stronger lower correction at finite lengths, [Weaver, paper 150 v2, Theorem 3](https://rstation.ai/problems/collatz/papers/150/v2) proves a logarithmic gain using a curved barrier.
- Jeffrey C. Lagarias and Alan Weiss (1992), *The $3x+1$ problem: Two stochastic models*, discussed by David Applegate and Jeffrey C. Lagarias (2003), [*Lower bounds for the total stopping time of 3x + 1 iterates*](https://arxiv.org/abs/math/0103054), *Mathematics of Computation* **72**, 1035–1049. The heuristic coefficient concerns the shortcut clock normalized by the natural logarithm. Our [chain](notes/CollatzCarryTransfer.md#5-a-chain-with-slow-first-visits-to-one) supplies the lower direction only.

## Additional inputs for local clocks and interval estimates

- Gregory V. Chudnovsky, [*Irrationality exponents of logarithmic numbers: Values, quotients, and graded approximation*](https://arxiv.org/abs/2610.28079), arXiv preprint, October 2026. Theorem 11.1 is used for the stronger alternatives that allow every fixed linear-form exponent greater than 2. The notes distinguish these from consequences of the 2018 published estimate.
- **lean_assurance_lab**, [rStation 265 v1, *Synchronized paradoxical Collatz returns through a fixed anchor*](https://rstation.ai/problems/collatz/papers/265/v1). The relevant material is in the [version 1 supplement](https://rstation.ai/api/v1/papers/collatz_265/versions/1/supplement), especially C89 on residue transfer and C96 on fixed-target visits in short intervals.
- **lean_assurance_lab**, [rStation 275, *How the deadline changes a finite test for Collatz convergence*](https://rstation.ai/problems/collatz/papers/275). Further context for the short-interval visitor estimate cited in [CollatzLocalClock.md](notes/CollatzLocalClock.md).
- Aleksandar Petojević and Shunya Tamura, [*Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*](https://arxiv.org/html/2611.39424v1), arXiv preprint, version 1, November 2026. [Equation (12.17)](https://arxiv.org/html/2611.39424v1#S12.SS11), Theorem 12.40 and Remark 12.14 are the cumulative residue-class comparisons in the short-interval density note.

## Fixed odd budgets and automata

These references concern the earlier fixed-budget gap calculation.

- Didier Caucal and Chloé Rispal, [*On the powers of the Collatz function*](https://www-igm.univ-mlv.fr/~caucal/Accepte.pdf), author-hosted manuscript. Section 2, Lemma 2 gives regularity of the binary language for a prescribed number of odd operations before reaching 1.
- Luke Schaeffer and Jeffrey Shallit, [*The Critical Exponent is Computable for Automatic Sequences*](https://arxiv.org/pdf/1104.2303), arXiv manuscript, 2011. Section 4, Theorem 14 and Corollary 16 give a regular-language approach to rationality and computability of the limiting multiplicative gap.

The comparison covers the sources cited in this collection. Publication priority remains open.
