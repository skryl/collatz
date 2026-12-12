# Research plans

Each plan has its own numbered Markdown file. The index records progress and links to associated results. The research record tracks changes to the mathematical bounds.

| Plan | Date | Objective | Status | Results |
| --- | --- | --- | --- | --- |
| [001 · Full Collatz conjecture](001-full-collatz-conjecture.md) | 2026-12-12 | Prove universal convergence in Lean, leading with coverage | Phases 1 and 2 checked in Lean. Coverage at growing multipliers proved on paper. Fixed multipliers open. | [Proof map](../formal/README.md) · [Research record](../notes/CollatzResearchRecord.md) |
| [002 · Implementation and archive](002-implementation-and-archive.md) | 2026-12-12 | Archive the plans, integrate formal dependencies and run parallel research | Archive published. Initial Lean and finite checks passed. | [Axiom audit](../formal/Audit.lean) · [Finite checks](../checks/results/coverage.txt) |
| [003 · Fair binary digits and critical mergers](003-fair-bits-and-critical-mergers.md) | 2026-12-12 | Implementation steps for Phase 2 of plan 001 | Both hypotheses removed from the Lean theorem | [Proof guide](../notes/CollatzFormalReduction.md) · [Equivalence](../formal/Collatz/Coverage.lean) |
| [004 · Finite inverse counts](004-finite-inverse-traces.md) | 2026-12-12 | Arithmetic conditions excluding cycles and escape | Sparse recurrence equivalence verified in Lean. Square test obstructed. The two upper bounds remain open. | [Proof](../notes/CollatzFiniteTraces.md) · [Checked theorem](../formal/Collatz/TraceApplication.lean) |
| [005 · Finite descent and transport](005-finite-descent-and-transport.md) | 2026-12-12 | Explicit deadline and exceptional count in Lean | Finite count, first landings and natural density proved in Lean. Uniformity continues in plan 006. | [Proof](../notes/CollatzFiniteDescent.md) · [Checks](../checks/results/descent.txt) |
| [006 · Binary blocks and uniform descent](006-binary-blocks-and-uniform-descent.md) | 2026-12-12 | Remove the sample-size loss using finite ternary digits | Proved in Lean, including first landings and a finite deadline. | [Proof](../notes/CollatzUniformPassage.md) · [Checks](../checks/results/digits.txt) |
| [007 · Natural density and local coverage](007-natural-density-and-local-coverage.md) | 2026-12-12 | Prove natural means and the subcritical window law in Lean | Proved in Lean, including uniformity over invariant labels and first-landing tests. | [Proof](../notes/CollatzNaturalDensity.md) · [Checks](../checks/results/means.txt) |
| [008 · Critical windows and basin mass](008-critical-profile-and-basin-mass.md) | 2026-12-12 | Review the critical profile and formalize the terminal branch decomposition | Terminal branches, components and perturbation verified in Lean. Paper profile and rate derived in terms of the open density. | [Window law](../notes/CollatzOverview.md) · [Proof](../notes/CollatzTerminalBranches.md) · [Checks](../checks/results/branches.txt) |
| [009 · Short windows and hitting times](009-short-windows-and-hitting-times.md) | 2026-12-12 | Find the first correction to subcritical coverage and prove finite deadlines in Lean | Short-window gain and local fractions derived on paper. Pairing rule verified in Lean. Finite deadlines in progress. | [Gain](../notes/CollatzShortWindows.md) · [Moments](../notes/CollatzShortMoments.md) · [Pattern table](../notes/CollatzPatterns.md) |
| [010 · Sharp clocks in Lean](010-lean-clocks-and-critical-deadlines.md) | 2026-12-12 | Improve the ordinary deadline and formalize the Gaussian first-hit limit | In progress | [Clock baseline](../notes/CollatzDensityClocks.md) |

## Progress on plan 001

The [new estimate](../notes/CollatzRotation.md) goes beyond the widths in Phase 3C milestones 1–3 for **almost every anchor**. The earlier [uniform result](../notes/CollatzPolynomialRuns.md) still has the stronger quantifier of every sufficiently large location. The power saving at milestone 4 and the fixed multiplier at milestone 5 remain open. See the [explicit sufficient rate](../notes/CollatzProgressions.md) and the [proof collection](../reports/CollatzCollectedProofs.pdf). Phase 3A and 3B have [finite identities in Lean](../formal/README.md). The required cumulative gain bound remains unproved.

## Maintaining the archive

For each future plan, choose the next unused three-digit number and a descriptive lowercase filename. Preserve prior plans. Give revisions a new entry and link the previous version. Record the date, objective, status and result links here. Publish and verify the plan commit on GitHub before starting the work it describes. As research progresses, update the index and the research record.
