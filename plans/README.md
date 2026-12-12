# Research plans

Each approved plan has its own numbered Markdown file. The index records progress and links to associated results. The research record tracks changes to the mathematical bounds.

| Plan | Approved | Objective | Status | Results |
| --- | --- | --- | --- | --- |
| [001 · Full Collatz conjecture](001-full-collatz-conjecture.md) | 2026-12-12 | Prove universal convergence in Lean, leading with coverage | Density checked in Lean. Coverage open. | [Proof map](../formal/README.md) · [Research record](../notes/CollatzResearchRecord.md) |
| [002 · Implementation and archive](002-implementation-and-archive.md) | 2026-12-12 | Archive the plans, integrate formal dependencies and run parallel research | Archive published. Initial Lean and finite checks passed. | [Axiom audit](../formal/Audit.lean) · [Finite checks](../checks/results/coverage.txt) |

## Maintaining the archive

For each future plan, choose the next unused three-digit number and a descriptive lowercase filename. Preserve prior plans. Give revisions a new entry and link the previous version. Record the approval date, objective, status and result links here. Publish and verify the plan commit on GitHub before starting the work it describes. As research progresses, update the index and the research record.
