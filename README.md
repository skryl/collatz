# Collatz Conjecture

This repository collects research on how quickly consecutive Collatz trajectories can merge and how often an interval contains a starting value that reaches 1. The latest research update is dated **12 December 2026**. The conjecture remains open.

[Two-page summary](reports/CollatzProgress.pdf) · [92-page proof collection](reports/CollatzCollectedProofs.pdf) · [Summary as Markdown](notes/CollatzProgress.md) · [Cited sources](SOURCES.md)

## Results and open question

A **balanced merger** occurs when all trajectories reach the same integer after the same number of shortcut steps and with the same number of odd inputs. A shortcut step halves an even integer or takes an odd integer $n$ to $(3n+1)/2$.

| Question | Result in the research notes | Proof |
| --- | --- | --- |
| How soon can a block of $D$ consecutive starts merge? | For sufficiently large $D$, the minimum lies between $8.63768\log_2 D$ and $\lceil62\ln D\rceil$ shortcut steps. | [Lower bound](notes/CollatzStrideBound.md) and [construction](notes/CollatzDirectedMerger.md) |
| How long can a block be if every member uses exactly $r$ odd inputs to merge? | For sufficiently large $r$, the maximum lies between $\lfloor e^{r/33}\rfloor$ and $2^{(1-\frac12\log_2 3+o(1))r}$. | [Construction](notes/CollatzDirectedMerger.md) and [upper bound](notes/CollatzStrideBound.md) |
| What would imply convergence for every starting value? | For one fixed $A>0$, it suffices that the fraction of windows of length $\lfloor e^{A\sqrt{\ln X}}\rfloor$ containing a start that eventually reaches 1 tends to one along an unbounded sequence of $X$. The anchor is chosen uniformly from $1,\ldots,\lfloor X\rfloor$. Proving this coverage estimate is open. | [Coverage argument and inputs](notes/CollatzUniformCoverage.md) |

The asymptotic bounds are research manuscripts. The notes identify which arguments use preprints, which finite inequalities have computational certificates, and which lemmas have Lean proofs. The literature comparison is preliminary. [Research record](notes/CollatzResearchRecord.md)

## Lean status

[Lean proves](formal/Collatz/Density.lean) that a single positive counterexample forces positive lower density of counterexamples. The [conditional reduction](formal/Collatz/Coverage.lean) still takes three estimates as hypotheses. [Proof map and reproduction instructions](formal/README.md)

## Repository layout

| Location | Contents |
| --- | --- |
| [plans/](plans/) | Research plans, status and links to results |
| [notes/](notes/) | Editable Markdown proofs, the research record and supporting notes |
| [reports/](reports/) | Downloadable summary and collected proofs with a linked chapter guide |
| [checks/](checks/) | Python and C++ verifiers, with [recorded output](checks/results/) |
| [formal/](formal/) | [Lean project, proof status and axiom audit](formal/README.md) |
| [SOURCES.md](SOURCES.md) | Bibliography with the role of the main references |
| [Original archive](archive/2026-12-12/CollatzProofsAndChecks.zip) | The 74-file research packet as delivered, including individual chapter PDFs |

## Reproduce the checks

Run these commands from the repository root. The numerical checks use Python 3.8 or later with assertions enabled, and a C++17 compiler. The [Lean project](formal/README.md) uses Lean 4.35.0-rc2 and pins Mathlib and AxiomMath's predecessor-density proof. The first full build is substantial. The recorded output includes all 512 four-level cases and 1,010,394 lifted residue comparisons.

~~~sh
make check
lake exe cache get
make check-lean
~~~

## Continue the research

Use this repository for further work. Archive each new plan in the [plan index](plans/README.md) and verify the plan commit on GitHub before implementation. Edit the relevant manuscript in `notes/`, keep its citations and verification instructions with the result, and update the research record when a bound or dependency changes. To regenerate both PDFs, install Pandoc, XeLaTeX with the standard Pandoc LaTeX dependencies, and PyMuPDF. The December build used Pandoc 3.1.11.1 and PyMuPDF 1.26.6.

~~~sh
python3 tools/build_proofs.py
~~~
