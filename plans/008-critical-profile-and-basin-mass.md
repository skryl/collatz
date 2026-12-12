# 008 · Critical windows and the mass of the basin of 1

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Natural density](007-natural-density-and-local-coverage.md)

## 1. Identify the unknown in coverage

[Plan 007](../notes/CollatzNaturalDensity.md) gives the limiting missed fraction $1-h$ below critical widths. The [rotation argument](../notes/CollatzRotation.md) gives zero above them. Here $h$ is the density of orbits visiting 1. Analyze the boundary between these regimes by completing the review of the team's candidate arguments.

* Determine the range of odd counts after an initial logarithmic number of steps, using the optimal average cost of legal inverse paths on ternary residue classes. Check the transfer from uniform ternary input to the output of a random parity prefix.
* Determine the joint limit of the labels at a finite number of angular samples spaced on the square-root scale. Test the proposed law of Brownian motions moving together after meeting, with a label of mean $h$ assigned to each survivor. Check tightness between grid points, for both rotation indices and intervals of consecutive integers.
* Seek the exact limiting fraction of missed windows when $\log_2D/\sqrt{\log_2 X}\to A>0$. Determine whether the profile supplies new information about $h$. Distinguish typical coverage, the variance of local densities, and simultaneous control at every location.
* Verify numerical bounds on the inverse cost with finite residue calculations. Separate certificates reproduced locally from larger external computations.

## 2. Formalize the terminal branch decomposition

Implement route C of the full plan in Lean. Use the last odd input greater than 1, of the form $u_j=(4^j-1)/3$ for $j\ge2$. Denote the density of starts visiting it by $h_j$.

1. Prove disjointness, density existence, positivity on unit targets, and the partition of the starts reaching 1 outside the powers of two.
2. Control the tail of this countable partition. Use the first-landing bound to reduce the set of possible branches to those accessible from finitely many low states, plus small mass. Account separately for the powers of two and low landings on powers of two.
3. Prove $h=\sum_{j\ge2}h_j$ and characterize the conjecture by finite lower bounds approaching one. Investigate the corresponding formula for unions of full invariant components.
4. Test the limitations of this approach with a change to a single high transition that preserves every orbit from any prescribed finite sample. Require a positive density of visits to the new cycle. Record which estimates survive the change and which properties depend on the exact transition.

## 3. Parallel bounds and verification

Continue the independent estimates for the first landing, compression of trajectories, limiting inverse counts, cycles and direct descent. Test whether better error bounds can distinguish $h=1$ from $h<1$. Publish the checked arguments with their scope, separate paper proofs from formal results and state explicitly which proposed sufficient conditions are still open. Rebuild the reports and repeat the Lean audit after changes to the formal target.
