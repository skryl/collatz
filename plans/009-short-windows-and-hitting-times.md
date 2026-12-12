# 009 · Short windows and finite hitting times

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Previous plan](008-critical-profile-and-basin-mass.md)

## 1. Measure the first change in coverage

The [critical profile](../notes/CollatzOverview.md) leaves a smaller scale unresolved. If $x=\log_2X$ and $a=\log_2D=o(\sqrt{x})$, the missed fraction tends to $1-h$. Determine the first correction relative to the observed mean in $[1,X]$. The distinction matters until there is a suitable convergence rate for that mean.

* For a fixed set of offsets, identify the coefficient in terms of the limiting expected span of the odd counts under fair binary sampling.
* Seek an estimate uniform over changing offsets. Control the survival probability, the third moment of the span and the conditional errors when only a few distinct paths remain. Compare the two extreme counts with a sum over adjacent pairs.
* For consecutive offsets, evaluate the large-width coefficient using the inverse cost. For randomly selected offsets, examine all fixed moments of the local density and compare their small-width limits with the [power-width law](../notes/CollatzLocalFractions.md). Check whether the results produce a new sufficient condition for universal convergence.
* Test the finite ingredients by integer enumeration. Seek independent reviews of both the error terms and the constants.

## 2. Put a deadline on the density tests

In Lean, use the [uniform descent bound](../notes/CollatzUniformPassage.md) to compare eventual success with success by a logarithmic deadline. Work first with visits to a fixed target. Handle the remaining flight from bounded states by a finite maximum of first hitting times on the successful ones. Transfer the argument to the window tests where permitted by the error, checking the quantifiers in the reduction from the conjecture. Track the role of the extra time allowance.

## 3. Continue the parallel estimates

Review the sharper proposals for the first landing distribution, elapsed time, size of a compressed image of an interval, cycle constraints and inverse masses. Give effective and ineffective bounds separately. Keep investigating the step from a nonzero limiting density to density one. Publish verified advances in stages and update the proof collection, sources, index and Lean audit as appropriate.
