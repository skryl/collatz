# 039 · The exponent on short lists

Working plan, 12 December 2026. [Index](README.md) · [Full conjecture](001-full-collatz-conjecture.md) · [Short lists](038-shorter-rotation-lists-and-rare-exceptions.md)

## 1. Objective

Continue with [shorter windows](../notes/CollatzShorter.md). Let $x=\log_2 X$ and $A=\log_2 D/\sqrt x$. The sufficient estimate for the full conjecture remains open. Measure progress both by the order of the saving in $x$ at polynomial widths and by the dependence on $A$ as we approach the critical scale. Preserve the distinction between a rate for a fixed invariant label of mean in $(0,1)$ and unconditional conclusions for visiting one.

## 2. Quantitative and sharp bounds

1. Extend the large-deviation argument at the last few heights. Combine sparse approximations, estimates on differences of angles and higher moments. Use this to increase the growth rate in the exponent for misses and for the size of intervals with a guarantee at every location.
2. Seek a bound exponential in $A$ until the new angular error dominates. Control the clock at the same time. In the [short-list estimate](../notes/CollatzPolyheight.md) replace union bounds on individual paths by estimates for the number of exceptional paths.
3. Try for the leading constant from [the rotation profile](../notes/CollatzRotationProfile.md) beyond the range of [the simultaneous comparison](../notes/CollatzReplicas.md). Compare boxes of trajectories using positive smooth tests and relative estimates. Check if independent shifts of one anchor give bounds uniform enough for conditioning on all later labels. Handle mergers at small separations and keep track of the errors when deleting a path.
4. Test the validity of each improvement against the [lower bound under failure](../notes/CollatzCoverageRate.md) and the discrete cubic test. Check the leading coefficient and the order of quantifiers separately.

## 3. Formalization and verification

Continue the independent investigations into terminal densities, inverse costs, finite Fourier estimates and first visits. Integrate certified tables and sharper exponents with reproductions of their exact arithmetic. Distinguish the Lean-verified portion of each estimate from the analytic steps still on paper. Retain the full ordinary Collatz statement as the audit target. Track the results and remaining gaps on the [status page](https://skryl.github.io/collatz/).
