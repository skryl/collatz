# 033 · Inverse errors and rotation tests

Working plan, 12 December 2026. [Index](README.md) · [Program](001-full-collatz-conjecture.md) · [Previous plan](032-forced-paths-in-every-window.md)

## 1. Measure the smallest possible uniform error

Use the [forced paths](../notes/CollatzForcedPaths.md) from Plan 032. Write $T$ for the shortcut map, $j$ for the number of odd inputs before time $t$ and $y=T^t x$. The nonnegative numerator $e=2^t y-3^j x$ measures the error in predicting the initial point from the last point.

1. Finish the Lean proof of the sharp threshold for $e<2^m$ at every target coprime to three. Include the case of an arbitrary common time and only sufficiently large targets. Use the worst cost of a legal inverse word for necessity and a repeated block with a bounded remainder for sufficiency.
2. Seek an exact finite version for $t\ge m$ using only ternary residues. Check which transfers remain valid when the target is replaced by a smaller representative. Control positivity explicitly. Investigate the difference between the worst time cost and the cost of controlling the numerator.
3. Derive failure of every admissible target by locating its preimage inside a failed interval. Keep the error in starting coordinates independent of any extra time.

## 2. Replace the interval by explicit tests

For a positive integer $b$ and $j\ge0$ consider the integers near
$$
                    4b\,3^j/2^{\lfloor\log_2(3^j)\rfloor}.
$$
The multiplier moves by a rotation in logarithmic coordinates. Choose a fixed rule for selecting a nearby unit. Check floor conventions and divisibility by three at the endpoints.

1. For $b\le 2^L$ test $O(\sqrt L)$ such integers per $b$. Use a longer failed interval to place an entire aligned subinterval inside it, with a count of how many anchors give the same $b$. Prove a quantitative transfer to this explicit list for any fixed coefficient. Determine which shorter lists or restricted indices still give an equivalent test.
2. Aim for a Lean equivalence with only integer calculations at finite $L$. Use [the clock theorem](../notes/CollatzGaussianClocks.md) to justify a finite ordinary deadline. Check the rounding of the sample size, top and bottom endpoints, and the positive anchor convention. Include independent finite tests.
3. Investigate the simultaneous labels for the normalized powers of three. Use the available estimates on [rotations](../notes/CollatzRotation.md), [critical probes](../notes/CollatzCriticalProbes.md) and [translations](../notes/CollatzTranslationPowers.md). Test whether these labels admit any saving under a counterexample. Compare against sharp necessary lower bounds for short probes.

## 3. Parallel work and verification

Continue the independent investigations into simultaneous landing events, sparse prefixes, frequency lists, optimal meeting times and the factorial divisors used for fast descent. Check the strongest results independently and record which inputs have been proved in Lean. Publish the verified statements, mathematical arguments, sources, supporting tests and any remaining obstructions. A new criterion alone does not establish the required coverage estimate.
