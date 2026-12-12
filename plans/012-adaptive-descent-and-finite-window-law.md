# 012 · Adaptive descent and the finite-time window law

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Previous plan](011-deadlines-across-windows.md)

## 1. Sharpen the Lean power saving

The [uniform passage theorem](../notes/CollatzUniformPassage.md) controls the number of starts whose first landing either comes too late or belongs to a prescribed set. Its current decay factor $0.969^R$ comes from budgeting each stage as a fixed fraction of the current rank. Push the effective Lean argument closer to the binomial exponent
$$
  1-H_2(\log_3 2)=0.05004447\ldots
$$
without assuming the [stronger paper estimate](../notes/CollatzDeadline.md).

* Above the target rank $R$, reduce the remaining distance $q-R$ by a constant fraction each time. For $q$ very close to $R$ try the final crossing directly. Keep the desired budget of $128x$ shortcut steps and track the number of stages at low ranks.
* Use a rational approximation to the optimum exponential weight for the number of odd inputs. Bound the exceptional count relative to the **target** rank and retain geometric decay in the distance to it. Check summability and the first-landing estimate including time zero.
* Transfer the strengthened bound through the digit iteration, retaining the endpoint-uniform estimates, ordinary-clock deadlines and applications to branch and component masses. Keep the earlier results available. Seek at least $B^{-1/20}$ for threshold $B$, and improve the exponent further if possible.
* Run integer checks on the constants and small examples, audit the new statements with the ordinary map expanded, and rebuild from a clean copy. Separate this proof from any use of the Subspace Theorem in the paper estimates.

## 2. Find the finite-time critical profile

Plan 011 determines when vanishing misses are possible. Seek the actual limiting missed fraction at a fixed centered deadline, with critical widths and with any of the three clocks. Try to carry the same random clock shift through a balanced merger and to keep the correlations between paths that have yet to merge. Check the one-start Gaussian limit, both infinite-time limits and the subcritical formula. Compare the resulting law with the [unlimited test](../notes/CollatzOverview.md). Identify which projected consequences can help prove the open density or coverage estimate.

## 3. Continue the parallel work

Continue the program in plans 009–011. Use the barrier argument to sharpen sparse inverse tests, bound the number of states visited by a simple orbit and improve the first-landing estimates. Seek a proof or obstruction for full coverage using the partition laws, inverse entropy, modular routing and cycle restrictions. Check the independence of any new inputs and record their status. Publish reviewed milestones and keep the plan index, sources, proof collection and formal audit current.

The finish condition remains a proof of ordinary Collatz for every positive integer in Lean. An exponent improvement, an equivalent criterion or asymptotic information about a single clock is an intermediate result.
