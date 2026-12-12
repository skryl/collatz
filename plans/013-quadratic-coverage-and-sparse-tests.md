# 013 · Quadratic coverage bounds and sparse inverse tests

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Previous plan](012-adaptive-descent-and-finite-window-law.md)

## 1. Extend the Lean reduction to wider windows

Use the binary prefix experiment from the [formal reduction](../notes/CollatzFormalReduction.md). For $D$ consecutive starts let $T_D$ be the first shortcut time at which every endpoint and every count of odd inputs agrees. Aim for absolute constants $C,c>0$ such that, for large $N$ and $1\le D\le\exp(cN)$,
$$
    \Pr(T_D\le N)\ge \exp\!\left[-C\left(1+\frac{(\log D)^2}N\right)\right].
$$
The [paper estimates](../notes/CollatzProgressions.md) have explicit constants. Seek an elementary proof in Lean with the same dependence on $D,N$. Keep the constants absolute also when transferring the estimate through a positive-density basin. This will extend the [critical criterion](../formal/Collatz/Coverage.lean) to a sufficient condition for small powers of $X$.

* After fair preparation, bound both the span of the counts and the size of the surviving family using the [existing estimates](../formal/Collatz/BlockStages.lean). Put $s\asymp \max(\log D,\sqrt N)$ and aim for count decrements of size $b\asymp N/s$.
* When counts are distinct, run the two extreme paths until a descent, an upper exit, or a tie. Use the fair exit estimate on the relevant interval. Sum the actual divisibility costs over adjacent levels to avoid an extra factor of $\log s$.
* When counts tie, spend a short fair interval to merge at least one pair. Control the offsets at random stopping times by a contracting moment. Budget the cost of these intervals against actual reductions in the number of paths. Bound the loss from each descent or tie trial by an absolute factor.
* Prove a uniform density estimate on each binary prefix at an absolute fraction of the available bits, using the checked ternary digit estimates. Transfer the bound to missed windows and then to deadline and gap criteria. Compare the lower bound with what is known for genuine convergent starts. The open step is an **upper** bound on misses strong enough to contradict it.

## 2. Pursue the open estimate in parallel

Continue the work in plans 009–012. Audit the refined finite trace criterion, sharpen the exponent controlling distinct shortcut images, and apply it to sparse candidates and cycle restrictions. Test the new [deadline comparisons](../notes/CollatzWindowProfile.md) as possible ways to prove $h=1$. Look for direct arguments via the inverse measures, branch masses and mixing, and check proposed methods against the finite perturbation examples.

Develop the inverse entropy argument further, especially any elementary finite version of the [optimal inverse cost theorem](../notes/CollatzFullEntropy.md) amenable to Lean. Review and publish the survival, partition, routing, clock, barrier and concentration arguments that bear on these questions. Separate improvements for all roots from typical-root results, finite verifications from asymptotic estimates and paper arguments from formal proofs.

## 3. Verification

Check small families and stopping rules independently, including early exits, ties, and possible growth during a pause. Audit the exact Lean conclusions with all external inputs and compare with the mathematical statements. Rebuild from a clean copy, replay the complete formal development, and update the proofs, sources and archive with each verified milestone. The final goal remains the unconditional ordinary Collatz theorem in Lean.
