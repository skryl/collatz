# 023 · Larger kernel-checked first drops

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Exceptional residuals](022-counting-exceptional-residuals.md)

## 1. Improve the fully verified range

The [current finite proof](../formal/Collatz/PhaseFloor.lean) checks all positive starts through 8193. Increasing this range improves the fully verified coefficient for exceptional residuals and the lower bounds on periods of potential cycles. Seek a substantial increase with a short reproducible kernel check. Keep the ordinary map and the precise positive-start predicate used in the repository.

## 2. Compress the check

Try a prefix tree of parity classes, pruning an entire arithmetic progression whenever the exact affine iterate lies below the start throughout the progression. Use the binary lift formula to share work between children. Small starts and residue zero need special treatment. For surviving leaves, try finite direct first drops and the smaller-predecessor rules. Compare with a direct kernel calculation in small blocks, a bit-parallel implementation, and an independent integer checker.

## 3. Verify costs and transfer the improvement

Require ordinary kernel reduction, no custom axioms and no reliance on a trusted external decision procedure. Check build and fresh replay time, memory and the cost of a clean checkout. Prefer a range that can be rerun as part of the public build. Preserve the elementary bound for use in independent modules if useful. Apply the improved result to the frequency, gap and cycle estimates. Distinguish these formal bounds from larger computational verifications. Increasing any finite threshold alone cannot establish convergence for all starts.
