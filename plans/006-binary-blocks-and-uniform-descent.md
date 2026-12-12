# 006 · Binary blocks, progressions and uniform descent

Working plan, 12 December 2026. [Plan index](README.md) · [Finite descent](005-finite-descent-and-transport.md) · [Full program](001-full-collatz-conjecture.md)

## Why the progression estimate matters

The finite descent counts leave a loss proportional to the bit length of the starting range. To make the bound uniform in that length, compare samples on an arithmetic progression of stride $3^g$ to nearby ordinary samples. A quantitative version would also support rotation and arrival-time proofs in the coverage program. The [existing progression note](../notes/CollatzProgressions.md) gives a paper route by matching trajectories. Investigate a second route using finite words only. Prioritize a short proof that can be carried through Lean.

## A finite digit estimate

1. Read an $n$-bit parity word backwards. Let $p$ count its ones and $V=\sum_i b_i3^{p_{i-1}}2^{-i}$, with $p_{i-1}$ the number of earlier ones and $i$ starting at 1. Then $2^n V$ is a nonnegative integer. Prove its injectivity at fixed $n$ by decoding the last nonzero bit, or recursively using parity. Prove a uniform bound on the expected square root of the ordinary rational $V$.
2. For each ternary digit measure the discrepancy from uniform conditional on the lower digits and $p$. Use an absolute discrepancy summed with the probability weights of the conditioning events. Prove it contracts on forgetting information and is submultiplicative when adding independent blocks. Use finite sums, carrying the ternary digit explicitly.
3. For a block of $r$ bits aim to bound the sum of discrepancies through digit $\lfloor 3r/5\rfloor$ by $O(r^{1-\eta})$ for some explicit $\eta>0$. Discard words with atypical $p$ or large $V$. On the rest, use injectivity and the range of $2^rV$ to compare counts at each $p$ to uniform ternary digits. Test the sum of the signed discrepancies using its second or fourth moment under uniform digits. Orthogonality follows by exposing one digit at a time.

4. To estimate a digit $p+j$ beyond the natural depth, use a large block and a shorter independent tail, separated by a variable number of fair bits. The remaining bits go before the large block, keeping total length fixed. The sum over spacer lengths of the probability of any specified number of ones is at most two. Average over these lengths to turn the digit sum in step 3 into a small factor. Repeat on the shorter tail. Aim for an arbitrarily high power of $n^{-1}$ on a small linear range of extra digits.
5. Check independently that every change in conditioning and in the order of averaging is valid. Compare the argument with the finite entropy and Fourier approaches. Test the formulas on complete binary periods.

## Transferring the estimate

Use the affine formula after a parity prefix to turn the estimate on the extra digits into a comparison of progression and ordinary samples. Preserve the count of odd inputs, the initial ternary digits and the first-passage condition. Bound endpoint rounding errors explicitly. Iterate down geometrically decreasing scales to improve the finite descent estimate of plan 005. First aim for a uniform power bound for the proportion that never reaches a fixed barrier. Then retain the first landing and its time.

## Acceptance

Use independent reviews for each advance. Keep the paper proof and Lean status separate and identify any unformalized dependencies. Publish verified statements, proofs, finite checks and limitations to the project. Even a power saving on the minimum tail would allow exceptional orbits. Continue pursuing coverage and cycle exclusion in parallel.
