# 005 · Finite descent by counting first passages

Working plan, 12 December 2026. This develops [direct descent and coverage in plan 001](001-full-collatz-conjecture.md). [Plan index](README.md)

## Goal

Prove in Lean a quantitative statement about **finite** trajectories. For the shortcut map $T$, count starts $1\le n\le 2^x$ that avoid the entire interval $[1,2^R]$ through time $128x$. Seek an explicit upper bound
$$
   C (x+1)(R+1) (969/1000)^R 2^x
   \qquad (1\le R\le x)
$$
with an absolute numerical constant. A useful first milestone permits a quadratic factor in $x$. Refine the factor and the exponential base if the proof permits.

This addresses one quantitative obstruction to descent. Even a bound of the displayed form allows exceptions. It cannot by itself prove universal convergence. The planned Lean argument is elementary. Keep the stronger paper estimates using arithmetic separation distinct.

## Finite steps

1. On a binary octave with upper rank $r$, start at $2^{r-1}<n\le2^r$. At rank $q$ ask for a first hit at or below $2^{q'}$, where $q'=q-\lceil q/128\rceil$. Allow $q$ shortcut steps for that hit. The total time over completed stages is at most $128r$.
2. If a stage fails, its start $v\le2^q$ satisfies $T^qv>2^{q'}$. Count all such $v$ by the parity bijection, the affine upper envelope and exponential weights. Use rational inequalities checked in the kernel.
3. If time $t$ and $s$ odd inputs lead to $v$ at the beginning of a stage, the homogeneous reconstruction $2^t3^{-s}v$ overestimates the original start. Control the relative error by $4(q+1)2^{-q}$, adding up the errors from earlier first crossings. For large $q$ this puts all preimages in the same octave at a common $t,v$ into a short interval and forces their odd counts to coincide.
4. Sum the preimage bounds over times, ranks, and octaves. Record all boundary conventions and small-rank cases. Deduce explicit sufficient relations between the sample size and the allowed minimum. Compare the result to the finite deadline and the stronger uniform bound in the parallel manuscript.
5. Connect a small minimum with convergence through a verified finite range. Investigate whether the dependence on the original bit length can be eliminated by comparing progression samples with ordinary samples and repeating the comparison on the exceptional prefixes.

## Verification

Review the parity estimate, cutoff, transport and summation independently. Check small examples and rounding cases against direct enumeration. Build from a clean tree with pinned dependencies, restate the final assertion using the ordinary or shortcut map explicitly, audit its axioms and publish the proofs and supporting notes.
