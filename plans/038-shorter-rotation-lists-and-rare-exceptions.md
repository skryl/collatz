# 038 · Shorter rotation lists and rare exceptions

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Previous plan](037-uniform-intervals-and-coverage-rates.md)

## 1. Main question

Use $x=\log_2 X$ and $J$ for the number of consecutive rotation indices. The [simultaneous comparison](../notes/CollatzReplicas.md) saves a fixed power of $x$ once $\log_2 D$ is a sufficiently large multiple of $\sqrt x\log x$. The next question is whether the stronger estimates for polynomial widths in plan 037 carry over to $\log_2 D=x^{1/2+\epsilon}$ for every fixed $\epsilon>0$. Quantify the change as $\epsilon$ decreases.

Lead with the probability of **no** successful start. Keep the stronger goal of a power of $X$ in view and separate the two scales explicitly. The endpoint with $\log_2 D$ a fixed multiple of $\sqrt x$ remains the principal open step.

## 2. Concentration above the last height

1. In [angular descent](../notes/CollatzAngularConcentration.md), test the empirical averages of centered parity masks on two independent translates of the same input. Seek concentration using the predictable covariances of distinct paths, including a bound uniform on subintervals of the binary clock.
2. Condition on a proposed exceptional set of translates. A sufficiently strong two-copy estimate would rule out nonnegligible correlation of the masks with arbitrary bounded lower labels. Check that boundary changes at all binary heights are charged.
3. For the error from replacing exact counts by intervals of counts, bound the chance of many simultaneous failures to merge. Try stopped products of nonnegative gap processes, with uniform bounds on the number of visits to zero before absorption. Preserve the correct law of every single trajectory.
4. If the concentration step succeeds, descend through the larger heights and use the shorter-height comparison from plan 037. Transfer the estimates back to integer anchors and finite lists. Check the distinction between estimates on a positive fraction of successful probes and estimates for all pairs of neighboring starts.

## 3. Verification and further improvement

Compare independent derivations of the estimates. Seek explicit dependence on the sampling range, the angular error and the exceptional probability, including the case of an exponent growing with the sample. Test every limiting assertion against the costs of forcing one or several surviving classes. Pursue the remaining exponent gap in parallel with the formal verification of the finite identities. Publish reviewed proofs with their dependencies and update the [public tracker](https://skryl.github.io/collatz/).
