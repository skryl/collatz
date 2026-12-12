# 028 · Dilations, sums and the coverage problem

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Critical profile](../notes/CollatzOverview.md) · [Earlier work on intervals](027-height-and-translated-images.md)

## 1. Look for a contradiction under a counterexample

Write $f(n)$ for the indicator that the positive start $n$ reaches 1. If there is a counterexample then its mean $h$ lies strictly between zero and one. The [critical window law](../notes/CollatzOverview.md) and [quadratic lower bound](../notes/CollatzQuadratic.md) describe how the two classes can coexist. Improving the upper bound at widths that grow faster than the critical width does not by itself force $h=1$.

Compare two kinds of constraint on the classes. The identity $f(Tn)=f(n)$ forces agreement at every iterate. The fair binary digits force agreement in density for fixed shifts and for multipliers that are products of powers of 2 and 3. Investigate independence at other systems of linear forms, including $n,5n$ and $n,N-n$. Prove which hypotheses suffice, test exceptional ratios, and justify conditioning on every translation. Separate bounds uniform in varying parameters from limits at fixed parameters. Audit the paper proofs against [angular descent](../notes/CollatzRotationProfile.md) and [the pair argument](../notes/CollatzFairPairProof.md).

Target any one of the following.

1. Find an odd multiplier prime to three and greater than one for which disagreement has lower density zero. Independence would give disagreement $2h(1-h)$.
2. Find arbitrarily large sums $N$ for which the fraction of pairs $n,N-n$ of opposite classes tends to zero. A pointwise asymptotic for the number of such pairs would then suffice.
3. Construct an obstruction to some other pattern forced to have positive limiting density under $0<h<1$. Check that the pattern and all coefficient choices are within the proved uniformity range.
4. Use arithmetic across several scales to force coverage at one fixed critical multiplier. Correlations at widths with growing multipliers may instead be compatible with both classes. Keep this distinction explicit.

## 2. Formalize an independent additive estimate in Lean

For any fixed bounded label $g$ invariant above a finite threshold with mean $\mu$, first aim for
$$
 \sup_{|z|=1} \frac1N
 \left|\sum_{n<N}(g(n)-\mu)z^n\right|\longrightarrow0 .
$$
Work with real labels in $[0,1]$ and use the verified natural mean theorem. Seek a proof using only fixed-shift merger, an elementary geometric progression and Cauchy–Schwarz.

* Show that $g(qn+r)$ agrees in mean absolute error with $g(n)$ for every fixed $q=2^a3^b$ and $0\le r<q$. Use the exact relations at $2n$ and $3n+2$, and the merger bound on neighboring inputs.
* For a putative large Fourier average, shifting by one forces $z$ near 1. If $N|1-z|$ is bounded, sum by parts against the centered partial sums. Otherwise pass to a sequence with $N|1-z|\to\infty$.
* Use many distinct $q$ in a common octave. Group the first $N$ inputs by their residues modulo $q$. Transfer a large average to sums with frequencies $z^q$ on lengths $\lfloor N/q\rfloor$. The distinct frequencies are nearly orthogonal because the cross terms are bounded by geometric sums. Prove a finite energy inequality that contradicts large averages at arbitrarily many such frequencies.
* Transfer uniform cancellation to additive counts using finite Fourier inversion. Target uniform asymptotics for sums of three terms, representation of large integers by prescribed component classes and tests on finite clocks. Distinguish these consequences from the stronger two-term assertion.

## 3. Continue independent routes in parallel

Pursue the critical coverage, real dilation, survivor, inverse, ternary moment and residual tests from the [full program](001-full-collatz-conjecture.md). Check whether a test on a fixed number of samples distinguishes an exceptional class using only finite iterates. Look for an unconditional estimate ruling out that class. Independently improve the exponent and time needed for descent to growing targets in the paper and Lean proofs. Update all dependent estimates with the hypotheses used.

## 4. Verification

Use exact arithmetic for finite claims, independent review of long arguments, and a separate Lean build, axiom audit and replay for formal milestones. Identify which results use paper inputs. Record any obstruction that prevents a proposed inference from reaching the full convergence statement. The final goal remains a Lean proof for every positive ordinary start.
