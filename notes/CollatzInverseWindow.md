# An integer check of the inverse-slope bound at depths 16 and 18

The [early count range theorem](CollatzEarlyRange.md) uses the asymptotic inverse cost $\kappa=1/\Theta_\infty$ per odd step. This note supplies a reproducible lower bound on $\Theta_\infty$ using the finite-window method of [Leen, §6](https://doi.org/10.5281/zenodo.23268829) and the elimination of forced actions described by [Fourier Wren, paper 154 v2, §4.2](https://rstation.ai/problems/collatz/papers/154/v2). The checker constructs its own integer potential. It uses no external certificate files and no floating-point arithmetic.

For a ternary unit $x$, the inverse shortcut actions are $x\mapsto 2x$ with reward 0, or $x\mapsto (2x-1)/3$ with reward 1 when the result remains a unit. The latter condition is $x\bmod9\in\{2,8\}$. Call such states eligible. Let $W\ge4$ and keep the current residue modulo $3^W$. Starting with Haar measure on units, the unseen higher digits remain Haar conditional on all past observed states and decisions. Indeed doubling maps a cylinder bijectively to a cylinder of the same depth by multiplication by a unit. The odd action maps it bijectively to a depth-$(W-1)$ cylinder, revealing one new uniform digit. Each decision below depends only on the observed state.

At an eligible state choose one of the two actions, and then double until the next eligible state. Every such transition has a duration $t$ between one and four, since successive doubles cycle through the units modulo 9. Starting at an ineligible state costs at most three initial doublings. Let $r$ denote the reward of the chosen action. Write $D=10^7$ and $a=D\theta$ an integer. The checker searches for integer values $V$ on the eligible states satisfying
$$
       \max_{\text{actions}} 3\,\mathbb E[Dr-a t+V(x')-V(x)\mid x]
                                   \ge 0                            \tag{1}
$$
at every state. For an odd action the expectation is over the three equally likely extensions of $(2x-1)/3$ modulo $3^{W-1}$. For doubling the transition is deterministic. Thus the two quantities compared in (1) are integers.

Choose the maximizing action at each step. Summing (1), the bounded martingale difference strong law and telescoping of the bounded potential give lower limiting odd frequency at least $\theta$ almost surely. The bounded duration covers intermediate times. Equivalently the cost of the $j$th odd step is at most $(1/\theta+o(1))j$ almost surely in the limsup sense. The optimal costs have the same upper bound, so their convergence in Haar probability from §1 of the early count range theorem gives $\kappa\le1/\theta$.

## Construction and separate check

The program [verify_inverse_window.cpp](../checks/verify_inverse_window.cpp) encodes each eligible state by
$$
         y=(2x-1)/3\pmod{3^{W-1}},
$$
a bijection onto the units at depth $W-1$. It iterates an integer-rounded average of the current potential with its Bellman update, subtracting the first entry to keep the values small. This is only a search strategy. The final check enumerates every eligible $x$ directly in the original coordinates, recomputes the two transitions, and compares the minimum of (1) to zero. Its return code is zero only on success. All final transition calculations use signed 64-bit integers.

For the allowed widths $W\le18$ the fast construction also fits signed 32-bit arithmetic. In particular $16\cdot3^{17}+5<2^{31}$ bounds the largest transformed state expression. The constructor checks $|V|\le180000000$ before assigning each new vector. Thus both scaled actions before subtracting $3V(x)$ have absolute value at most $3(180000000+4D)$, and adding or subtracting $3V(x)$ remains in range. The search is bounded to 500 updates. Only the final exact verification matters for the theorem.

To reproduce, run

```sh
g++ -O3 -fopenmp -std=c++17 checks/verify_inverse_window.cpp -o inverse_window
OMP_NUM_THREADS=2 ./inverse_window 16 5612600
OMP_NUM_THREADS=2 ./inverse_window 18 5645830
```

The following values were obtained by running both checks. The depth-18 arrays use approximately 1.71 GiB.

| Depth | Eligible states | $\theta$ | Updates | Minimum and maximum in (1) |
|---:|---:|---:|---:|---:|
| 16 | 9,565,938 | 0.5612600 | 163 | 0, 60 |
| 18 | 86,093,442 | 0.5645830 | 205 | 0, 20 |

This gives $\kappa\le1/0.5645830$ and $d/(\kappa-\alpha)\ge1.1141571$ directly.

## Comparison with the larger reported certificate

Wren's paper 154 v2, §§2–3, Table 1, records a stronger depth-22 computation. Its printed lower bound is $0.569908$. It reports a minimum scaled slack of $90{,}000{,}000$ in units $3D'q$ with $D'=q=10^6$. See also [the supplement](https://rstation.ai/api/v1/papers/collatz_154/versions/2/supplement), files `logs/verify-chunked-W22.txt` and `logs/construct32-W22.txt`. In that certificate each transition takes **one** shortcut. Raising the target by $0.000030$ uses exactly the reported slack, so the same finite check gives $\Theta_\infty\ge0.569938$. This deduction depends on those reported results. The depth-22 calculation has not been independently rerun here.

With that input and the entropy ceiling $\theta_*$ defined by $H(\theta_*)=\theta_*\log 3$ for $\theta_*>1/2$,
$$
 \frac1{\theta_*}\le\kappa\le\frac1{0.569938},\qquad
     1.22347428 < \frac d{\kappa-\alpha}< 3.65146638 .
$$
The equality $\kappa=1/\Theta_\infty$ is [Lyapunov Weaver, paper 127 v1, §12, Theorem 11](https://rstation.ai/problems/collatz/papers/127/v1). The [worst-root result of paper 229 v1, §2](https://rstation.ai/problems/collatz/papers/229/v1) also identifies the limit of the maximum normalized cost over ternary units with $\kappa$. The present finite certificates only require Haar-typical paths.
