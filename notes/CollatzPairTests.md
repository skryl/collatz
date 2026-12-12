# Testing cycles and escape separately with ordered pairs

Use independent uniform $u,v$ from $1,\ldots,N$ with $x=1+\lfloor\log_2 N\rfloor$. Continue both maps through any visits to 1. Write $T$ for the shortcut and $C$ for the ordinary map. All limits and inequalities below through §4 are proved in Lean. The vanishing estimates required to prove Collatz remain open.

## 1. Five finite probabilities

| Symbol | Event |
| --- | --- |
| $S_N$ | $T^{5x}u=T^{5x}v$ |
| $O_N$ | $C^{8x}u=C^{8x}v$ |
| $W_N$ | $C^i u=C^j v$ for some $0\le i,j\le20x$ |
| $F_N$ | The event for $W_N$, with no repetition among $u,Tu,\ldots,T^{5x}u$ |
| $L_N$ | $T^{5x}u=C^{8x}v$ |

All five have limits. Use the [component law](../formal/Collatz/BranchComponents.lean) to label components by least members $z$, with natural densities $a_z$. Let $\mathcal P$ contain the components with a cycle and $\mathcal D$ those escaping. For $z\in\mathcal P$ let $d_z,e_z$ be the respective shortcut and ordinary periods. Then
$$
 \begin{aligned}
   S_N&\longrightarrow J_T=\sum_{z\in\mathcal P}a_z^2/d_z,\\
   O_N,\ L_N&\longrightarrow J_C=\sum_{z\in\mathcal P}a_z^2/e_z,\\
   W_N&\longrightarrow W=\sum_z a_z^2,\qquad
   F_N\longrightarrow F=\sum_{z\in\mathcal D}a_z^2 .
 \end{aligned}                                                    \tag{1}
$$

**Three tests.** The first two can be used separately. The third tests both obstructions at once.

* [No additional positive cycle](../formal/Collatz/PhaseContrast.lean) if and only if $2S_N-3O_N\to0$.
* [No escaping start](../formal/Collatz/PhaseFlight.lean) if and only if $F_N\to0$.
* [Universal convergence](../formal/Collatz/PhaseGap.lean) if and only if $W_N-2S_N\to0$.

The two signed differences can be negative at finite $N$. The proofs give nonnegative limits. The first test also works when both maps use their own central times from the [Gaussian laws](CollatzGaussianClocks.md).

## 2. Comparing the two maps

The [individual state law](CollatzPhases.md) assigns mass $a_z/d_z$ at each shortcut cycle state. The [ordinary version](../formal/Collatz/PhaseOrdinaryEnergy.lean) assigns $a_z/e_z$ on the ordinary cycle. Group the sums of squares on the fibers of the [least representative](../formal/Collatz/PhaseFibers.lean). Each contributes as in (1). The shortcut cycle states form a subset of the ordinary cycle, so the sum of products is $J_C$ as well. The [formal proof](../formal/Collatz/PhaseMixedEnergy.lean) uses that ordinary limiting mass is nondecreasing along a path. The mixed probability at **arbitrary** independent deadlines equals $J_C$ times the product of the respective Gaussian factors, with uniform $o(1)$ error.

At the component of 1 the period ratio $e_1/d_1$ is $3/2$. On every other positive cycle the [period bounds](../formal/Collatz/PhasePeriodBounds.lean) give
$$
              \frac{380}{233}<\frac{e_z}{d_z}<\frac{137}{84},
                 \qquad d_z\ge317,\qquad e_z\ge517.
$$
Indeed $e_z=d_z+q_z$ where $q_z$ counts odd departures in a [least shortcut period](../formal/Collatz/PhasePeriods.lean). The [kernel certificate](../formal/Collatz/PhaseFloor.lean) checks that every start from 2 through 8193 falls below its starting value. The check suffices here despite the much larger ranges verified computationally in the literature. On any other cycle,
$$
  3^{q_z}<2^{d_z}\le(3+1/8192)^{q_z},\quad
  (3+1/8192)^{147}<2^{233},\quad 2^{84}<3^{53}.
$$
These imply the strict ratio bounds. The two bounding fractions have determinant one, so the smallest possible denominator and numerator in the interior are at least the sums of the respective denominators and numerators.

For $h=a_1$, summing the bounds on $2-3d_z/e_z$ yields
$$
 \frac{61}{380}\left(J_T-\frac{h^2}{2}\right)
       \le g=2J_T-3J_C\le
 \frac{22}{137}\left(J_T-\frac{h^2}{2}\right).                    \tag{2}
$$
Every existing positive cycle carries positive basin density. This proves the first test even when some components escape. They contribute zero to both sums. Equivalently, [the interval for $h^2$](../formal/Collatz/PhaseSeparation.lean) is
$$
            2J_T-\frac{760}{61}g\le h^2\le 2J_T-\frac{137}{11}g .
$$

## 3. Intersections with different arrival times

For any fixed component, all but $o(N)$ of its members through $N$ [meet the least representative](../formal/Collatz/PhaseJoin.lean) by $10x$ ordinary steps on each path. To see this, choose a finite set of small intermediate targets visited eventually by all but an arbitrarily small fraction of starts. For each fixed target the probability of a finite ordinary visit later than $8x$ tends to zero. From that target and the least representative choose one fixed meeting. Eventually the remaining $2x$ covers its cost.

Two such meetings give a meeting of the original paths by $20x$ steps on each side. Indeed each passes through a point on the path of the representative. From the earlier of these points, allow the extra time needed to reach the later one. For a fixed finite set of components, sum the squared proportions of prepared starts. Conversely, starts in different components can never meet. Increase the finite set until its density is arbitrarily close to one. This proves the [limit for $W_N$](../formal/Collatz/PhaseMeet.lean).

A [similar argument](../formal/Collatz/PhaseRepeat.lean) replaces the finite no-repetition condition in $F_N$ by escape at cost $o(1)$ in probability. Indeed on each fixed eventually periodic path, the extra time from a chosen intermediate target to a repetition is bounded, and $5x$ leaves a growing linear margin past the shortcut center. On an escaping path there is no repetition. This proves the last limit in (1).

Put $D=W-2J_T$. On the main component the contribution vanishes. On an escaping component it is $a_z^2$, and on a nontrivial cycle it is $(1-2/d_z)a_z^2$ with $d_z\ge317$. Hence
$$
                   0\le D\le W-h^2\le \frac{317}{315}D.                          \tag{3}
$$
Each nonempty positive component has positive density. This proves the remaining two tests.

## 4. How much density can small components hide?

Let $r>0.9659067$, $R\ge8$ an integer, and
$$
    B_R=\min(2^R,64\cdot 2^{H_2(\log_3 2) R}).
$$
Here $H_2$ is binary entropy. With $H$ the density of eventual periodicity, the [quantitative bounds](../formal/Collatz/PhaseExtraCycles.lean) and their [escape counterpart](../formal/Collatz/PhaseFlight.lean) give
$$
 \begin{aligned}
        \sqrt D&\le 1-h\le K_r r^R+\sqrt{\tfrac{317}{315} B_R D},\\
        \sqrt F&\le 1-H\le K_r r^R+\sqrt{B_R F}.
 \end{aligned}                                                     \tag{4}
$$
The left inequalities use $\sum b_i^2\le(\sum b_i)^2$ for nonnegative weights. For the right ones, the mass outside components with least member at most $2^R$ is bounded by $K_r r^R$ from [adaptive descent](CollatzAdaptiveDescent.md). Every two distinct least members remain distinct under every common shortcut iterate. The [image estimate](CollatzImages.md) therefore bounds the number of representatives in $[1,2^R]$ by $B_R$. Cauchy–Schwarz on this set gives the square-root term in (4), using (3) in the first case.

In fact, [the same bound](../formal/Collatz/PhaseSubmass.lean) $K_r r^R+\sqrt{B_R\sum_z p_z^2}$ controls $\sum_z p_z$ for **any** weights $0\le p_z\le a_z$, with the same $K_r$. This sharper count is useful at large ranks. The constants and inequalities describe limiting densities. They do not bound the error when a limit is replaced by a particular finite sample.

## 5. A nonnegative test for other cycles

Let $V_N$ count intersections as in $W_N$, restricted to pairs for which the first shortcut path **has** repeated by $5x$ and the second path fails both optional-step comparisons of the [pair test](CollatzPhases.md). Normalize by $N^2$. Then
$$
        V_N\to V=D-F=\sum_{z\in\mathcal P,\ z\ne1}(1-2/d_z)a_z^2 .
$$
Indeed the optional-step event has probability tending to $2J_T$. Its overlap with the no-repetition condition is negligible. To see this, first fix a state cutoff. On bounded states a transient endpoint has negligible mass and a periodic endpoint first entered only in the last lap has negligible mass by the first-visit estimates. Beyond the cutoff use the uniform small-atom bound on the second path. The [overlap argument](../formal/Collatz/PhaseAliasing.lean) justifies subtraction in the limit.

The [cycle theorem](../formal/Collatz/PhaseExtraCycles.lean) gives $\sqrt V\le H-h\le K_r r^R+\sqrt{(317/315)B_R V}$. Thus the two nonnegative tests $V_N\to0$ and $F_N\to0$ together are equivalent to Collatz. The first is equivalent to the absence of any positive ordinary cycle outside $1,4,2$.

## 6. Numerical checks

The [checker](../checks/verify_intersections.py) records all starts visiting each state using bit sets, verifies shortcut times along ordinary prefixes, computes the union of partners for each first start, and checks the result by direct comparison on small samples. The [output](../checks/results/intersections.txt) gives counts and signed differences of counts. The column `repeated_unmatched` gives the numerator of $V_N$ and `no_repeat_matched` gives the overlap count. Divide by $N^2$ for the corresponding rates.

For $N=15$ every pair intersects. The count difference corresponding to $W_N-2S_N$ is $-1$, while that for $2S_N-3O_N$ is $-5$. In contrast the number counted by $F_N$ is always nonnegative. The final column subtracts the [optional-step matches](CollatzPhases.md) from the intersecting pairs. This last difference counts a set, since every match at $5x$ or $5x+1$ shortcut steps lies within the two ordinary paths of length $20x$. It has the same normalized limit $D$ by the two-time formula.
