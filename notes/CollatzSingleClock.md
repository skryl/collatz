# Comparing two clocks on one input

[Lean tests](../formal/Collatz/PhaseTrioTest.lean) · [Prediction](../formal/Collatz/PhasePredLimit.lean) · [Integer inequality](../formal/Collatz/PhasePredCorrection.lean) · [Finite examples](../checks/results/single_clock.txt)

## 1. Three chances for a match

Take one uniformly chosen $n\in\{1,\ldots,N\}$. Write $x=1+\lfloor\log_2 N\rfloor$, $k=8x+3$, $\ell=8x$. Compare the shortcut endpoint $T^k n$ with the three ordinary states $C^\ell n,C^{\ell+1}n,C^{\ell+2}n$. Accept if there is a match. Neither path needs to be checked for a visit to 1.

For each cyclic component of positive integers, let $a_z$ denote its natural density and $e_z$ its ordinary period. Use the [component theorem](CollatzTerminalBranches.md) to set
$$
 H=\sum_{z\text{ cyclic}} a_z,\qquad
 M=\sum_{z\text{ cyclic}} \frac{a_z}{e_z},\qquad h=a_1.
$$
Record a repeat if the shortcut states at indices $0,\ldots,2k$ are not distinct. There are three disjoint cases.

| Event | Limiting probability | When the probability tends to zero |
| --- | --- | --- |
| Match | $3M$ | Never, since $3M\ge h>0$ |
| Miss with a repeat | $H-3M$ | No other positive cycle |
| No repeat | $1-H$ | Every positive orbit is eventually periodic |

In particular, the miss rate tends to zero if and only if Collatz holds. Its limit satisfies
$$
 \frac{514}{517}(1-h)\le 1-3M\le 1-h.                       \tag{1}
$$

To see the exact split, write $Q_k(n)$ for the number of odd departures among the first $k$ shortcut steps. The identity $T^k n=C^{k+Q_k(n)}n$ places that state at a strictly later ordinary index than all three candidates. A match therefore forces a repeat. In detail, if the earlier ordinary visit is between shortcut states, the next ordinary step is a shortcut state. The later occurrence has the same successor. The [finite argument](../formal/Collatz/PhaseTrio.lean) bounds both shortcut indices by $2k$. The three candidates are pairwise distinct because a positive ordinary orbit has neither period one nor period two. The [early repeat theorem](../formal/Collatz/PhaseRepeat.lean) gives the third row. Each extra cycle has $e_z\ge517$ by the [period inequalities](CollatzPairTests.md). This gives (1) and the lower bound $(514/517)(H-h)$ for the second row. Every nonempty component has positive density.

## 2. The two ways to agree

For arbitrary nonnegative $k,\ell$, let $G_T(k),G_C(\ell)$ be the [Gaussian arrival probabilities](CollatzTimedPairs.md) with sample bound $N$. Uniformly in both deadlines as $N\to\infty$,
$$
 \Pr(T^k n=C^\ell n)
   =\Pr(k+Q_k(n)=\ell)+M\min\{G_T(k),G_C(\ell)\}+o(1).       \tag{2}
$$
The first term can be essential, for instance at $k=\ell=0$. With $\ell<k$ it vanishes identically. At the three deadlines in §1 both Gaussian probabilities tend to one, giving the first row.

Here is the [proof](../formal/Collatz/PhaseCoincidence.lean). After excluding exact agreement of indices, a common state must be periodic. Sum first over a finite number of these states. For each such $y$, the [joint phase theorem](../formal/Collatz/PhaseJointState.lean) gives its shortcut endpoint mass divided by its ordinary period, times the minimum in (2), up to $o(1)$. The uncounted periodic states can be made uniformly negligible by the periodic endpoint tail estimate. Summing the shortcut masses on a cycle gives $a_z$.

The overlap of periodic agreement with exact agreement of indices is negligible. Indeed, fix a shortcut cycle point $y$ of period $d$ and an arbitrary integer $m>0$. If its first shortcut visit is at $i\le k$, fix $(k-i)\bmod dm$. This fixes $i\bmod dm$. Exact agreement also fixes the odd count at the first visit modulo $m$, since $m$ whole laps contribute zero modulo $m$. By [joint equidistribution](../formal/Collatz/PhaseCoincidenceAtom.lean), the $dm$ choices together account for at most $a_z/m+o(1)$. Let $m$ grow after taking the limit. This argument also bounds the probability of any fixed number of guesses for $Q_k(n)$ on periodic endpoints, even when the guesses depend on $y,N,k$.

## 3. Predicting the odd count

Allow a list of at most $m$ guesses for $Q_k(n)$ at each possible observed value $T^k n$. Let $B_m(N,k)$ be the greatest success probability among all such lists. With
$$
 U=1-HG_T(k),
$$
the following bounds hold as both $N,k$ tend to infinity with no further restriction. For each fixed $m$,
$$
 B_m\le(1-3^{-m})U+o(1),\qquad
 B_{139+m}\ge (1-3^{-m})U-o(1).                            \tag{3}
$$
In particular $U/145-o(1)\le B_1\le 2U/3+o(1)$, by taking $m=5$ for the lower bound and using $B_{144}\le144B_1$.

For the upper bound in (3), use the [ternary comparison](../formal/Collatz/PhasePredMerge.lean). Outside a set of relative size $o(1)$, the three starts $3n+i$ for $0\le i<3$ all have the same endpoint as $n$ and one fewer odd departure at time $k$. This follows by balanced mergers at $2n$ and $3n$ using $T(2n)=n$ and $T(2n+1)=3n+2$. Rounding endpoints of intervals affects only a bounded number of starts. Consequently the law on the first third of the sample is the full law with one added to the odd count, up to a total variation error tending to zero. Split the sample into successive thirds of this form. For any fixed number of splits their joint laws are those of the outer shell $N/3<n\le N$, with counts shifted up by $j$ and weights $2/3^{j+1}$, up to $o(1)$. The remaining mass is at most $3^{-J}$ after $J$ splits. This comparison preserves any restriction on the endpoint. A list of $m$ counts captures at most the sum of the $m$ largest weights for each shell observation. Apply this to nonperiodic endpoints and let $J$ grow. They have probability $U+o(1)$, while the periodic contribution to prediction is negligible by §2.

For the lower bound, a nonperiodic endpoint $y=T^k n$ is a first visit. The [first-visit bound](../formal/Collatz/PhasePredLower.lean) gives
$$
 3^{Q_k(n)}n \le 2^k y < 3^{Q_k(n)+139} n,                  \tag{4}
$$
using $\exp(152)<3^{139}$. Put $b=\lfloor\log_3(2^k y/N)\rfloor$, truncated below at zero. When $n>N/3^m$, (4) places $Q_k(n)$ between $\max(0,b+1-139)$ and $b+m$. This gives the required list. The [shell comparison](../formal/Collatz/PhasePredScale.lean) puts a fraction $1-3^{-m}$ of the nonperiodic mass in this range of starts up to $o(1)$.

## 4. An integer test for escape

Even with $k$ allowed to stay bounded, uniformly for all $k\ge0$ and all integer functions $n\le w(n)\le N$ on the sample,
$$
 \Pr\{2^k T^k n<3^{Q_k(n)+139} w(n)\}=U+o(1).               \tag{5}
$$
Indeed, every nonperiodic endpoint satisfies the test. For the opposite bound take $w(n)=N$. The same list argument covers every success with $n>N/3^m$. On periodic endpoints fixed lists succeed with probability $o(1)$ uniformly in $k$. Let $m$ grow to discard the remaining $3^{-m}$.

At $k=5x$, both the probability in (5) and the best single-guess probability tend to zero exactly when there is no escaping orbit. This condition alone permits additional cycles. The [finite checker](../checks/verify_single_clock.py) enumerates the three cases in §1, checks the index identity and lists, and counts both tests at $5x$. The factor $3^{139}$ makes (5) a weak diagnostic at small sizes. All displayed finite samples satisfy the inequality on every input.
