# 019 · Timing the first intersection

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Previous plan](018-synchronous-collisions-and-sampling.md)

## 1. Recover both deadlines

In [plan 018](018-synchronous-collisions-and-sampling.md) compare two independent positive starts through $N$. Allow their paths to meet at different times, bounded by $k$ and $\ell$. Write $a_z$ for the natural densities of the orbit components labeled by their least members. Prove or disprove
$$
 \Pr\{\exists i\le k,\ j\le\ell,\ T^i u=T^j v\}
    =G_N(k)G_N(\ell)\sum_z a_z^2+o(1)
$$
uniformly in both deadlines, where $G_N$ is the [shortcut Gaussian](../notes/CollatzGaussianClocks.md). Seek the corresponding ordinary and mixed-clock results. In particular replace the existing horizon of 20 ordinary steps per bit by a sharp transition.

## 2. Separate first landings from later meetings

Fix $B$ and observe the first entry into $[1,B]$. Use the [adaptive first-landing estimate](../notes/CollatzAdaptiveDescent.md) to make both the probability of never entering and the maximum probability of first entering at a particular point small for large $B$. For independent starts the chance of the same first landing is at most the maximum individual probability. Two paths meeting before either enters necessarily have the same first landing, or both avoid the interval.

If one has entered at $z$ by the meeting and the other has yet to enter, their common future is part of the orbit of $z$. If this future enters the interval there is a bound depending only on $B$ for the additional waiting time. Indeed among the finitely many starts $z\le B$, visits either end after a finite time or repeat on a finite cycle. Conversely two landings in the same component lead to an intersection with bounded additional waits on each side, by taking a maximum over finitely many pairs. Prove these finite statements without a global convergence assumption.

## 3. Identify the main term

Group the landings by component, retaining the first landing time. For every fixed $B$, a deadline for first entry into any fixed subset of $[1,B]$ is an additive clock above $B$. Derive the Gaussian law and uniform smallness of bounded time bands. Products of probabilities for the two independent samples give the sum of the squares of the retained component masses. Control the omitted part by the probability of avoiding $[1,B]$. First let $N$ grow, then increase $B$.

## 4. Exploit the comparison

Use a common deadline in the transition for both the unequal-time intersection probability and the equal-time collision probability. Separate cycles and escape by conditioning on absence of repetitions or by comparing the two maps. Look for inequalities forcing the residual mass to vanish. Test all first-entry implications independently on finite paths. Keep complete Lean statements, source links, numerical checks and an explicit record of the remaining upper bounds.
