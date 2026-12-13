# A tensor approach to Collatz

This is an independent Lean project on the `tensor` branch. Its goal is to
study how carries and boundary conditions restrict long Collatz trajectories.
The conjecture remains open.

The ordinary map sends an odd positive integer $n$ to $3n+1$. The shortcut
map $T$ folds the next halving into that step. Both maps halve even inputs.
[Orbit.lean](Collatz/Orbit.lean) proves the two clocks agree on reaching 1
and reduces the ordinary conjecture to strict descent under the shortcut map.

$$
\forall n>1,\quad \exists k,\qquad T^k(n)<n.
$$

The time $k$ may depend on $n$. The target of the tensor construction is to
eliminate every trajectory that stays above its starting height forever.

Build with `lake --wfail build` using the version in [lean-toolchain](lean-toolchain).
Only the Lean standard library is required.
