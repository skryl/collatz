# A parity-only test for escape

The equivalence below is also proved and formalized by
[Omar Javier Said Duran](https://doi.org/10.5281/zenodo.25071970).
Here we use the carry bound and the sparsity of families of
nonmerging trajectories.

The main result of [Split.lean](../Collatz/Split.lean) is an equivalence
for **each** start $n$. Write $s_j(m)$ for the number of odd steps among
the first $j$ shortcut steps from $m$. Then

$$
T^i(n)\to\infty
\quad\Longleftrightarrow\quad
\exists i,\ m=T^i(n),\quad \forall j\ge0,\quad 3^{s_j(m)}\ge 2^j.
$$

Here $m$ denotes the new start at time $i$. On the right the same shift
must work for **all** prefix lengths. This is `escape_iff_safe_tail`.
In particular `conjecture_iff_split` reduces ordinary Collatz to two claims.

* Every positive integer has a prefix with $3^{s_j}<2^j$.
* No integer greater than 2 lies on a shortcut cycle.

Both claims remain open. The first is a test of the multiplicative
coefficient. It need not be assumed that the first coefficient deficit
already gives a drop in the actual trajectory.

## 1. One contraction counts inputs, the other counts images

Consider a finite list $x_i$ such that for every fixed $j\ge0$ the values
$T^j(x_i)$ are pairwise distinct. We call these starts parallel. Any
segment of a trajectory with no repeats qualifies, as do distinct points
on a collection of disjoint cycles. Write $H(x,B)$ for the number of
entries below $B$.

Choose an integer weight $c\ge1$ for each odd step. The exact tilted sum is

$$
\sum_{r=0}^{2^k-1} c^{s_k(r)} = (1+c)^k.
$$

This is the product of $k$ independent two-entry sums, by the parity-word
bijection. The Lean proof pairs $r$ with $r+2^k$ at the next cut.
The two new parities are complementary.

An entry $x_i<2^k$ either has at least $s+1$ odd steps, costing at least
$c^{s+1}$ of that sum, or it lands below $3^s$ by the carry bound.
[Moment.lean](../Collatz/Moment.lean) proves the transfer inequality

$$
c^{s+1} H(x,2^k)\le (1+c)^k + c^{s+1}H(T^kx,3^s).
$$

Only the input list must be distinct here. For parallel starts the new
list $T^kx$ is itself parallel, so the argument repeats. Use
$c=2$, $k=8(t+1)$ and $s=5t$. Since $3^5=243<256$ and
$3^8=6561<2^5\cdot206$, the result is

$$
H(x,256^{t+1})\le 16\cdot206^{t+1}+H(T^kx,256^t).
$$

Inducting over all parallel families at once gives
$H(x,256^t)\le17\cdot206^t$ for every $t$. This is a power saving.
No probabilistic assumption has been made about the parity sequence of an
individual integer.

## 2. Summing the additive terms

Let $w_i$ be nonnegative integers with $w_i x_i\le U$. In the shell
$256^t\le x_i<256^{t+1}$ there are at most $17\cdot206^{t+1}$ entries,
each with weight at most $U/256^t$. Summing the geometric bound gives

$$
\sum_{x_i\ge256^t} w_i \le 18000\,U\,(206/256)^t.
$$

[Tail.lean](../Collatz/Tail.lean) proves this for arbitrary finite lists
by induction from the last occupied shell. The bound has no dependence
on list length.

For a length $k$ trajectory write $x_i=T^i(m)$, $x_k=y$ and $A=2^k y$.
Recall the expansion $A=3^{s_k}m+B_k$. At each odd time $i<k$ assign
the weight $w_i=2^i3^{s_k-s_i}$. Even times have weight zero. These are
three times the contributions to $B_k$. We have

$$\sum_{i<k} w_i=3B_k,\qquad w_i x_i\le A.$$

The second inequality follows by keeping just the multiplicative part of
the remaining steps. [Correction.lean](../Collatz/Correction.lean)
constructs these weights and proves both assertions by induction.
If the segment is parallel and all preterminal $x_i\ge256^{64}=2^{512}$,
then $18000(206/256)^{64}<1/60$. Hence $180 B_k\le A$, or

$$179\cdot 2^k y\le 180\cdot 3^{s_k}m.$$

The large threshold is convenient for a uniform estimate. We will only
use it on a trajectory assumed to escape, which eventually stays above
every fixed threshold.

## 3. Why a safe tail must exist

On a deterministic map of natural numbers, a trajectory with no repeats
eventually avoids every finite set. A repeat forces eventual periodicity.
[Escape.lean](../Collatz/Escape.lean) proves these facts and the following
argument.

Start sufficiently far along an escaping trajectory that it stays above
$2^{512}$. If there were no safe tail, we could find a nonempty prefix of
slope less than one. From its endpoint find another such prefix, and
continue. The slopes multiply. This gives arbitrarily long prefixes of
slope at most one from the same start $m$. The bound in section 2 then
puts their endpoints below $2m$, contradicting escape.

Conversely, take a safe tail. A return from a positive value to itself in
$d>0$ steps has slope at most one by the affine formula. Equality is
impossible because $2^d$ is even and $3^{s_d}$ is odd. If the safe tail
ever entered a cycle, many copies of this strict contraction would make
the full prefix slope less than one, regardless of the transient part.
So the tail cannot repeat, and it escapes.

## 4. What this does and does not remove

The additive terms can be removed from the *existence* question for
escape, after allowing a shift. They still matter in testing finite
survival and in testing cycles. For example, the shortcut cycle
$1\to 2\to 1$ has slope $3/4$ across a complete lap. Every cycle has
a coefficient deficit, so an argument that only rules out infinite safe
words would still need to exclude other cycles.
