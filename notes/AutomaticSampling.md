# Selecting indices by a digit rule

Let $A$ be a set of natural numbers recognized by a finite automaton in base $b\ge2$, allowing a finite prefix of exceptions. The automaton reads the most significant digit first. Suppose $A$ has positive upper density, so for some $d>0$ there are arbitrarily large cutoffs $X$ with at least $X/d$ accepted numbers in $[0,X)$.

## A test of convergence on selected blocks

Fix $m>0$, $r\ge0$ and a block of length $L+1$. Then Collatz is equivalent to the following condition.

> For each sufficiently large $k\in A$, at least one of $r+mk,\ldots,r+mk+L$ reaches 1.

The choice of position can vary from block to block. In fact, for every component there are constants $W,N$ so that **every** $X\ge N$ admits $k\in A\cap(X,WX]$ with the **whole** block in that component. Applying this conclusion to a component disjoint from 1 proves the reverse implication. See [automatic_component and conjecture_iff_automatic_blocks](../Collatz/Deadlines.lean).

The window width $W$ depends on the mask. For example, accepting only numbers with odd binary length permits $[4^j,2\cdot4^j)$ and omits $[2\cdot4^j,4^{j+1})$. One cannot require these indices inside every narrow relative interval.

## Counting synchronized indices

Let the reference be $x+mk$ and the other forms $b_i+a_i k$, with all slopes positive. In [automatic_sync_iff](../Collatz/Deadlines.lean) the exact criterion is

$$
\begin{aligned}
&\exists B\quad \{k\in A: T^B(b_i+a_i k)=T^B(x+mk)\text{ for every }i\}
   \text{ has positive lower density}\\
&\quad\Longleftrightarrow\quad
 A\text{ has positive upper density and } a_i/m\in 6^{\mathbb Z}\text{ for every }i.
\end{aligned}
$$

All densities are taken among **all** indices. The clock $B$ is fixed in advance. Endpoints can differ between indices. For incompatible slopes the count up to any fixed deadline $B$ is at most $2^B$ on the entire half-line, even without the digit restriction. See [synchronization](Synchronization.md).

## Why an upper density hypothesis suffices

1. [Cylinders](../Collatz/Cylinders.lean) treats the possible lengths of a suffix as tests on the prefix. After a finite cutoff, the test is determined by the state and whether the prefix is zero. Only finitely many tests occur.
2. If no fixed suffix length works below all leaves of arbitrarily deep complete subtrees, there is a uniform depth at which a whole subinterval is missing, whatever suffix length remains. For some $Q=b^e>1$, each aligned block of $Q^n$ consecutive indices then contains at most $(Q-1)^n$ members. This gives zero upper density. [AutomaticSets](../Collatz/AutomaticSets.lean) proves the bound and its contrapositive.
3. In the other case, replace the prefix of a complete subtree by a bounded representative of the same state. For some fixed $U,D$ and each $X>0$ there is $u\in[X,UX]$ such that every integer in $[u,u+X)$ is followed, within $D$ positions inclusive, by a member of $A$. This property alone suffices for the positive results. It also implies positive lower density.
4. [Sampling](../Collatz/Sampling.lean) puts the original affine family and all translations of its index by $0,\ldots,D$ on the same clock. Place the common parameter inside the good interval, then shift to an allowed index. The argument still gives the prescribed unit endpoint $z$ and the bound $2^t z\le C X$ for $X\ge K z$.
5. Choose linearly many distinct targets $z$ coprime to three, each comparable in size to $X$ and below $X/K$. The bound on $2^t z$ makes the deadline absolute. A single index supplies at most $B+1$ targets by time $B$, so linearly many indices are needed. Equality at any earlier time persists at the final deadline. [Distribution](../Collatz/Distribution.lean) also makes this transfer available for any prescribed set of unit targets with positive lower density.

These results use only Lean's standard library. They give no bound on the density of convergence by themselves.
