# A finite upper bound for separated pairs

[`pair_square`](../Collatz/PairCount.lean) proves that there is an absolute $C$ such that for every integer $H>0$, offset $d\ge0$ and interval $I$ of length $2^{H^2}$,

$$
H\,\#\{n\in I:T^{2H^2}(n)\ne T^{2H^2}(n+d)\}
\le |I|\left(C+\lfloor\sqrt d\rfloor\right).
$$

Here $T$ is the ordinary Collatz step. Agreement at the deadline puts positive labels in the same component of the three-node hypergraph. Missing the deadline says nothing conclusive about connectivity. A tiling argument gives [`sparse_separation`](../Collatz/UniformSparsity.lean), zero upper Banach density of pairs in different components at each fixed offset.

The proof adapts David Leen's [*Exact rates in Collatz synchronization*](https://doi.org/10.5281/zenodo.23268751), Section 2, and the [finite-tree proof on the main branch](https://github.com/skryl/collatz/blob/6f250a458fba31f78de1d3bdb733f16055850c3a/notes/CollatzFormalReduction.md#2-a-two-path-estimate-for-the-prefix-argument). This implementation uses only the Lean standard library. All inequalities below are checked with natural numbers or integers. Divisions in the exposition normalize the integer weights.

## Counting low bits

Read one binary digit by taking one ordinary even step or the ordinary odd step and the forced halving that follows it. Represent the current two labels by $x$ and $3^k x+c$, with $k\ge0$, $c$ an integer and $x$ affine of odd stride in the remaining digits. The powers of three record the difference in accumulated odd inputs. The next bit makes $x$ even or odd in exactly one of the two children each.

| Condition | $x$ even, new $(k,c)$ | $x$ odd, new $(k,c)$ |
| --- | --- | --- |
| $c$ even | $(k,c/2)$ | $(k,(3c+1-3^k)/2)$ |
| $c$ odd and $k>0$ | $(k+1,(3c+1)/2)$ | $(k-1,(c-3^{k-1})/2)$ |
| $c$ odd and $k=0$ | $(1,(3c+1)/2)$ | $(1,(1-3c)/2)$ |

The lower right entry exchanges the two forms. At $(0,0)$ both the labels and their clocks agree. [PairClock](../Collatz/PairClock.lean) accounts for the ordinary step counts even when the forms are exchanged. [PairCount](../Collatz/PairCount.lean) splits the count into even and odd indices, so the result holds for every initial label of the interval.

## Paying for time below height $H$

Write $v(k)=v_2(3^k-1)$ and $w(k)=v(k)+1$ for $k>0$, with $w(0)=0$. The [order estimate](../Collatz/Waiting.lean) gives $\sum_{j=1}^k w(j)\le4k$ by separating even and odd $j$.

At positive $k$, let $D$ be the order of $c$ if it is below $v(k)$ and $v(k)+1$ otherwise, including $c=0$. At $k=0$ set $D=0$. Whenever $k>0$ stays put, [the average of the two child charges](../Collatz/Delay.lean) is at most $D-1$.

Starting at $A(0)=0$, use

$$
A(k+1)-A(k)=24H-4\sum_{j=1}^{k} w(j).
$$

For $k\le H$, the [height score](../Collatz/GapScore.lean) $A(k)-w(k)+D$ lies between $Hk$ and $24Hk$. At $0<k<H$ it loses at least one on average at each digit, by the holding bound or the second difference of $A$. At zero a new excursion can cost up to $24H$.

## Paying for returns to gap zero

Put $u=\lfloor\sqrt{|c|/3^k}\rfloor$. For the two children, [Magnitude](../Collatz/Magnitude.lean) proves

$$
100u_L\le71u+300,\qquad100u_R\le123u+300.
$$

With $r=19/20$, the [adjusted score](../Collatz/GapWeight.lean) is

$$
972800-24320(k+40)r^k+r^k(u+4D).
$$

It is nonnegative and does not increase on average at positive gaps. For a move, the second difference of $24320(k+40)r^k$ is $64(k+1)r^k$, enough for the additive terms. For a hold, the drop in $D$ suffices.

At zero and large $u$, contraction pays for another excursion. The remaining offsets form a fixed finite set. Each has some word reaching $(0,0)$, proved by [descent on the absolute offset](../Collatz/BinaryPair.lean). Choose one depth $J$ at which every such state has at least one merging word. If $N_i$ counts unmerged words of length $i$, the bounded integer correction

$$
Q_J=\sum_{i=0}^{J-1}2^{J-i}N_i
$$

drops in mean by $2^J-N_J$ at every unmerged state. Add $10^6 Q_J$ to the adjusted score. The resulting [visit score](../Collatz/GapZero.lean) drops in mean by at least 25 at every unmerged zero-gap state. The large constants simplify the inequalities. No useful numerical value of $J$ is asserted.

## Finite induction

Add $H$ times the visit score to the height score and clear the common denominator $20^H$. Before normalization, the combined score loses at least one in mean at each unmerged state below $H$ and is at least $H^2$ at height $H$. [Survival](../Collatz/Survival.lean) proves by induction that $tN_t/2^t$ is at most this normalized initial score for $t\le H^2$. Take $t=H^2$, $k=0$ and $c=d$. This gives the claimed bound, without a measure space or an infinite stopping-time argument.
