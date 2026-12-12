# Meetings with two deadlines

[Lean theorem](../formal/Collatz/IntersectionComparison.lean) · [Sharp criteria](../formal/Collatz/IntersectionLimit.lean) · [Integer scan](../formal/Collatz/IntersectionScan.lean) · [Plan](../plans/019-timing-the-first-intersection.md)

## 1. How long to run each path

Choose $u,v$ independently and uniformly from $1,\ldots,N$, including the diagonal. Use the shortcut map $T$ on either path or use the ordinary map $C$. For $f,g\in\{T,C\}$ put
$$
 P^{f,g}_N(k,\ell)=\Pr\{f^i u=g^j v\text{ for some }0\le i\le k,\ 0\le j\le\ell\}.
$$
The [component law](../formal/Collatz/BranchComponents.lean) gives the density $a_z$ of starts in the component with least element $z$, using zero for unused indices. Components are defined by intersecting forward orbits. Put $W=\sum_z a_z^2$, $h=a_1>0$ and $x=1+\lfloor\log_2 N\rfloor$.

Write $b_T=0$, $b_C=1$, $\alpha=\log_2 3$ and $d=1-\alpha/2$. With $\Phi$ the standard normal distribution function, the [arrival law](CollatzGaussianClocks.md) uses
$$
 c_f=\frac{1+b_f/2}{d},\qquad
 \sigma_f=\frac{b_f+\alpha c_f}{2\sqrt d},\qquad
 G_f(k)=\Phi\left(\frac{k-c_f x}{\sigma_f\sqrt x}\right).
$$

**Theorem.** Uniformly over both nonnegative integer deadlines,
$$
 P^{f,g}_N(k,\ell)=W\,G_f(k)G_g(\ell)+o(1).
 \tag{1}
$$
No assumption is made on the number of cycles or the presence of unbounded orbits. All four choices of the maps are covered by one Lean proof.

* At $k=\lfloor c_f x\rfloor$, $\ell=\lfloor c_g x\rfloor$, the limit is $W/4$. It equals $1/4$ exactly when Collatz holds.
* Along any sequence $N_i\to\infty$, the probability tends to one exactly when Collatz holds and both $(k_i-c_f x_i)/\sqrt{x_i}$ and $(\ell_i-c_g x_i)/\sqrt{x_i}$ tend to $+\infty$.
* An integer version uses $k_f=\lfloor482x/100\rfloor$ for $T$ and $\lfloor723x/100\rfloor$ for $C$. Write $A_N$ for the number of ordered pairs meeting by $k_f,k_g$. Collatz is equivalent to
$$
 \forall s,K\in\mathbb N\quad\exists N\ge K\quad sN^2<(s+1)A_N.
 \tag{2}
$$

Indeed $h^2\le W\le h^2+(1-h)^2$ by summing the nonnegative masses outside the component of 1 before squaring. As $h>0$, equality $W=1$ forces $h=1$. This implies Collatz by [positive failure density](CollatzFormalReduction.md). The other implications use $0\le G_f\le1$, strict Gaussian upper tails and the [rate bounds](../formal/Collatz/ClockDeadline.lean).

## 2. Comparing first entrances

Fix $B=2^R$. Write $L(n)$ for the first value in $[1,B]$, or zero if there is no such visit. This value agrees for $T$ and $C$. A shortcut from an odd $n>B$ skips only $3n+1>B$. Let $\tau_f(n)$ be the time of this visit, with $\infty$ for a miss. The [finite comparison](../formal/Collatz/IntersectionFinite.lean) gives $M=M(f,g,R)$ independent of $N,k,\ell$ with the following properties.

1. If $u,v$ are in the same component and $\tau_f(u)+M\le k$, $\tau_g(v)+M\le\ell$, they meet by the deadlines. Each of the finitely many pairs of low values in the same component has a common successor, allowing the two paths to take different numbers of steps. One can choose a common successor outside $4\bmod6$ so neither clock skips it.
2. If the paths meet by the deadlines and $L(u),L(v)$ are distinct and nonzero, then $\tau_f(u)\le k+M$ and $\tau_g(v)\le\ell+M$, and the components agree. Indeed, meeting before either first entrance forces equal first values. Once one path has entered, the meeting state lies on a path from a low value. If the other path still has to enter, the waiting time from the meeting is bounded in terms of $B$. From any fixed low value the first return, if it exists, has a finite delay. All later returns are concatenations of these same excursions. Changing clocks costs at most a factor of two on an excursion. Taking the maximum of the finite delays suffices, including paths which ultimately never return.

For any $\delta>0$, all sufficiently large fixed $R$ have, for all sufficiently large $N$,
$$
 \sup_{y\ge0}\Pr\{L(u)=y\}\le\delta.
 \tag{3}
$$
The [first-landing bound](CollatzAdaptiveDescent.md) applied to a singleton controls both that site and avoidance. For example the limiting uniform bound is $O((1.01\cdot0.9659067)^R+(1.01/2)^R)$. The [formal argument](../formal/Collatz/IntersectionAtoms.lean) also gives $\Pr\{L(u)=L(v)\}\le\delta$ by independence. The exceptional probability in part 2 is at most $3\delta$, allowing for a zero on either path.

## 3. Recovering the main term

Retain starts which enter $[1,B]$ and whose component has least member $z$. This property is shortcut-invariant above $B$ and has a natural density $b_z$ by the [mean theorem](CollatzNaturalDensity.md). It is empty for $z>B$. For all $z$, (3) implies $0\le a_z-b_z\le\delta$.

For either sign of a fixed integer shift $s$, the [clock](../formal/Collatz/IntersectionClock.lean) $\tau_f+s$ on this retained set has increment $1+b_f(n\bmod2)$ under a shortcut step above $B$. Consequently the fraction of starts retained with label $z$ and $\tau_f+s\le k$ is $b_zG_f(k)+o(1)$ uniformly in $k$. This includes $k<M$ for $s=M$. At fixed $B$ there are finitely many labels, so the convergence holds simultaneously.

In the [comparison of labels](../formal/Collatz/IntersectionLabel.lean), give misses distinct labels above $B$, disjoint on the two sides. For $s=M$ and for $s=-M$ the empirical frequencies differ from $a_zG_f(k)$ by at most $2\delta$ for large $N$, using $1/N$ for individual new labels. The second sample obeys the same bound. If two nonnegative sequences with sums at most one are approximated coordinatewise with error at most $2\delta$ by two more such sequences, their dot products differ by at most $4\delta$. Replace one factor at a time and sum against the other. This avoids a factor growing with $B$.

The two shifts give lower and upper bounds for $P^{f,g}_N$, with the additional $3\delta$ in the upper bound. Thus for every sufficiently large fixed $B$ the absolute error in (1) is eventually at most $7\delta$. Let $\delta$ decrease to zero.

## 4. Observing both clocks at once

There is also a more accurate way to recover the squared mass of components outside the basin of 1 from finite comparisons. For a periodic component $z$ let $d_z,e_z$ be its shortcut and ordinary periods. Put
$$
 J_T=\sum_{z\ \mathrm{cyclic}}\frac{a_z^2}{d_z},\qquad
 L=\sum_{z\ \mathrm{cyclic}}\frac{a_z^2}{d_z e_z},\qquad
 U(k,\ell)=\min\{G_T(k),G_C(\ell)\}.
$$
Use $Y_{k,\ell}(n)=(T^k n,C^\ell n)$. Then uniformly over four deadlines,
$$
 \Pr\{Y_{k,\ell}(u)=Y_{i,j}(v)\}
   =L\,U(k,\ell)U(i,j)+o(1).
 \tag{4}
$$
On a single path both deadlines have to be met. The [joint phase law](CollatzPhases.md) gives the smaller of the two marginal factors, with uniform phase residues on the two cycles in the component. For a given pair of states in that component, one from each cycle, the joint limiting weight before the time factor is $a_z/(d_z e_z)$. It is zero for all other pairs. The [joint state proof](../formal/Collatz/PhaseJointState.lean) controls the approximation uniformly in the pair of states by the single-coordinate bounds outside a finite set. Summing squares of the [joint weights](../formal/Collatz/PhaseJointMass.lean) gives $L$. The same dot product argument as above now proves (4).

The [cycle bounds](CollatzPairTests.md) give $d_z\ge317$ and $e_z\ge517$ on every positive cycle other than the one through 1. The cycle through 1 has periods 2 and 3. It follows that $J_T=3L$ exactly when there are no other positive cycles, since every such component has positive density. Moreover
$$
 \begin{aligned}
 0\le 6L-h^2 &\le \frac{6}{163889}\sum_{\substack{z\ne1\\z\ \mathrm{cyclic}}}a_z^2,\\
 D_2=W-6L &\le W-h^2\le\frac{163889}{163883}D_2 .
 \end{aligned}
 \tag{5}
$$
The factor follows from $317\cdot517=163889$. This improves $317/315$ from the shortcut observation alone. [Lean](../formal/Collatz/PhaseJointGap.lean) also gives, for each $r>0.9659067$ and all $R\ge8$,
$$
 \sqrt{D_2}\le1-h\le K_r r^R+
 \sqrt{\frac{163889}{163883}\min\{2^R,64\cdot2^{H_2(\log_3 2)R}\}D_2}.
$$
In particular $D_2=0$ would suffice. Establishing this equality remains open. The inequality applies to the limiting coefficients. It gives no certified estimate of $h$ from a single finite experiment.

## 5. Finite checks

The [checker](../checks/verify_timed_pairs.py) records minimal visit times through the first repetition for $1\le n\le128$. For each dyadic barrier from 2 to 128 it checks the first values for the two clocks and both directions of §2 on all ordered pairs. All these starts reach 1, so it uses the maximum time to 1 from the low set plus three steps as a common reserve.

For the [table](../checks/results/timed_pairs.txt) each row is indexed by $N,k,\ell$. The three meeting columns use deadlines $(k,k)$, $(k,\ell)$ and $(\ell,\ell)$ for map pairs $(T,T),(T,C),(C,C)$ respectively. The fourth counts agreement of both endpoint coordinates, using the same deadlines on each start. Divide by $N^2$ for these probabilities. The last column counts individual starts with $T^k n$ among the last three ordinary states through step $\ell$, so its denominator is $N$. Bit sets for the meeting counts are checked against direct enumeration for small samples.
