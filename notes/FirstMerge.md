# Three starts and the first agreement

Let $T$ be the ordinary Collatz step. The edges remain $E_x=\{x,T(x),T^2(x)\}$. Fix nonnegative offsets $d,e$ and consider the **three starts** $n,n+d,n+e$. They need not be vertices of one edge. No convergence or density hypothesis is needed in the following bounds.

## Results

1. For any interval $I$ of $2^k$ consecutive positive labels and any $t\ge2k$,

$$
\#\{n\in I:T^t(n),T^t(n+d),T^t(n+e)\text{ pairwise different}\}
\ \le\ C_{d,e}\,\frac{2^k}{k+1}.
$$

   The same upper bound holds for three distinct unordered edges at time $t$. See [TripleCount](../Collatz/TripleCount.lean) and [ThreeClocks](../Collatz/ThreeClocks.lean).

2. Write $B(n)=2(1+\lfloor\log_2 n\rfloor)$. For **every fixed** $w$,

$$
\sum_{\substack{n\ge1\\
|\{T^{B(n)}(n+i):0\le i\le w\}|\ge3}}
\frac1{n+1}<\infty.
$$

   Thus outside a set with finite reciprocal sum the *whole window* has at most two labels at the stated deadline. The same holds for eventual equal-time classes and for connected components. The finite-horizon statement is stronger. The first bound alone would give a divergent comparison series. The proof uses a bound on the sum over all levels.

3. A [consequence for connectivity](#what-remains-for-connectivity) identifies a particular two-label configuration that any counterexample would have to produce frequently.

## Reading a common binary input

As in [the pair estimate](BinaryPairs.md), read one bit by applying $C(x)=x/2$ for even $x$ and $C(x)=(3x+1)/2$ for odd $x$. At a given node each current label is an affine function of the remaining input with odd stride. Let $p_i$ count the odd inputs of lane $i$. At depth $t$ its ordinary clock is $t+p_i$. Each $p_i$ goes up by one on exactly one child. All three use the **same** input bit.

For each pair keep its gap $k=|p_i-p_j|$ and signed offset $c$ in the relation $y=3^k x+c$ with the smaller count first. A pair merges at $(k,c)=(0,0)$. Its two labels and their ordinary clocks then coincide throughout the remaining subtree. A node is live if no pair has merged. [TripleTree](../Collatz/TripleTree.lean) verifies that each pair sees both of its usual children, allowing either order.

## Why the product helps

Let the ordered counts be $p\le q\le r$. Write $k_i$ for the three pair gaps and put

$$
D=\sum_i k_i=2(r-p),\qquad
A=D^2-2\sum_i k_i^2=4(q-p)(r-q).
$$

When all counts differ, the order cannot reverse in a single step. The two adjacent gaps have mean increments zero. If the two exterior bits agree and the middle bit differs, the gap increments are opposite, so the product drops by one in mean. Otherwise one of the adjacent gaps stays fixed. Hence away from ties the area $A$ has nonpositive mean change, with a strict drop of four for the middle move. At a tie the sum of the two child areas can exceed twice the old area by at most $8(D+1)$. [TripleArea](../Collatz/TripleArea.lean) checks these inequalities.

### Paying at ties

Use the visit score $V_i$ from [the pair argument](BinaryPairs.md), in units with $20^H$ divided out. Here $H$ exceeds every gap needed in the finite calculation. Write $\Delta_i=2V_i-V_{i,L}-V_{i,R}$. For unmerged pairs, the [drop](../Collatz/VisitDrop.lean) and [difference](../Collatz/VisitSwing.lean) estimates give universal constants such that

$$
\Delta_i\ge0,\qquad V_i\le C(1+\Delta_i),\qquad
|V_{i,L}-V_{i,R}|\le C\Delta_i.
$$

At gap zero $\Delta_i\ge50$. At any gap at most six $\Delta_i$ has a uniform positive lower bound. The difference estimate uses the left child's bounded change in delay on a hold. On a move the exponential weight times the gap is controlled by the drop. The correction involving the finite merger budget is constant at all sufficiently large gaps.

Add $(D+K)\sum_i V_i$ to $A$. Away from ties the mean width is unchanged and its increment has magnitude at most two. The difference estimate bounds its correlation with the visit scores. At a tie the width can increase by two, but $\sum_i\Delta_i\ge50$ pays for the increase in area and the constant parts of the scores. A sufficiently large fixed $K$ pays for the remaining terms. [TripleVisits](../Collatz/TripleVisits.lean) and [TriplePotential](../Collatz/TriplePotential.lean) prove that the resulting score $P$ stopped at the first merge is nonnegative and superharmonic. Its two-child drop is at least one if a gap is at most six or the middle move occurs. Call either event a charge.

## Six digits and a congruence

Suppose some gap moves now and no node at depths zero through five below the current node has a charge. All counts remain strictly ordered there. Use the middle input $y$ as the variable modulo 64. After choosing which exterior bit differs, the three inputs have the form

$$
ay+c,\qquad y,\qquad by+d\pmod{64}
$$

with $c$ odd and $d$ even. The multipliers are $1$ or $3$ modulo eight because they are powers of three or their inverses. The middle lane takes all residues by its odd stride.

The [finite lemma](../Collatz/ParityCells.lean) says that either $b\equiv1$ and $d\equiv0$ modulo 32 or some $y$ makes both exterior parities different from the middle one at one of the first six positions. It checks four coefficients modulo eight, then lifts one binary digit at a time, discarding a cell as soon as it has a witness. The closed Boolean calculation is proved by kernel reduction. [SixDigits](../Collatz/SixDigits.lean), [TripleResidues](../Collatz/TripleResidues.lean) and [OrderedLanes](../Collatz/OrderedLanes.lean) transfer it to the original three lanes.

Thus at a moving node with no charge in that range some pair has a **deep hold**,

$$
3^k\equiv1\pmod{32},\qquad c\equiv0\pmod{32}.
$$

## How long can the delays last?

For $k>0$ write $v(k)=v_2(3^k-1)$, $w(k)=1+v(k)$ and $L$ for the delay in [the pair argument](BinaryPairs.md). Put all three quantities equal to zero at $k=0$. A deep hold is possible only at multiples of eight. Use

$$
g(k)=\mathbf1_{8\mid k}\max(w(k)-4,0),\quad
F(k)=w(k)+64g(k),\quad
U=L+64\mathbf1_{8\mid k}\max(L-4,0).
$$

Then $U\le F(k)$. At positive gaps on a hold, $U$ drops by at least one in mean, plus 64 on a deep hold. In the latter case both children still have delay at least four. Otherwise, at a multiple of eight both child offsets fail divisibility by 16, so neither child has a positive excess.

For $m\ge1$, $g(8m)=2+v_2(m)$. Summing the contributions from successive powers of two gives $\sum_{j\le k}g(j)\le3k/8$. Together with $\sum_{j\le k} w(j)\le4k$ this yields $\sum_{j\le k}F(j)\le28k$. [DeepCost](../Collatz/DeepCost.lean) uses the doubling recurrence directly.

Define $f(0)=0$ and $f(k+1)-f(k)=28+56k-2\sum_{j\le k}F(j)$. The [timer](../Collatz/DeepDelay.lean) $G=f(k)-F(k)+U$ is nonnegative. With $m$ the indicator of a move by this pair and $h$ that of a deep hold, at positive gaps it satisfies

$$
 G_L+G_R+2+128h\le2G+58m.
$$

On a move this follows from the second difference of $f$. At zero, allowing 186 extra on the right always suffices. In a three-lane split either zero or exactly two pairs move. With no charge in the next six levels, any move entails a deep hold, and $128>2\cdot58$.

## Summing over a finite tree

Add to the three timers 700 times the sum of the stopped score $P$ over depths zero through five of the subtree, counting nodes without averaging. This sum is at most $63P$ at the root. Its two-child drop is the sum of the individual drops at those depths. One charge anywhere in this range therefore pays for the entire possible increase in the three timers. In the absence of a charge the timers suffice. The combined two-child drop is at least two at every live node.

If $N_j$ is the number of live words of length $j$, [FirstBudget](../Collatz/FirstBudget.lean) and [FirstMerge](../Collatz/FirstMerge.lean) prove

$$
 \sum_{j=0}^k 2^{k-j}N_j \le C_{d,e}\,2^k .
$$

The proof is finite induction with $H=k+6$ for the initial equal slopes. No assumption on orbits or infinite stopping rule is required. As $N_j/2^j$ is nonincreasing, $(k+1)N_k\le C_{d,e}2^k$. Every pair merged at level $k$ agrees by ordinary time $2k$. For the series, apply the level $k$ estimate to the block $2^{k-1}\le n<2^k$ and sum the live proportions. If three values occur in the window, two of them differ from the left endpoint and each other. A finite union over their offsets gives the result for the whole window.

## What remains for connectivity

For any fixed $w\ge2$, let $F_w$ contain the positive even $n$ with all three properties below.

* $n$ and $n+1$ are in different components.
* $T^{B(n)}(n)=T^{B(n)}(n+2)$.
* For every $0\le i\le w$, $T^{B(n)}(n+i)$ equals one of the two labels obtained from $n,n+1$.

Then **Collatz is equivalent to convergence of the [weighted series](Weighted.md) over $F_w$**. In particular the smaller sufficient iterated-logarithm bound need only be proved on this set.

Indeed, for a coloring constant on components let $V(X)$ count changes at $0\le n<X$, and $Q(X)$ count even starts $n<X$ with colors $A,B,A$ and $A\ne B$. The invariance under doubling gives the exact identity $V(2X)=V(X)+2Q(2X)$. Thus if the weighted sum over $Q$ converges, so does that over $V$, by [Excursions](../Collatz/Excursions.lean) and [ChargeBounds](../Collatz/ChargeBounds.lean). A proper invariant coloring would force divergence over $V$ by positive density. Away from the summable set in Result 2, a positive start counted by $Q$ belongs to $F_w$, since equal labels have equal colors. The [density project](../density/ComponentDensity.lean) checks the real-series conclusions.

**The convergence over $F_w$ is open.** A first agreement does not imply that the remaining two labels are connected.
