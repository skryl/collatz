# Common long Collatz stopping times in every ternary unit class

For every sufficiently large integer $X$ there is an odd $y$ with $X/2<y\le X$ reaching 1 for the first time after more than $41.677647\log X$ shortcut steps and more than $67.063075\log X$ ordinary steps. [Lean verifies](../formal/Collatz/CarryClocks.lean) both inequalities on the same start. In fact one pair of times can serve many starts in each of many prescribed classes.

Let $T$ be the shortcut map and $C$ the ordinary Collatz map. For a positive visitor $y$ to 1 let $\tau_T(y)$ and $\tau_C(y)$ denote its two first-visit times. All logarithms are natural unless a base is shown. Let $\kappa>1$ solve
$$
   \kappa\log\kappa-(\kappa-1)\log(\kappa-1)=\log 3.
$$
For $a\ge\kappa$ put
$$
   G=a\log 2-\log 3>0,\qquad
   A=\frac{a}{G},\qquad B=\frac{a+1}{G}.
$$

**Theorem.** A unit means a residue coprime to 3. Fix $a\ge\kappa$. Let $d=d(X)\ge0$, $g=g(X)\ge1$ be integers with $d=o(\log X)$ and $3^g=o(\log X)$. There are integer functions $u(X),v(X)$ with
$$
    \frac{u(X)}{\log X}\to A,\qquad \frac{v(X)}{\log X}\to B
$$
such that for every sufficiently large integer $X$ and every unit class modulo $3^g$, at least $2^d$ distinct odd integers $y$ in that class lie in $(X/2,X]$ and satisfy
$$
       \tau_T(y)=u(X), \qquad \tau_C(y)=v(X).
$$
The same pair of exact clocks works throughout the family.

The conclusion extends to $d/\log X\to\delta$ for $0\le\delta<1/(6\log 2)$ if the two limiting coefficients are replaced by
$$
   A L+6\delta,\qquad B L+7\delta,\qquad
   L=1-\delta(6\log 2-\log 3).
$$
Here $2^d=X^{\delta\log 2+o(1)}$. In particular one can take a positive exponent for any prescribed strict losses in the two time coefficients.

The case $a=\kappa$ and $\delta=0$ includes the lower direction for the extremal shortcut coefficient predicted by Lagarias and Weiss. The [single-chain argument](CollatzCarryTransfer.md) gives this lower direction. See its references to [Applegate and Lagarias](https://arxiv.org/abs/math/0103054) and [Leen, §9](https://doi.org/10.5281/zenodo.23268829). We use only the [finite inverse slope](CollatzFiniteSlope.md) as the main input. A matching upper bound and universal convergence both remain open.

## 1. Exact budgets

At a positive integer unit $x$ an inverse gap $e\ge1$ leads to a unit $y$ when $2^e x=3y+1$. The word $w=(e_1,\ldots,e_n)$ has cost $s=\sum e_i$. At its endpoint $y$,
$$
  2^s x=3^n y+D(w),\qquad
  D(w)=\sum_{i=1}^n3^{i-1}2^{e_{i+1}+\cdots+e_n}\le3^n2^s.
$$
This identity with positive gaps and a unit endpoint suffices for legality. Modulo three it forces the first division, then the shorter identity holds at the child. Repeating gives the whole word, with each earlier state a unit. At given length and cost the integer $D(w)$ determines $w$. For $n\ge2$ the binary valuation of $D(w)-3^{n-1}$ gives $e_n$. Remove the last term, divide by $2^{e_n}$ and repeat, finally recovering the first label by subtraction from the cost.

Write $W(n)$ for the least budget admitting a legal $n$-word at every unit root. The finite inverse theorem gives $W(n)/n\to\kappa$, strictly from above for $n>0$.

\newpage

**Exact adjustment.** For $g\ge1$, every integer cost $s>2\cdot3^{g+1}$ works for a two-gap word from any unit $x$ to any given unit class $b\bmod 3^g$. Indeed choose $1\le f\le2\cdot3^{g+1}$ with
$$
       2^f\equiv2^s x-3-9b\pmod{3^{g+2}}.
$$
The right side is a unit. The powers cover all units because $2^{2\cdot3^k}=1+3^{k+1}c_k$ with $c_k\equiv1\bmod3$ by cubing from $k=0$. Each exponent solving a given class therefore lifts to the three next trits by adding $0,2\cdot3^k,4\cdot3^k$. The word $(s-f,f)$ ends at $(2^s x-3-2^f)/9$, a positive integer in the requested class.

It follows that every $n\ge2$ and every integer $s>W(n-2)+2\cdot3^{g+1}$ admit a route of length $n$ with **exactly** this cost from every supplied unit to every prescribed unit class modulo $3^g$. Use a cheap word of length $n-2$ followed by the adjustment. For $3^g=o(n)$ and any rational $c>1$, all costs $s\ge\lfloor cn\rfloor$ admit these routes for all large $n$ exactly when $c>\kappa$. The reverse implication uses $W(n)>\kappa n$.

## 2. A path from 5

An elementary schedule supplies an infinite legal path at every root, with cumulative costs $S_n/n\to a$. At block $j=0,1,\ldots$ request length $2j+2$, terminal residue $1\bmod3$ and exact cost
$$
      W(2j)+19+\lfloor(a-\kappa)(2j+2)\rfloor .
$$
Section 1 ensures each request is possible. The block cost divided by the block length tends to $a$. Taking the weighted average proves convergence along the checkpoint lengths $j(j+1)$. Consecutive positive checkpoints have ratio tending to one, so monotonicity of the cumulative cost proves the limit at every prefix.

From 5 let the path states be $x_n$. Every state is odd and greater than 1. Each inverse step adds its label to the shortcut time, and one more to the ordinary time. The intermediate halvings cannot hit 1 before arriving at the previous odd vertex. Therefore
$$
    \tau_T(x_n)=S_n+4,\qquad \tau_C(x_n)=S_n+n+5 .
$$
Distinct shortcut times imply distinct states and hence $x_n\to\infty$. The identity
$$
 \log x_n=\log 5+S_n\log 2-n\log 3-
   \sum_{i=1}^n\log(1+1/(3x_i))
$$
gives $\log x_n/n\to G$ by Cesàro averaging. In fact, $x_n\ge e^{nG/2}$ eventually, so the error series converges. Thus $3^n x_n/2^{S_n}$ has a [positive limit](../formal/Collatz/CarryHeight.lean).

At any large integer ceiling $Y$, take $x=x_j$ immediately before the first path vertex above $Y$. Both $j$ and $j+1$ tend to infinity, so $\log x/\log Y\to1$ by the sandwich $x_j\le Y<x_{j+1}$. The two clocks at $x$, divided by $\log Y$, tend to $A,B$ respectively.

\newpage

## 3. Branching in an octave

Put
$$
    m=6d+2\cdot3^{g+1}+3,\qquad H=3^{d+2}X,\qquad Y=\lfloor H/2^m\rfloor .
$$
Then $\log Y/\log X\to L>\delta\log 3$. Choose $x$ at this ceiling by §2. In particular $x\ge20\cdot3^{d+2}$ for all sufficiently large $X$. Choose the greatest $s$ with $2^sx\le H$. We have
$$
     s\ge m,\qquad H/2<2^s x\le H,\qquad s/\log X\to6\delta .
$$

For any unit $z\ge10\cdot3^{d+2}$ with $t>6d+2\cdot3^{g+1}$ and
$$
          3H/5\le 2^t z\le H ,
$$
there are at least $2^d$ legal words of length $d+2$ and exact cost $t$ to each requested unit class. Take either of two legal gaps among the first six at each of $d$ steps, then use the two-gap adjustment in §1. The two choices exist by the powers of two modulo nine. All the final vertices are distinct at fixed $z$ and class by the decoding of $D(w)$. The same identity gives
$$
      3^{d+2}y=2^t z-D(w)\in[0.9\cdot 2^t z,2^t z]
$$
and hence $X/2<y\le X$. Every intermediate vertex exceeds 1 since $z\ge10\cdot3^{d+2}$ and each step from a positive integer $z'$ leads to a value at least $z'/3$. Thus for odd $z$ reaching 1, these words add exactly $t,t+d+2$ to the two clocks.

Use $z=x,t=s$ if $2^sx\ge3H/5$. Otherwise first take one legal gap $e\le4$ from $x$, possible by inspection modulo nine. Put $z=(2^e x-1)/3$ and $t=s+2-e$. We still have $z\ge10\cdot3^{d+2}$ and $t>6d+2\cdot3^{g+1}$. Moreover
$$
   3\cdot 2^t z=4\cdot2^s x-2^t,\qquad 2^t\le4\cdot2^s\le 2^s x/5.
$$
Since $H/2<2^s x<3H/5$ this puts $2^t z$ in the required range. This preliminary choice is made once for all classes. The clock increments relative to $x$ are either $(s,s+d+2)$ or $(s+2,s+d+5)$. Dividing by $\log X$ now proves the announced limits.

## 4. Formal statements

In the namespace `Collatz.Carry`, [`prescribed`](../formal/Collatz/CarryPrescribed.lean) and [`rational_exact`](../formal/Collatz/CarryExactLimit.lean) give the path and the integer test. The [ceiling lemma](../formal/Collatz/CarryCeiling.lean) is `slow_selection`. The main theorems [`common_clocks` and `many_slow_octaves`](../formal/Collatz/CarryTreeLimit.lean) give the two multiplicity regimes. For each eligible class the proof gives an [injection](../formal/Collatz/CarryAbundant.lean) from a set of size $2^d$.

The [final statements](../formal/Collatz/CarryClocks.lean) include the first-visit conditions and [the audit](../formal/Audit.lean) expands both iterations explicitly. Rational bounds on $\kappa$, $\log2$ and $\log3$ give
$$
 41.677647 < \frac{\kappa}{\kappa\log2-\log3}<41.677649,\qquad
 67.063075 < \frac{\kappa+1}{\kappa\log2-\log3}<67.063078.
$$
For $a=\kappa$ and $\delta=0$, the strict lower estimates then hold for all sufficiently large $X$. The argument supplies no numerical cutoff.

The [checker](../checks/verify_long_clocks.py) tests 17,472 exact two-step adjustments and both forms of the branching construction. It independently iterates the ordinary and shortcut maps from 14,452 constructed starts. In the largest sample, 128 per class in all 54 unit classes modulo 81 share first times 618 and 630. These finite examples check the constructions. The limiting constants come from the proof. See the [output](../checks/results/long_clocks.txt).
