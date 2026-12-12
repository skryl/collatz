# Residual endpoints and a single sample length

[Plan](../plans/021-shared-endpoint-residuals.md) · [Lean theorem](../formal/Collatz/CutResidual.lean) · [Examples](../formal/Collatz/CutExamples.lean) · [Checker](../checks/verify_moving_cuts.py)

## 1. What to check

Label each $0\le n<2^k$ with its shortcut endpoint and number of odd departures, $(T^k n,Q_k(n))$. For a positive depth $a$, write $S(a,k)$ for the set of labels occurring on **both** sides of $r=\lceil2^k/3^a\rceil$, with $r$ itself on the right. Use $s$ for the prescribed total odd count.

Call a depth $a\le s$ clean at $(k,s)$ if every $(y,s)\in S(a,k)$ satisfies
$$
                  y\in\{3^{s-a}+1,\ 3^{s-a}+2\}.                 \tag{1}
$$
An empty set passes. For integers $A,P\ge0$, the slice test at $(k,s)$ asks whether some $a\ge A$ with $a+P\le s$ has all $P+1$ depths $a,\ldots,a+P$ clean. The condition can always be imposed with $A\ge1$.

**Theorem.** Fix any sequences of nonnegative integers $k_i,s_i$ with $s_i\to\infty$ and $s_i\le\beta k_i$ eventually for some $0<\beta<1/\kappa=0.6090897679\ldots$. The Collatz conjecture is equivalent to passing the slice test infinitely often for every $A,P$. There is no lower bound on the growth rate of $s_i$ beyond divergence. Under convergence, for each $A,P$ there is a fixed interval of depths passing at every sufficiently large $s$, simultaneously for every $k$.

In particular $k_i=2i,\ s_i=i$ works, as does $k_i=2^i,\ s_i=i$. A purely integer version allows choosing $k$ freely. For every $A,P,K$ one needs a single $s\ge K$ and a single $k\ge2s$ passing the slice test. Both versions are in [CutResidual](../formal/Collatz/CutResidual.lean). Unlike the [earlier test](CollatzMovingCuts.md), no observations at neighboring bit lengths are required.

## 2. The full label at a crossing

For $(y,a+u)\in S(a,k)$ there is a positive $x$ with $2^a(x+1)<3^a$ and an integer $0\le j\le k$ such that
$$
             Q_j(x)=u,\qquad y=3^u+T^j x.                      \tag{2}
$$
This [exact reduction](../formal/Collatz/CutReduction.lean) explains the two values in (1).

Take the first crossing of the left start as in the [translation proof](CollatzTranslationCost.md). At that time let $q$ be the accumulated odd count, $l$ the remaining time and $w$ the current state. The crossing inequalities give $q<a$ and
$$
       3^a w=3^q 2^l+D,\quad D>0,\qquad
       2^q(D+3^a)<3^q3^a .
$$
On halving, $D$ is halved. On an odd shortcut, $D$ becomes $(3D+3^a)/2$ and $q$ increases by one. Both inequalities persist. Stop when $q=a$, which occurs by the prescribed count. At this time $w=2^j+x$ where $j$ steps remain and $x=D/3^a$ is a positive integer satisfying the indicated bound. In the last $j$ steps, adding $2^j$ to $x$ preserves the entire parity word and increases the final endpoint by $3^{Q_j(x)}$. This proves (2).

If these finitely many $x$ all converge, take $U$ to be the largest of their first shortcut times to 1, using zero for an empty set. As soon as $u\ge U$ we have $j\ge u\ge U$, so (2) leaves residual 1 or 2. Taking a maximum over a fixed depth interval proves the forward implication.

## 3. One residual at many depths

Assume failure. There are integers $A,P$ such that for every $b>\kappa$ some $D$ has the following property. For every $u\ge0$ there are $u\le v\le u+P$ and a **single failing value** $z\ge8194$ such that
$$
 (3^v+z,a+v)\in S(a,k)
 \quad\text{whenever}\quad
 a\ge A,\qquad ba+\frac{233}{147}u+D\le k.                     \tag{3}
$$
The quantifiers place the choice of $v,z$ before both $a$ and $k$.

Indeed let $x$ be the least failure. Choose $r\le\lceil233u/147\rceil$ with $Q_r(x)=u$ using the [odd-count bound](CollatzMovingCuts.md). The [binary progression](../formal/Collatz/CutMoving.lean) supplies $r\le t\le r+P$, independently of $a,k$. After two inverse words from opposite sides of the cut and a common odd suffix, the paths reach $x+2^t$ with $a$ odd departures used. The remaining $t$ steps give $v=Q_t(x)$ and $z=T^t x$ by the same parity identity. All iterates of a failure fail, so the [small-case proof](../formal/Collatz/PhaseFloor.lean) gives $z\ge8194$. The [bounded offset estimate](../formal/Collatz/CutOffset.lean) supplies the cost in (3).

Suppose a proposed clean interval is $[a_0,a_0+P]$ with $a_0\ge A$ and $a_0+P\le s$. Take $u=s-a_0-P$ in (3). The choice $a=s-v$ belongs to this very interval, and $a+v=s$ exactly. Since $233/147<b$ and $a+u\le s$, the cost is at most $bs+D$. Choose $\kappa<b<1/\beta$. Eventually $bs_i+D\le k_i$, so that (3) contradicts (1). The integer version follows with $b=5/3$ and $s\ge3D$.

## 4. Both residuals actually occur

For each $b>\kappa$, the following [two infinite families](../formal/Collatz/CutExamples.lean) hold with no assumption on convergence. In each row some fixed $D$ suffices throughout. For every $j\ge0$, the label $(3^u+z,a+u)$ is shared whenever the indicated inequalities hold.

| $z$ | $u$ | Depth | Sufficient length |
| --- | --- | --- | --- |
| 1 | $2+9j$ | $a\ge2$ | $k\ge ba+18j+D$ |
| 2 | $123+729j$ | $a\ge6$ | $k\ge ba+1458j+D$ |

In the notation of the moving-cut proof take $(x,d,m,t)=(1,1,1,4+18j)$ or $(7,5,13,246+1458j)$. Both satisfy $m+3^d=2^d(x+1)$ and $2^{d+t}+m\equiv2\cdot3^d\bmod 3^{d+2}$. The kernel verifies the initial congruences, their periods and the two short orbits. Every extra two shortcut steps on the cycle add one odd departure. The [integer examples](../checks/results/moving_cuts.txt) use a simpler, less efficient inverse construction and recompute the labels from both starts.

The open estimate is to find arbitrarily long clean intervals under the theorem's quantifiers. An upper bound on the frequency of large residuals has to be compared with the unknown gap $P$ in (3).
