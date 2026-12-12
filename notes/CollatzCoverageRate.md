# How much decay would prove Collatz?

[Plan 034](../plans/034-polynomial-coverage-and-inverse-budgets.md) · [Subquadratic estimate](CollatzSparseMergers.md) · [Polynomial estimate](CollatzPolynomialMiss.md) · [Earlier theorem in Lean](CollatzQuadratic.md)

For $1\le n\le X$ consider the $D$ consecutive starts beginning at $n$. Let $M_X(D)$ be the fraction of anchors $n$ for which no start ever reaches one. In this note all logarithms are to base two. Write $x=\log X$, $a=\log D$.

**Summary.** A paper proof shows that any fixed power saving on $M_X(\lfloor X^\lambda\rfloor)$ along a subsequence, for one sufficiently small fixed $\lambda>0$, would prove Collatz. In particular the size of the required power may depend on $\lambda$ and may be arbitrarily small. There is a second test at $X=2^{m^3}$ and $D=2^{m^2}$ with no unspecified constants. Neither upper estimate has been proved.

## 1. A uniform lower bound under failure

Suppose at least one positive integer never reaches one. There is an absolute $p_*>0$ such that **for each** $\epsilon>0$ there is $c_\epsilon>0$ with
$$
                  M_X(D)\ge c_\epsilon\,2^{-\epsilon a^2/x}
                  \qquad(1\le D\le X^{p_*})                       \tag{1}
$$
for all sufficiently large $X$. The range of widths is independent of $\epsilon$. In particular whenever $a/\sqrt x\to\infty$ in this range,
$$
                      -\log M_X(D)=o(a^2/x).                      \tag{2}
$$
At fixed polynomial width $0<\lambda\le p_*$ this says $M_X(\lfloor X^\lambda\rfloor)=X^{-o(1)}$. The fraction still tends to zero by [coverage at larger widths](CollatzRotation.md). A subpower lower bound is compatible with convergence to zero.

**Proof.** Use the label $f$ indicating a visit to one. Its mean $h$ is strictly below one by the [density equivalence](CollatzNaturalDensity.md). Choose $0<p_*<\lambda_0$ from [the polynomial theorem](CollatzPolynomialMiss.md). To prove (2), take subsequences along which $a/x$ has a limit. A positive limit gives (2) from that theorem since $a^2/x$ is then comparable to $x$. Limit zero gives (2) by [the partial merger theorem](CollatzSparseMergers.md), equation (2) there.

If (1) failed for some $\epsilon$, there would be a sequence $X\to\infty$ with $a/x\le p_*$ and $M_X(D)2^{\epsilon a^2/x}\to0$. Unbounded $a/\sqrt x$ would give a subsequence contradicting (2). Otherwise $M_X(D)\to0$. Enlarge $D$ to
$$
          D'=2^{\lceil r\sqrt x\rceil},\qquad
          r=\min\{x^{1/4},(-\log M_X(D))^{1/4}\},
$$
using $-\log0=+\infty$. Eventually $D'\ge D$, $r\to\infty$ and $\log D'=o(x)$. Monotonicity gives $-\log M_X(D')\ge r^4$, contradicting (2) at $D'$. This proves (1).

The same argument works for any fixed binary invariant label of mean below one and for samples on $[X,2X)$. One can additionally prescribe any one class modulo an odd integer $b\le X^{1-\eta}$ supported on a fixed finite set of primes, with fixed $0<\eta\le1$. Use $p_*\eta$ in place of $p_*$. Indeed the inputs to (2) allow each such conditioning, and enlarging the window leaves the anchor law unchanged. The constant and the threshold for $X$ may depend on the label, $\epsilon,\eta$ and the prime set. The Subspace Theorem enters through [uniform control of the residue classes](CollatzUniformResidue.md). No numerical value of $p_*$ is asserted here.

## 2. Two finite tests with a fixed exponent

For integers $m\ge1$ set $X=2^{m^3}$ and $D=2^{m^2}$. Let $k$ be a nonnegative integer. Include the initial state as step zero and use ordinary Collatz steps.

* For the window test, sort all positive starts through $X+D-1$ that reach one by step $k$. Append sentinels 0 and $X+D$ at the two ends. For the resulting consecutive differences $g$, let $U(m,k)=\sum_g(g-D)_+$.
* For the list test, take $1\le b\le X$. At each $0\le j\le m^2$ compute
$$
       q_j=\left\lfloor \frac{4b\,3^j}{2^{\lfloor\log(3^j)\rfloor}}\right\rfloor .
$$
Use $q_j+2$ if it is a unit modulo three, otherwise $q_j+3$. Let $V(m,k)$ count anchors $b$ where none of the $1+m^2$ probes has reached one by step $k$.

**Theorem.** For each choice $F=U$ or $F=V$ separately, the ordinary Collatz conjecture is equivalent to
$$
     \boxed{\displaystyle\forall N\ge1\quad\exists m\ge N,\ k\ge0,
                       \qquad 2^m F(m,k)<2^{m^3}.}               \tag{3}
$$

Indeed universal convergence gives a finite maximum arrival time for each of these finite samples. For the converse, the [gap identity](../formal/Collatz/Gaps.lean) counts exactly the windows missed by the deadline, giving $U(m,k)/X\ge M_X(D)$. Under failure the last quantity is $2^{-o(m)}$ by (2) since $a^2/x=m$. This rules out (3).

For the list, take $L=m^3$, $J=m^2$ and radius $R=3$ in [the list estimate](CollatzPolynomialWindows.md), equation (13). Every probe is among the positive entries. The fraction missing even the entire thickened list without a deadline is $2^{-o(J^2/L)}=2^{-o(m)}$. Thus $V(m,k)/X$ is at least that large for every $k$. This rules out (3) as well.

Both arguments work with $\lceil cm\rceil$ in place of $m$ in the multiplier $2^m$, for every fixed $c>0$. Even restricting $k$ to a proposed explicit budget would give a sufficient test. The necessity argument above uses a freely chosen finite budget.

## 3. What the stronger conclusion uses

The [formal quadratic estimate](CollatzQuadratic.md) has one positive constant in the exponent. Its integer test asks for $2^{am}$ in place of $2^m$ at arbitrarily large values of the coefficient $a$, using an odd-input budget. The paper proof permits a fixed coefficient. An existential odd-input budget and an existential ordinary deadline give the same possible tests up to enlargement of the budget on each finite sample.

The improvement comes from retaining several distinct pairs of states and odd counts. For a fixed number of pairs, the [conditional chance of joint failure](CollatzPolynomialWindows.md) stays positive. The [covariance estimate](CollatzCollective.md) lets one fresh binary digit influence many paths. Repeating the construction on unresolved groups reduces the cost per bit to at most $Cw^2/k$ for at most $2k$ survivors, with fixed small width ratio $w$ and any fixed $k$. Only after taking the large-sample limit does one send $k$ to infinity. A full merger into a single class costs a positive quadratic rate in the [moderate range](CollatzSparseMergers.md).

For the list, [a Lean proof](CollatzPowerCost.md) now gives (3) with $m^2$ replaced in the index cutoff by $\lfloor m^2/D_0\rfloor$ for all sufficiently large fixed integers $D_0$. It also gives the full cutoff with multiplier $2^{am}$ at arbitrarily large integer coefficients. These results use the exact arithmetic cost of the aligned transfer. The paper argument here still supplies the stronger combination of the full list and fixed coefficient.
