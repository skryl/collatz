# How long can an integer follow a few repeating patterns?

Write $x_j=T^j(x)$ for the shortcut Collatz trajectory and
$b_j=x_j\bmod 2$. All logarithms here are to base two.

**Theorem.** Fix $m$. Suppose the first $N$ parity bits split into
at most $m$ nonempty consecutive blocks. On each block they are
the beginning of an infinite repetition of some finite pattern.
The pattern and its length can differ from block to block. Let
$P$ be the sum of the pattern lengths. If the trajectory never
repeats a state, then
$$
           N\le \log(x+1)+mP\log 3+o_m(N).                     \tag{1}
$$
The error is uniform in the positive integer $x$, the patterns
and the cuts. The same conclusion holds whenever no starting
state of a block returns after its pattern length.

In particular, if $m$ is fixed and $P=o(N)$, following these
patterns takes at least $N-o(N)$ input bits. This scale is sharp
even for one block. The integer $2^N-1$ gives $N$ odd steps.
For a single prescribed pattern a congruence suffices. The point
of (1) is that the patterns can change at unknown positions.

**On a single escape.** Every escaping orbit has more than a
constant multiple of $\log N$ changes of parity by time $N$,
for *every* constant once $N$ is large enough. More generally,
for each fixed length $p$, the number of mismatches $b_j\ne b_{j+p}$
through time $N$ divided by $\log N$ tends to infinity. Both the
number of even inputs and the number of odd inputs therefore
grow faster than $\log N$.

This is a necessary condition. A persistent sequence of many
short runs is still possible. The proof uses the Subspace Theorem
in a **fixed** dimension. The result does not give an estimate
uniform in the number of blocks.

**Proof status.** This is a paper argument.
[Defects.lean](../Collatz/Defects.lean) verifies the arithmetic of
the cuts, the change of reference, the integer return test and the
summation of the two basis weights. The linear algebra and Subspace
Theorem argument are outside Lean.
[The check script](../checks/defects.py) tests the finite identities.

## 1. Integer errors at arbitrary positions

Let $b_0,\ldots,b_{N-1}$ be any binary word and
$s_j=\sum_{i<j} b_i$. Take nonzero integers $y_0,\ldots,y_N$ of
either sign. Set
$$
                     e_j=2y_{j+1}-3^{b_j}y_j .
$$
Here $y$ need not itself be a Collatz orbit. For an integer $a\ne0$
put $a_* = |a|/3^{v_3(a)}$, its positive part coprime to three.

**Sparse error estimate.** Fix $h,C$ and $\epsilon>0$. Suppose at
most $h$ of the $e_j$ are nonzero and $|y_0|,|e_j|\le 2^{CN}$.
For all sufficiently large $N$ in terms of $h,C,\epsilon$ we have
$$
                 (y_0)_*\prod_{e_j\ne0}(e_j)_*
                              \ \ge\ 2^{(1-\epsilon)N}.          \tag{2}
$$

With ordinary absolute values in place of $a_*$ the bound holds
without any size hypothesis, since a violation already implies
$|y_0|,|e_j|\le 2^N$.
Put $S=s_N$. Write $a_1<\cdots<a_l$ for the nonzero error dates,
$l\le h$, and set
$$
 \begin{aligned}
 U_0&=3^S y_0,& t_0&=0,\\
 U_i&=2^{a_i}3^{S-s_{a_i+1}}e_{a_i},& t_i&=a_i\quad(1\le i\le l),\\
 U_{l+1}&=2^N y_N,& t_{l+1}&=N .
 \end{aligned}                                                  \tag{3}
$$
At every cut $0\le k\le N$ we have
$$
        U_0+\sum_{a_i<k}U_i=2^k 3^{S-s_k}y_k\ne0 .              \tag{4}
$$
In particular $U_{l+1}=\sum_{i=0}^l U_i$. This follows by
telescoping the definition of $e_j$, see
[`charges_eq`](../Collatz/Defects.lean).
Every prefix of $U_0,\ldots,U_l$ has nonzero sum. The first two
time labels may both equal zero.

## 2. Changing the basis between places

Suppose infinitely many instances fail (2), with $N$ increasing.
Pass to one value of $l$. Among rational linear subspaces of
$\mathbb Q^{l+1}$ containing infinitely many of the points
$(U_0,\ldots,U_l)$ choose one $V$ of smallest dimension $d$.
Keep just those points. Write $L_i$ for the $i$th coordinate
restricted to $V$, and $L_{l+1}=\sum_{i=0}^l L_i$. The forms span
$V^*$ and no initial sum $\sum_{i<j} L_i$, $1\le j\le l+1$,
vanishes identically on $V$, by (4).

Take a basis $B$ of forms by scanning from left to right and
keeping each form independent of the preceding ones. The final
sum form is never needed. Take a second basis $B'$ by scanning
in reverse order, starting with that sum form. At each cut
between $j-1$ and $j$, the two spaces
$$
 \operatorname{span}\{L_i:i<j\},\qquad
 \operatorname{span}\{L_i:i\ge j\}
$$
contain the same nonzero form $\sum_{i<j}L_i$. For the second space
use the total minus the remaining coordinates. The two dimensions
therefore sum to at least $d+1$. The first dimension counts $B$
strictly before $j$ and the second counts $B'$ from $j$ onward.
Thus $B$ has at least one more member than $B'$ before *every*
cut. Multiplying by $t_j-t_{j-1}$ and summing gives
$$
                  \sum_{i\in B'}t_i-\sum_{i\in B}t_i\ge N .     \tag{5}
$$
This last implication is [`basis_times`](../Collatz/Defects.lean).
Possible linear dependencies among the coordinates do not cost
any of the $N$ bits in (5).

Use the basis $B$ at infinity and at three, and $B'$ at two.
Writing $c_0=y_0$ and $c_i=e_{a_i}$ for the original coefficients,
the product of the absolute values is at most
$$
 \begin{aligned}
  \prod_{i\in B} |U_i|\,|U_i|_3 \prod_{i\in B'}|U_i|_2
      &\le 2^{\sum_B t_i-\sum_{B'}t_i}\prod_{i\in B}(c_i)_*\\
      &\le 2^{-N}\prod_{i=0}^{l}(c_i)_*
       <2^{-\epsilon N}.                                       \tag{6}
 \end{aligned}
$$
The $\infty$ and $3$ factors cancel the powers of three exactly.
Each member of $B'$ has the needed power of two, including the
total by (4).

Use the $B$ coordinates as integer coordinates on $V$. The other
basis consists of fixed rational forms in those coordinates.
Their input vector has norm at most $2^{O_{C,h}(N)}$ by (3).
Dividing out a common integer factor does not increase (6), by
the product formula. For $d=1$ a fixed nonzero rational form at
each place gives a product bounded away from zero on nonzero
integers. For $d\ge2$ the
[Subspace Theorem in the same form as before](Overrun.md#2-which-frequencies-can-evade-the-swaps)
forces the points into finitely many proper subspaces, since the
product is smaller than a fixed negative power of the norm.
This contradicts minimality of $d$. This proves (2) in the
bounded-height case.

The growth bound matters in the version with factors of three
removed. For example take all $b_j=0$, $y_0=3^{2^N}$, $e_0=-1$
and subsequent errors zero. The integers
$y_j=(3^{2^N}-1)/2^j$ for $1\le j\le N$ are positive, since
successive squaring gives $3^{2^N}\equiv1\bmod 2^N$.
The left side of (2) would be one without the growth restriction.

## 3. A rational reference for each pattern

Let a pattern $w$ have length $d\ge1$, $a$ ones and offset $B(w)$
as in the [word equation](Words.md). Its affine composition
$x\mapsto(3^a x+B(w))/2^d$ has the unique rational fixed point
$$
                     c(w)=\frac{B(w)}{2^d-3^a}.
$$
The denominator is odd and nonzero. Advancing by the first bit,
using $F_b(x)=(3^b x+b)/2$, takes $c(w)$ to the fixed point of
the cyclically rotated pattern. This follows by composing the
remaining bits and then the first. The offsets of all rotations
are between $0$ and $3^d-2^d$, by maximizing the offset recursion
at the all-ones word.

For the given blocks take $D$ to be the product of
$|2^d-3^a|$ over their patterns. It is enough to use one copy of
each distinct pair $(d,a)$. We have $D\le3^P$, and all reference
numerators $z=Dc(w)$, including every rotation, are integers
satisfying $|z|\le 3^P$. At every time use the reference for the
current block in its current rotation. At the terminal time use
the continuation of the final reference. Write
$$
                         y_j=D x_j-z_j .
$$

Within any block, $2z_{j+1}=3^{b_j}z_j+D b_j$. Consequently
$2y_{j+1}=3^{b_j}y_j$. If $y$ is zero anywhere on the block,
the same equality gives zero at the block's start. An integer
equal to this reference must return in $d$ steps. Indeed its
parity is the prescribed bit by reducing the reference recurrence
modulo two, since $D$ is odd. Induction follows the periodic
reference all the way around, even if the given block is shorter
than $d$. This is [`reference_return`](../Collatz/Defects.lean).

Thus every $y_j$ is nonzero under the hypothesis of (1).
At a switch at time $k$ the only error is
$e_{k-1}=2(z'_k-z_k)$, with $z'_k$ the numerator continuing
the old reference. See [`reference_defect`](../Collatz/Defects.lean).
There are at most $m-1$ such errors and
$$
                  |y_0|\le 3^P(x+1),\qquad |e_{k-1}|\le4\cdot3^P .
$$
The ordinary absolute value version of (2) now gives
$$
 (1-\epsilon)N\le\log(x+1)+mP\log3+2(m-1),
$$
which proves (1). In fact $P$ here may count only one pattern
length for each distinct $(d,a)$, by the choice of $D$.

## 4. Parity changes on an escaping trajectory

There is a particularly simple reference choice for constant
runs. The fixed points for bits zero and one are $0$ and $-1$.
Divide the resulting positive differences by two and write
$$
               u_j=(x_j+b_j)/2=\lceil x_j/2\rceil .
$$
These are positive integers and
$$
                2u_{j+1}-3^{b_j}u_j=b_{j+1}-b_j .               \tag{7}
$$
See [`rounded_defect`](../Collatz/Defects.lean).
Therefore on a segment with at most $h$ switches, (2) gives
$\log u_0\ge N-o_h(N)$ even without the nonreturn hypothesis.
The sharper bound $\log (u_0)_*\ge N-o_{h,C}(N)$ holds
when $u_0\le2^{CN}$.

For the mismatch claim fix a positive shift $p$ and look on
$[n,2n)$ at the indices $j$ where $b_{j+p}\ne b_j$. If at most
$h$ mismatches occur, split the $n$ bits at each offending
$j+p$ strictly inside the interval. Each resulting block is a
prefix of a sequence of period $p$, padding a short block if
needed. There are at most $h+1$ blocks. On an escape no state can
return. Thus (1) yields
$$
                     n\le\log(x_n+1)+o_{h,p}(n).
$$
This fails for large $n$, since
$$
       x_n+1\le(3/2)^n(x_0+1),\qquad \log(3/2)<1 .
$$
The number of mismatches on $[n,2n)$ therefore tends to
infinity. Summing over dyadic intervals gives the claimed
superlogarithmic bound. This argument also works for every
fixed finite collection of allowed pattern lengths.

## 5. Where the proof stops

A short proof for a fixed number of changes does not extrapolate
to a number proportional to the input length. In (6), increasing
the number of coordinates changes both the dimension and the
possible subspaces. For example the shortcut cycle $1,2$ has
$u_j=1$ throughout and every single step has a unit error in (7).
An unrestricted version of (2) would already be false here.
The open question for escape is whether enough cancellation is
possible while the rounded heights tend to infinity.
