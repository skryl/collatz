# Lifts, disintegration and adjacent differences

This note follows [Count spectra](CollatzCountSpectra.md).
In the Lean namespace `Collatz.Mode` represent an additive frequency $s$
by $e(-s)$, where $e(s)=\exp(2\pi i s)$. Thus
$$
 F_{n,p,t}(x)= 2^{-n}\sum_{a=0}^{2^n-1}
    \mathbf1_{\{Q_n(a)=p\}}\,\overline{t}^{T^n(a)} x^a .
$$
Here $T$ is the shortcut map continuing through 1 and $Q_n$ counts
odd departures. All frequency variables have norm one. The finset
$\mathrm{grid}(n,w)$ contains the $x$ with $x^{2^n}=w$.
Choosing a complex-logarithm root and multiplying by all powers of a
primitive $2^n$-th root enumerates this set exactly once.

## 1. The two cut equations

Put $n=i+j$, $w=x^{2^i}$ and assume $w^{2^j}=t^{3^p}$. For
$0\le q\le p$ set $u=t^{3^{p-q}}$. Then
$w^{2^j}=u^{3^q}$. Choose nonnegative integers $a,b$ satisfying
$3^qa=1+2^jb$ by invertibility modulo $2^j$, including $j=0$.
The equations
$$
          v^{3^q}=w,\qquad v^{2^j}=u
$$
have solution $v=w^a/u^b$, as is seen by raising to either power.
Conversely the two equations force this formula. In particular $v$
is determined before choosing any lift of $w$. These are (2), proved by
`compatible` and `cut_id` in [ModeLift](../formal/Collatz/ModeLift.lean)
and [ModeSplit](../formal/Collatz/ModeSplit.lean).

## 2. An arbitrary cut

Take a prefix $0\le a<2^i$ of count $q$ and write each full input
as $a+2^i z$ with $0\le z<2^j$. Its state after $i$ steps is
$y=T^i(a)+3^q z$. The remaining count must be $p-q$, so only
$q\le i$, $q\le p$, $p-q\le j$ are feasible. The product of the
two phase weights for the prefix and the remaining steps is precisely
the full phase weight because
$$
       \overline v^{T^i(a)}v^y=(v^{3^q})^z=x^{2^i z}.
$$
The second weight, including its count indicator, is $2^j$-periodic
in $y$. Indeed increasing $y$ by $2^j$ preserves its count and
increases the endpoint by $3^{p-q}$ on the support. The twist cancels
by $v^{2^j}=t^{3^{p-q}}$. Thus we may sum over $y$ modulo $2^j$
by the odd affine permutation, giving (3), `split` in ModeSplit.
Both end cuts are allowed.

## 3. The squared mass

Select any subset $A$ of the feasible counts. Set $v_q=v$ from §1,
$C_q=F_{j,p-q,t}(v_q)$, and let
$$
 f(a)=\mathbf1_{\{q\in A\}}\overline{v_q}^{T^i(a)} C_q,
                      \qquad q=Q_i(a).
$$
The sum in (3) restricted to $A$ is the normalized transform of $f$
on the grid of $w$. Multiplication of $f(a)$ by the $a$-th power
of a base root reduces this transform to the ordinary one without
changing pointwise norms. By Parseval its squared mass is
$$
               2^{-i}\sum_{q\in A}\binom iq |C_q|^2.
$$
The binomial count follows by induction, since $2a$ starts
an even branch through $a$, whereas $2a+1$ starts an odd one through
$3a+2$, a permutation modulo the remaining period. This proves (4)
in [ModeMass](../formal/Collatz/ModeMass.lean) and
`restricted_grid` in [ModeGrid](../formal/Collatz/ModeGrid.lean).
Taking single counts and summing verifies that the original
twisted measure has total mass one (`prob`).

## 4. High lifts

Use the larger high-frequency set $|1-x|\ge1/2$. Indeed
$|1-e(-s)|=2\sin(\pi\|s\|)$ exceeds $1/2$ when
$\|s\|>1/10$, since $2\sin(\pi/10)=(\sqrt5-1)/2$.
The elementary change of cutoff is a paper observation.
The formula for $f$ also gives $f(2^i)w=f(0)$. Thus the transform
of $f(a+1)-f(a)$, multiplied by $x$, equals the original transform
multiplied by $1-x$, with the last edge included. Parseval bounds
the squared mass on the high set by four times the normalized squared
difference. Edges with equal counts and endpoints have zero difference.
For every other edge bound the square by twice the sum of the two
squared norms. Define $d_i(q)$ by counting the endpoints of such
edges of count $q$ with multiplicity and dividing by $2^i$. The bound
is therefore $8\sum_{q\in A}d_i(q)|C_q|^2$. The sum of the weights
is twice the survival probability for the fair pair with initial
charges equal and initial difference one, hence $O(i^{-1/2})$.
This is (5), `restricted_high` and `loss_limit` in
[ModeDiff](../formal/Collatz/ModeDiff.lean).
