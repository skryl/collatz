# Why there are only two input columns

For the survival matrix $M_k(r,q)=W_k(r+2^kq)$, every positive high part
$q$ gives the same column. In fact that column is precisely the indicator
that the low part has all prefix slopes at least one. The zero high part
can give a different answer. Over any field the rank of the full matrix
is exactly two for $k\ge1$, by the minor in [Cuts](Cuts.md).

**Proof status.** Lean proves this through $10^{15}$ steps, for unbounded
inputs. The extension to all steps below is a paper proof that invokes a
published theorem on logarithms. The matrix includes $n=0$ and $n=1$.
Nothing here proves that all positive starts greater than one descend.

## Reduction to a gap

At the first slope deficit $t$ of a live path, put $s=s_t$ and
$D=2^t-3^s>0$. By [the error estimate](Cuts.md), $3Dn\le s3^s$.
For $q>0$ we have $n\ge 2^k\ge 2^t>3^s$. Thus $s\le 3D$ would be
impossible. It suffices to show $s\le D$ for every $s\le t$ with $D>0$.

## A short certificate for a long interval

Suppose $b,Q$ are positive and the integers $P,Q$ satisfy

$$
1\le\frac{3^P}{2^Q}\le 1+\frac1{3b}.
$$

If $0\le i\le b$ then $(1+1/(3b))^i\le 3/2$. For instance,
$(3b-i)(1+1/(3b))^i\le 3b$ by induction. For $t\le b$ and $3^s<2^t$
we get $sQ<Pt$. If we also had $2^t/3^s\le 1+1/(3Q)$ then

$$
3\le 3^{Pt-sQ}=
\left(\frac{3^P}{2^Q}\right)^t
\left(\frac{2^t}{3^s}\right)^Q\le 9/4,
$$

a contradiction. Therefore $3^s<3QD$ and $2^t<(3Q+1)D$.
In particular $D>t$ whenever $(3Q+1)t<2^t$. This last inequality
persists by induction once true at a positive $t$.

[Power.lean](../Collatz/Power.lean) and [Gap.lean](../Collatz/Gap.lean)
check the following two rows. In each row the last column is a sufficient
starting value for the induction.

| $b$ | $P$ | $Q$ | first $t$ used |
| ---: | ---: | ---: | ---: |
| 64 | 53 | 84 | 12 |
| $10^{15}$ | 6,234,549,927,241,963 | 9,881,527,843,552,324 | 64 |

The remaining $t<12$ require just 78 pairs. For the large row, 53 binary
powering rounds enclose $3^P$ between two integers times a common power
of two. Each square and multiplication is followed by rounding down the
lower endpoint and rounding up the upper one. The exponent stays symbolic.
The two mantissas suffice to check the inequalities by integer comparison.
The Lean proof uses kernel reduction and does not trust floating point.

A further consequence, `small_exception`, is that for $k\le10^{15}$ any
live start failing the prefix slope test satisfies $n<kQ$ with $Q$ from
the last row. Even where the high quotient has become zero, starts at
least this large are still governed by the slope test.

## The unbounded range, on paper

Use the explicit linear forms bound in A. Baker and G. Wüstholz,
[*Logarithmic forms and group varieties*](https://doi.org/10.1515/crll.1993.442.19),
J. reine angew. Math. **442** (1993), 19–62.
For $t\ge10^{15}$ and $1\le s\le t$ with $3^s<2^t$, the form
$\Lambda=t\log 2-s\log 3$ is positive. Here and below logs are natural.
The two-logarithm, rational case gives the deliberately weakened estimate

$$
\log\Lambda > -10^{12}\log(2t).
$$

Indeed the degree is one, the modified heights are $1,\log 3$, and
$2t$ bounds the coefficient size. The factor
$18\cdot 3!\cdot 2^3\cdot 32^4 \log(4)\log(3)$ is less than
$2\cdot10^9$. If $s=0$, $D=2^t-1$ suffices directly.

Since $1-e^{-x}\ge x/(1+x)$ for $x\ge0$, we have

$$
D=2^t (1-e^{-\Lambda})> 2^{t-1} (2t)^{-10^{12}}> t.
$$

For the final inequality it suffices that
$t\log 2>(10^{12}+1)\log(2t)$. This holds at $10^{15}$
using $\log 2>1/2$ and $\log(2\cdot10^{15})<36$, and the difference
is increasing thereafter. This finishes the gap argument.
