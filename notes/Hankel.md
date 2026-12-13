# When low Hankel rank forces a return

Consider the shortcut Collatz trajectory $x_j=T^j(x_0)$ of a positive
integer. Let $a_j$ count the odd inputs in the first $j$ steps and set

$$
           Y_j=3^{j-a_j},\qquad W_j=x_jY_j .
$$

The sequence $Y$ starts at one and triples at even inputs. It
stays constant at odd inputs. The Hankel matrix below records how
the same sequence looks after different shifts in time.

**Return criterion.** Suppose for some $r\ge1$ and $N\ge r$ there
are rational coefficients $c_0,\ldots,c_r$ with $c_0c_r\ne0$ such
that

$$
        \sum_{i=0}^r c_i Y_{j+i}=0\qquad(0\le j\le N-r).           \tag{1}
$$

If

$$
                N\ge r(r+1)/2,\qquad 2^N>10^r x_0,               \tag{2}
$$

then $x_0$ returns to itself in at most $2^{r-1}$ steps.

**Rank consequence.** If the orbit escapes, the rectangular matrix

$$
  H_{N,R}=(Y_{j+i})_{0\le j\le N-R,\ 0\le i\le R}
$$

has full column rank over $\mathbb Q$ whenever

$$
        N-R\ge R(R+1)/2,\qquad 2^N>10^R x_0 .                    \tag{3}
$$

Thus one growing family of matrices with about $\sqrt{2N}$ columns
separates escape from eventual periodicity. For an eventually periodic
orbit the ranks are bounded, since after the transient a shift by one
period multiplies $Y$ by one fixed power of three.

For an example, the cycle $1,2$ has $Y=1,1,3,3,9,9,\ldots$
and the relation $Y_{j+2}=3Y_j$. For the start 3 the same relation
holds after reaching 1, following five shortcut steps. Its short
initial segment uses different parities.

**Proof status.** The linear algebra is on paper.
[Hankel.lean](../Collatz/Hankel.lean) checks the arithmetic that
makes an infinite prediction agree with the integer trajectory, and
that the predicted scaling of $Y$ implies an actual return.
[The finite tests](../checks/hankel.py) use exact arithmetic.
The criterion gives a necessary condition on an escaping orbit.
A proof that every orbit eventually violates (3)'s full rank
conclusion would rule out escape.

## 1. Extending the two allowed ratios

Use (1) to generate a rational sequence $f$ indefinitely from
$Y_0,\ldots,Y_{r-1}$. It agrees with $Y$ through $N$. Write
$U_j=(f_j,\ldots,f_{j+r-1})$ and let $A$ be its transition matrix.
The two end coefficients ensure that $A$ is invertible.

The quadratic expression

$$
              (f_{j+1}-f_j)(f_{j+1}-3f_j)                       \tag{4}
$$

is a linear functional of the symmetric matrix $U_jU_j^\top$,
also for $r=1$ by using the transition. These matrices evolve by
$V\mapsto A V A^\top$ on a space of dimension $r(r+1)/2$.
Cayley–Hamilton gives a linear recurrence of at most that order
for (4). Its first $N$ values are zero, so every value is zero.
This use of the symmetric square is the tensor step in the argument.

It follows successively that $f_j>0$ and $f_{j+1}/f_j\in\{1,3\}$
forever. Up to scalar multiplication the state $U_j$ is determined
by $r-1$ binary choices. Two of the first $2^{r-1}+1$ states agree
up to scale. Applying the inverse transition to both proves that
for some $1\le P\le2^{r-1}$ and $0\le e\le P$,

$$
                         f_{j+P}=3^e f_j \quad(j\ge0).            \tag{5}
$$

This establishes a periodic pattern of ratios. One must still check
whether the initial integer follows that pattern beyond the data.

## 2. A monic recurrence with small coefficients

Use $S$ for the forward shift and let $C$ be the monic polynomial
of least degree with $C(S)f=0$. Its degree $d$ satisfies $1\le d\le r$.
By division with remainder it divides every annihilator, in particular
$X^P-3^e$ by (5). Gauss's lemma makes $C$ an integer polynomial.
All its roots have modulus at most three, so expanding its product
of linear factors gives

$$
                           \sum_i |C_i|\,2^i\le5^d .              \tag{6}
$$

The original relation may have very large coefficients. Replacing
it by $C$ after proving (5) gives the uniform size bound.

## 3. Why the actual heights must follow

The two possible steps both give the exact identity

$$
                      4 W_{j+1}=6W_j+3Y_j-Y_{j+1}.               \tag{7}
$$

Also $W_{j+1}\le 2W_j$ since $x_j\ge1$. Hence
$|C(S)W_0|\le5^d x_0<2^{N-d}$ by (2) and (6).
For $j<N-d$, $C(S)Y_j=C(S)Y_{j+1}=0$ on the known data.
Applying $C(S)$ to (7) shows

$$
              2^{N-d}C(S)W_{N-d}=3^{N-d}C(S)W_0 .
$$

These are integers. Coprimality forces $2^{N-d}\mid C(S)W_0$,
whence $C(S)W_0=0$. This is the point where the positive integer
input is used.

Now suppose $Y$ agrees with $f$ through $j+d$ and $C(S)W_j=0$.
By (7), $4\mid C(S)Y_{j+1}$. Since $C$ is monic and annihilates
$f$, this last row is precisely $Y_{j+d+1}-f_{j+d+1}$.
Both sequences can only stay fixed or triple at the next step,
so a mismatch would give $\pm2Y_{j+d}$, which is not divisible by
four since $Y_{j+d}$ is odd. The next terms agree. Equation (7)
then gives $C(S)W_{j+1}=0$. Induction starts at $j=0$ and proves
agreement for all times.

The ratios in (5) now show that $x_0$ and $x_P$ have the same
entire future parity sequence. By the [input bijection](../Collatz/Boundary.lean)
these integers agree modulo every power of two, so $x_P=x_0$.
See [`row_start`, `row_predict` and `recurrence_returns`](../Collatz/Hankel.lean).

## 4. Removing leading and trailing zeros

If the columns of $H_{N,R}$ are dependent, take a relation with first
and last nonzero positions $l,h$. Then $h>l$ since $Y$ never vanishes.
Apply the criterion to the start $x_l$ with order $r=h-l$, dividing
the sequence by $Y_l$ and using $N'=N-R+r$ steps. We have
$x_l\le2^l x_0$ and $l\le R-r$, so

$$
 2^{N'}>10^R x_0/2^{R-r}\ge10^r x_l .
$$

The other condition of (2) follows from (3). Thus $x_l$ returns
to itself, which precludes escape. This proves the rank consequence.

## 5. A formal variable

The argument in section 1 works over $\mathbb Q(Z)$ for the
sequence $Z^{a_j}$ with step ratios $1,Z$. In particular if that
sequence satisfies (1) on the known segment with nonzero end
coefficients over this field, the resulting infinite ratio pattern
is periodic with some period $P$ and $s$ ones per period.
Substituting $Z=1/3$ into the **monomials** of the extension and
multiplying by $3^j$ gives a sequence $f$ of the form used in
sections 2 and 3. Its Hankel rank is at most $r$, because every
minor of order $r+1$ vanishes identically before the substitution.
There are no poles in these monomials. Equivalently one can clear
denominators in the relation and divide out the greatest common
polynomial factor of its coefficients before specializing.
The specialized coefficients cannot then vanish simultaneously.
Consequently (2) again forces a return of the actual orbit.

There is more information available before specializing. Write
$\sigma=s/P=a/q$ in lowest terms. The extension

$$
                         F_j=Z^{q a_j-a j}
$$

is periodic and has a recurrence of order at most $r$ over
$\mathbb Q(Z)$ by substituting $Z^q$ and multiplying by a geometric
factor. Its monic minimal polynomial divides $X^P-1$, so its
coefficients are constants in $\mathbb Q$. Indeed they are
algebraic over $\mathbb Q$, and every nonconstant rational
function of an indeterminate is transcendental over $\mathbb Q$.

Every term of $F$ therefore lies in the **rational** span of its
first $r$ terms. Distinct Laurent monomials are linearly independent
over $\mathbb Q$. Hence each value $a_j-\sigma j$ already occurs
among the first $r$ positions. In particular $q\le r$, because
the exponents $q a_j-a j$ cover all residue classes modulo $q$.
This gives a bound on all the normalized slopes of the cycle even
if its period is much greater than the observed segment.
