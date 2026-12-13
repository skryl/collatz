# Bounded high moments on the binary and ternary wires

This note proves a bound uniform in the number of digits for two laws
arising from independent parity bits. Its application is the
[exact limiting rank exponent](Rate.md) for a range of times beyond the
last free input bit.

The proof is finite. The analytic estimates and Fourier identities are
on paper. [Projection.lean](../Collatz/Projection.lean) checks the
projection inequality after clearing denominators.
[Decay.lean](../Collatz/Decay.lean) checks the numerical induction from
the stated recurrence. The small ternary estimates have an
[integer certificate](../checks/high_moments.py). A nonnumerical version
at unspecified moment order appears in section 7.

## 1. Two laws, one estimate

Fix $6309/10000\le p\le6310/10000$. This includes $\log_3 2$.
Choose either row of the following table. Different steps use independent
copies of the indicated pair.

| Base $B$ | Multiplier $a$ | Increment $w$ | Numerator bit $v$ |
| ---: | ---: | --- | --- |
| 2 | 3 | Bernoulli$(p)$ | $w$ |
| 3 | 2 | $\Pr(w=j)=p(1-p)^{j-1}$ for $j\ge1$ | 1 |

Write $S_i=w_1+\cdots+w_i$. For $n$ digits put

$$
 X_n=\sum_{i=1}^n B^{i-1}v_i a^{-S_i},\qquad
 F_n(h)=\mathbb E\,e(hX_n/B^n),\qquad e(t)=\exp(2\pi i t).
$$

The sum for $X_n$ is taken with modular inverses. When evaluating it
at higher precision, use inverses at that precision. In base 2 it is
the negative of the decoded input. In base 3 it is the series of
successive gaps to ones in the reversed bit string. These are exactly
the two projections in [MixedMoments, section 2](MixedMoments.md).

Use **counting measure** in frequency. For even $q=2d$, set

$$
 D_n=\sum_{B\nmid h\bmod B^n}|F_n(h)|^q,\qquad
 A_n=\sum_{h\bmod B^n}|F_n(h)|^q=1+\sum_{j=1}^n D_j .
$$

The last equality follows by reducing frequencies divisible by $B$.
Call $D_n$ the primitive moment. Put $A_0=1$.

**Theorem.** For both laws, at every $q\ge256$ and every $n\ge1$,

$$
 D_n\le 2^{-22} n^{-7},\qquad A_n<1+2^{-21}. \tag{1}
$$

It suffices to work at $q=256$, since $|F_n|\le1$. For example, if
$Y$ is any sum of 256 independent copies with arbitrary unit
coefficients, Fourier inversion and Hölder give, for every residue $z$,

$$
 \left|B^n\Pr(Y=z)-1\right|<2^{-21}.
$$

The copies can even use different parameters in the stated interval for
the same base. This conclusion follows by summing (1) over nontrivial
frequencies for each copy before applying Hölder.

### Method and relation to prior work

See [Weaver and Wren, paper 110](https://rstation.ai/problems/collatz/papers/110/v1)
for certified finite block moments in the stopped-word argument and
[paper 93](https://rstation.ai/problems/collatz/papers/93/v1) for
the two-prime projection. The target in (1) is a summable primitive
moment over all depths at one fixed order.

The conditional collision and projection method is adapted from
[Modulation](https://github.com/skryl/collatz/blob/6f250a458fba31f78de1d3bdb733f16055850c3a/notes/CollatzModulation.md)
and [Simultaneous projections](https://github.com/skryl/collatz/blob/6f250a458fba31f78de1d3bdb733f16055850c3a/notes/CollatzProjection.md).
We use just one projection. Keeping a full half of the copies in its
weight makes the average of a **squared** Fourier amplitude enter to a
large power. To bound that average we inspect a few low digits of the
frequency and use the remaining digits for an exact collision test.
This lets the depth of the final block grow with $n$.

## 2. A single projection

Let $n=l+m$ with $l\ge0$, $m\ge1$. For $1\le J\le l$ define

$$
 Q_{m,J}=\sum_{B\nmid h\bmod B^m}
     \left(\mathbb E_{S_J}|F_m(h a^{-S_J})|^2\right)^d.
$$

We claim

$$
 D_n\le D_m A_l,\qquad
 D_n\le 2Q_{m,J} A_{l-J} + D_m(A_l-A_{l-J}). \tag{2}
$$

The first inequality also applies at $l=0$. The second uses the
independent increments of $S$ in the last $J$ steps of the prefix.

Split $X_n=X_l+B^la^{-S_l}X'_m$ with an independent suffix. Expand
$|F_n(h)|^{2d}$ with $d$ positive and $d$ negative copies of the prefix.
For each unit $h_0$ modulo $B^m$, sum over its lifts
$h=h_0+j B^m$, $0\le j<B^l$. Each suffix transform is unchanged
under these lifts. The prefix characters sum to zero unless the two
groups have equal sums modulo $B^l$, in which case we gain $B^l$
times a phase of modulus one.

Take absolute values after the lift sum. The product of the magnitudes
from the two groups is at most the mean of their squares. The two
terms have the same expectation by symmetry. For $d$ exponents put

$$
 W(c_1,\ldots,c_d)=\sum_{B\nmid h\bmod B^m}
          \prod_{i=1}^d|F_m(h a^{-c_i})|^2\le D_m
$$

by Hölder, since each unit multiplier permutes the frequencies.
With $t$ modulo $B^l$ let $E_t$ be the event that the first group
sums to $t$ modulo $B^l$, and put

$$
 g(t)=B^l\Pr(E_t),\qquad
 f(t)=B^l\mathbb E[\mathbf1_{E_t}W(S_l^{(1)},\ldots,S_l^{(d)})].
$$

Here and in the rest of this section inner products on **residues**
use uniform probability. The lift argument gives
$D_n\le\langle f,g\rangle$. We have $0\le f\le D_m g$ and
$\|g\|_2^2=A_l$ by Parseval, proving the first part of (2).

Let $P$ average over residues with a common reduction modulo $B^{l-J}$.
Then $\|Pg\|_2^2=A_{l-J}$ and

$$
 0\le Pf\le Q_{m,J}\,Pg.
$$

Indeed the reduced event is determined by the first $l-J$ steps in
each copy. Given those steps, the exponents in $W$ have independent
fresh increments of law $S_J$. The expectation of the product factors
for each $h$. Hölder over $h$ removes the $d$ fixed initial rotations
and gives precisely the bound $Q_{m,J}$.

For a fiber of this projection let $z$ be the mean of $g$ there.
At each point put $x=f(t)$, $y=g(t)$, $D=D_m$. From $0\le x\le Dy$
we obtain

$$
 xy\le 2xz+D(y-z)^2.
$$

For $y\le z$ this is immediate. If $y>z$, put $u=y-z$.
When $x\le Du$, use $xu\le Du^2$. Otherwise
$xu\le D(y-z+z)u\le Du^2+xz$. Averaging on each fiber and then
globally proves the second part of (2). This is
`projection_fiber` in Lean. [The exact tests](../checks/rotations.py)
check both projections directly on small cyclic groups.

## 3. Low digits after an independent rotation

We need a bound for $1\le s$ with $B^s\le\sqrt J$. Uniformly in
units $r$ modulo $B^s$ and integers $c$, we have

$$
 \mathbb E_{S_J}|F_s(r a^{-c-S_J})|^2
 \le C_B B^{-3s/5},\qquad C_2=8,\quad C_3=5/2. \tag{3}
$$

**The rotation.** Let $o$ be the order of $a$ modulo $B^s$. For
$B=2$ it is at least $2^s/4$, and for $B=3$ it is $2\cdot3^{s-1}$.
For example $3^2-1=8$, and each further squaring raises the
2-adic valuation of the difference from one by exactly one.
Similarly $2^2-1=3$ and cubing raises the 3-adic valuation by one.
The small moduli follow by inspection. These computations give the
orders since the unit groups have sizes $2^{s-1}$ and $2\cdot3^{s-1}$.

For either increment, with $\|t\|$ distance to the nearest integer,

$$
 |\mathbb E e(tw)|\le \exp(-3\|t\|^2/2).
$$

In base 2 its squared modulus is
$1-4p(1-p)\sin^2(\pi t)$. Use $16p(1-p)>3$.
In base 3 the squared modulus is
$[1+4(1-p)\sin^2(\pi t)/p^2]^{-1}$. Here $16(1-p)/p^2\ge12$,
and $\log(1+12x)\ge3x$ for $0\le x\le1/4$.
Both use $|\sin(\pi t)|\ge2\|t\|$.

Fourier inversion modulo $o$ therefore gives

$$
 \max_b\Pr(S_J\equiv b\bmod o)
 \le \frac1o\left(1+\frac{2}{\exp(3J/(2o^2))-1}\right).
$$

We bounded a sum of Gaussian terms by the geometric sum, using
$j^2\ge j$ for positive integers $j$. This is at most $8/B^s$ in
base 2 since $o\le B^s$. In base 3 it is at most $2/B^s$, since
$J/o^2\ge9/4$. Distinct powers in a period give distinct units.

**Collision of two copies.** Write $\mu_s$ for the law of $X_s$ and
$C(s)=\sum_x\mu_s(x)^2$. We have

$$
 C(s)\le B^{-3s/5}\quad (B=2),\qquad
 C(s)\le (5/4) B^{-3s/5}\quad (B=3). \tag{4}
$$

In base 2 the map from bits to residues is bijective. Hence
$C(s)=(p^2+(1-p)^2)^s$ and $p^2+(1-p)^2\le5/9<2^{-3/5}$.

For base 3, $C(u+v)\le C(u)C(v)$. In fact equality modulo $3^u$
is necessary. Condition on both prefixes. For their lifts to agree
the two independent suffixes modulo $3^v$ must match after an affine
permutation by a unit and a translation. Cauchy–Schwarz bounds this
conditional probability by $C(v)$. Thus (4) follows from the six
finite estimates

$$
 3^{3j/5} C(j)\le 5/4\quad(1\le j<6),\qquad
 3^{18/5} C(6)\le1.
$$

Section 4 details the certificate. Now Parseval gives
$\sum_h|F_s(h)|^2=B^s C(s)$. Applying the atom bounds for the
rotation and then (4) proves (3).

## 4. The finite inputs

[`checks/high_moments.py`](../checks/high_moments.py) uses integer
intervals in units of $2^{-80}$. The ternary law satisfies

$$
 \mu_j(t)=p\,\mathbf1_{2t\equiv1\bmod3}
       \mu_{j-1}((2t-1)/3)+(1-p)\mu_j(2t), \tag{5}
$$

with arguments reduced at their respective precisions. This is the
split according to whether the first gap is one. At each depth start
the unknown law between zero and one and apply the monotone right
side 90 times, rounding outwards. Every iterate encloses the true
law, so it is unnecessary to assume an error estimate for the iteration.

For the six collision bounds the calculation uses $p_-=6309/10000$.
At any allowed $p$ a path of $j$ gaps has mass at most
$(6310/6309)^j$ times its mass at $p_-$. Apply this factor before
squaring and raise the final comparisons to fifth powers. This proves
the required inequalities by integer operations.

We also need the following small primitive norm at depth eight in
base 3, where $\|\cdot\|_{8,*}$ uses counting measure on the units:

$$
 \|F_8\|_{8,*}\le1/4. \tag{6}
$$

At $p_0=12619/20000$ the script checks that this norm is below $31/128$.
By Parseval its eighth power is exactly

$$
 3^8\sum_x(\mu_8^{*4}(x))^2-3^7\sum_x(\mu_7^{*4}(x))^2.
$$

Use the upper entries in the first term and the lower entries in
the second. The fourfold convolutions use ordinary integer multiplication
with space for each coefficient up to the square of the sum of all
entries at each squaring. Folding at the modulus gives cyclic convolution.

Couple two geometric gaps by using the same successive uniform draws
to decide success. They disagree with probability
$|p-p_0|/\max(p,p_0)$. Coupling eight gaps bounds the change of any
Fourier coefficient by $2\cdot8|p-p_0|/p_-$. There are 4374 primitive
frequencies, so the change in the eighth norm is at most

$$
 4374^{1/8}\frac{16}{20000p_-}<\frac1{128}.
$$

This proves (6) throughout the parameter interval.

## 5. Smoothing a long fragment with a short rotation

Take $q=256$, $n\ge 2^{64}$ and choose

$$
 J=\lfloor n/2\rfloor,\qquad m=\lfloor n^{1/7}\rfloor,\qquad
 l=n-m,\qquad s=\lfloor\log_B\sqrt J\rfloor.
$$

Then $m\ge512$, $1\le s\le m/2$, $J\le l$, and $l-J\ge n/3$.
For instance $2\log_B\sqrt J\le \log_2 n<7\log_2(m+1)\le m$
in this range.

Fix a unit $r$ modulo $B^s$. Write $\|F_m\|_{q,r}$ for the
$\ell^q$ norm over the lifts $h\equiv r\bmod B^s$ modulo $B^m$.
In the expansion

$$
 F_m(h)=\mathbb E\left[e(hX_{m-s}/B^m)
               F_s(r a^{-S_{m-s}})\right]
$$

restrict first to $S_{m-s}\le b$, where $b=m$ in base 2 and $b=3m$
in base 3. Call this unnormalized part $G(h)$. With

$$
 V(r)=\max_{0\le c\le b}|F_s(r a^{-c})|
$$

we obtain

$$
 \|G\|_{q,r}^q\le A_{m-s} V(r)^q. \tag{7}
$$

In fact, expand the even power and sum over the lifts of $r$. The
sum forces equality of the two groups of prefixes modulo $B^{m-s}$,
by orthogonality, and contributes $B^{m-s}$ times a phase. Bound the
product of all $q$ suffix transforms by $V(r)^q$. Dropping the count
restrictions now gives (7), since the remaining collision probability
times $B^{m-s}$ is $A_{m-s}$. It is important to keep the prefix
phases until **after** summing the lifts.

In base 2 there is no tail. In base 3 the geometric increment has
$\mathbb E(3/2)^w\le9/4$ because $p\ge3/5$.
Thus $\Pr(S_{m-s}>3m)\le(2/3)^m$. Its contribution to the norm
is at most $3^{(m-s)/q}(2/3)^m\le(3/4)^m\le B^{-3s/10}$.
We have shown

$$
 \|F_m\|_{q,r}\le A_{m-s}^{1/q}
     \big(V(r)+\mathbf1_{B=3} B^{-3s/10}\big).
$$

For an independent exponent $S_J$ the map $h\mapsto h a^{-S_J}$
permutes lifts onto those of $r a^{-S_J}$. Apply the triangle
inequality in $\ell^d$ on this fiber to the expectation of the
**squared** magnitudes:

$$
 \left(\sum_{h\equiv r}
    \big(\mathbb E|F_m(ha^{-S_J})|^2\big)^d\right)^{1/d}
 \le \mathbb E\,\|F_m\|_{q,r a^{-S_J}}^2 .
$$

From (3), bounding a maximum of squares by their sum,

$$
 \mathbb E V(r a^{-S_J})^2\le(b+1) C_B B^{-3s/5}.
$$

The right side of the preceding norm inequality is therefore at most

$$
 A_{m-s}^{1/d}
 \big(\sqrt{(b+1) C_B}+\mathbf1_{B=3}\big)^2 B^{-3s/5}
 \le A_{m-s}^{1/d} \,9m B^{-3s/5}.
$$

The last comparison uses $m\ge512$. Raise to $d=128$ and sum over
at most $B^s$ low residues. Since $J\ge n/3$ and $B\le3$,

$$
 Q_{m,J}\le \sqrt n\, A_{m-s}(27m n^{-3/10})^{128}
           \le n^{-9} A_{m-s}. \tag{8}
$$

For the saving, $27^{64}\le n^5$ and $m^7\le n$, so
$(27m)^{640}\le n^{50+92}$. Taking fifth roots gives
$(27m n^{-3/10})^{128}\le n^{-10}$. This is `rotation_saving`
in Lean.

## 6. Closing the induction

Write $\delta=2^{-22}$. Suppose $D_j\le\delta j^{-7}$ for
$1\le j<n$. Then $A_{n-1}<1+2\delta\le2$.

* For $n<8$ use the first bound in (2) with $m=1$. Each of at
  most two primitive one-digit coefficients has modulus at most
  $2/3$. In base 2 it is $|1-2p|$. In base 3 the parity of a gap
  assigns probabilities $v=1/(2-p)$ and $1-v$ to the two signs,
  so the squared modulus is $1-3v(1-v)\le7/16$. This gives
  $D_n\le 4(2/3)^{256}\le 2^{-126}$.
* For $8\le n\le 2^{64}$ use $m=1$ in base 2. We have
  $(262/1000)^{16}<2^{-30}$ and hence $D_n\le2^{-479}$.
  In base 3 use $m=8$ and (6). The primitive norm at order 256
  is at most the primitive norm at order 8 by monotonicity of the
  counting-measure norms, so $D_n\le2^{-511}$. Both bounds are
  at most $\delta n^{-7}$.
* For $n>2^{64}$ choose $m,l,J,s$ as in section 5. From (2) and (8),

$$
 D_n\le 8 n^{-9} + n D_m
     \max_{l-J<i\le l} D_i.
$$

Here $m^7\ge n/2^7$ and all the indicated $i$ are at least $n/3$.
The second term is at most $\delta^2 6^7 n^{-7}$. Since
$2\cdot6^7<2^{22}$ and $16\cdot 2^{22}<n^2$, the two terms
sum to at most $\delta n^{-7}$. This completes the induction.
Summing the primitive bounds proves (1).

For the formal arithmetic in [Decay.lean](../Collatz/Decay.lean), at
any finite depth and rational $p$, take a common denominator $U$ for
the primitive moments. These moments are rational by expansion into
collisions. The gap probabilities folded into any finite period are
rational by geometric summation. Use $P(0)=0$ and $P(j)=U D_j$
for $j\ge1$. The two short bounds and the last recurrence give
`DecayData`. The theorems `primitive_decay` and `moment_bounded`
give the pointwise bound and $A_n\le2$. The estimates apply at real
$p$ directly by the argument above, or by continuity at each finite
depth. The Fourier reasoning supplying `DecayData` is separate from
the checked integer induction.

## 7. A version without the numerical certificate

For each compact subinterval of $0<p<1$ and each $K>0$ there is
a finite even order $q_0$ such that $D_n(q)\le n^{-K}$ for all
$n\ge1$ and $q\ge q_0$, uniformly in $p$ in that interval.
Only one fixed $p$ per law is used. Here is a direct argument if
an explicit value of $q_0$ is unnecessary.

The last digit, given all previous increments, has both bit
probabilities, or both sign probabilities, bounded away from zero.
Consequently $C(s)\le \rho^s$ for some $\rho<1$ by successively
extending a collision, and every primitive coefficient has modulus
at most $\lambda<1$. The rotation argument of section 3 still gives
an atom bound $O(B^{-s})$ with constants depending on the interval.
Use $b=Cm$ in (7) with $C$ large enough that the geometric tail
contributes at most $\rho^{s/2}$ to the norm, by a fixed exponential
moment. Thus for $J=\lfloor n/2\rfloor$ and
$s=\lfloor\log_B\sqrt J\rfloor$ the estimate becomes

$$
 Q_{m,J}\le\sqrt n\, A_{m-s}(C' m n^{-\beta})^{q/2},
 \qquad \beta=-\tfrac12\log_B\rho>0.
$$

Take $m=\lfloor n^{\beta/2}\rfloor$, reducing $\beta$ below one if
necessary. Increase $K$ so $K\ge2$ and $K\beta/2>1$.
Under the induction hypothesis $A_{n-1}\le3$. For all large $n$
we have $C'm n^{-\beta}\le n^{-\beta/4}$, and the first term in
(2) is at most $n^{-K}/2$ for all sufficiently large $q$.
The other term is $O_K(n^{1-K\beta/2}n^{-K})$. These thresholds
in $n$ can be chosen independently of $q$. Finally increase $q$
to cover the finitely many initial depths using $B^n\lambda^q$.

This latter argument uses no large computation and no Subspace
Theorem. The Subspace Theorem enters later, in sampling the offset
polynomials at the frequencies dictated by an input interval.
