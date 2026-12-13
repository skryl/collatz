# Summable Fourier error on a linear range

This note proves a joint estimate used for
[ordinary Collatz survivors](Relative.md) and
[geometric valuation words](Rees.md). It combines two different
operations on disjoint parts of the input.

* A collection of long fragments pays for the sum over exponentially
  many frequencies. Increasing the fragment length a little beyond the
  frequency budget makes the loss only polynomial.
* Inside a separate stretch of bits, small changes preserving the
  total count cancel each single frequency to any **fixed** inverse
  polynomial precision. Reducing the slope of the frequency budget
  pays for this precision.

These are paper proofs. The constants are ineffective. No conjecture
on the statistics of a single infinite orbit is used.

See [Resonance.lean](../Collatz/Resonance.lean) for the integer
inequality at a wrap, [Swap.lean](../Collatz/Swap.lean) for the
displacement of decoded inputs, and
[spread.py](../checks/spread.py) for exact finite examples.

## 1. Statement

Fix a compact subinterval $J$ of $(0,1)$ and $A>0$.
Write $p_*=\log_3 2$. Use $N$ independent bits, in time order,
of common mean $p\in J$. Write the positions of the ones as
$0\le j_1<\cdots<j_s<N$ and set

$$
 Q=3^s,\qquad B(w)=\sum_{i=1}^s 2^{j_i}3^{s-i}.
$$

Residues $[\,\cdot\,]_m$ are taken in $[0,m)$, and negative powers
inside brackets always mean modular inverses. We use three observables

$$
 X_d=[-3^{-s}B(w)]_{2^{N+d}},\qquad
 W=\sum_{i=1}^s3^{s-i}[2^{-(N-j_i)}]_{3^i},\qquad
 u=[W]_Q=[2^{-N}B(w)]_Q.                                        \tag{1}
$$

$X_0$ is the starting residue, $u$ the final carry, and $W$ the sum
obtained before reducing the carry modulo $Q$.

Let $E$ prescribe the total number $s$ of ones. We may require the
first bit to be 1. We may also fix any one prefix count, at an arbitrary
specified time. The estimates refer to the unnormalized measure
$\mathbb E[\mathbf1_E\,\cdot\,]$, with no division by the probability
of these requirements. Put $e(x)=\exp(2\pi i x)$.

**Theorem.** There is $c>0$ such that with $H=\lfloor2^{cN}\rfloor$,
$0\le d\le cN$ an integer and $R=2^d$, each of the following is
$O_{J,A}(N^{-A})$:

$$
 \begin{aligned}
 &\sum_{0<|h|\le H}\left|\mathbb E\,\mathbf1_E e(hX_d/2^{N+d})\right|
      &&(p\ge p_*),\\
 &\sum_{0<|h|\le H}
     \left|\mathbb E\,\mathbf1_E e\left(h[2^{-d}u]_Q/Q\right)\right|,\\
 &\sum_{h=1}^{R-1}\left|\mathbb E\,\mathbf1_E e(hW/R)\right|.
 \end{aligned}                                                   \tag{2}
$$

In the **first** estimate we may additionally impose safety
$3^{s_j}\ge2^j$ at every prefix, where $s_j$ counts the ones before
position $j$. That version will be used at $p=p_*$.

## 2. A separate stretch for a pointwise estimate

We first explain how to save $O(N^{-F})$ at **one** frequency, for
any fixed $F$. The constant $c$ can be made sufficiently small in
terms of $F$ and $J$. This estimate will be applied only to the
contribution from a specified stretch, with its preceding and following
counts fixed. It is uniform in those counts whenever the moduli below
have the indicated linear sizes.

Write $p_-=\min J$ and $\rho=p_-/64$. Discard $s<p_- N/2$ at
exponentially small cost by the binomial lower tail. At most $2H$
frequencies are summed, so it suffices to take $c$ small enough.
For $p\ge p_*$ use a forward stretch in the first $\lfloor\rho N\rfloor$
bits, omitting the initial bit. For $p<p_*$ use a reverse stretch
in the last $\lfloor\rho N\rfloor$ bits, scanning from the right.
If a prescribed prefix count divides this stretch, use the longer
side of the division, keeping all the other bits as exterior.
The resulting length is $\gg_J N$.

At a possible test start let $j$ count the bits already passed from
the corresponding end of the whole word and let $z$ count their ones.
Prepare the two alternative phases

$$
 \theta_\to(b,d;l,m)=
 \frac{[b3^{-(z+l)}]_{2^{N+d-j-m}}}{2^{N+d-j-m}},\qquad
 \theta_\leftarrow(b,d)=
 \frac{[b2^{-(d+j+6)}]_{3^{s-z}}}{3^{s-z}}.                     \tag{3}
$$

The parameters $l,m$ in the forward phase will be $(1,0)$ or $(3,2)$.
The order of the bits in all the local words below is left to right,
including when the scan is in reverse. Good means that the indicated
phase has distance greater than $1/8$ from an integer.
With $b,d$ fixed, these tests have exactly the updates of
[Phases, section 1](Phases.md). In particular in reverse the denominator
loses one power of three when a one is read, and the inverse exponent
of two increases at each bit. Throughout the stretch the conductor
exponents are $\gg_J N$, even on the unrestricted bits of the test
stretch, since $s\ge p_-N/2$ and at most $\rho N$ bits have been
passed from the right. The same observation holds for the forward
denominator. Preceding exterior counts are fixed before testing.
The lemma in [Phases](Phases.md) therefore applies with $n=N$.

All tests use classes of equal-probability words with identical length
and number of ones. Changing a word within a class changes only its
own terms in (1). A test with two unit phases separated by a fixed
positive fraction of a turn has mean phase of modulus at most some
$r<1$, uniformly for classes of at most six words. This follows by
squaring the modulus of their average.

### Starting residue

At a good forward position for $\theta_\to(h,d;3,2)$ use the words
$1101$ and $1110$. Their phase difference for the first expression
of (2) is, up to sign, exactly $\theta_\to(h,d;3,2)$. The third
one is moved from position $j+2$ to $j+3$. Both words are safe
from any safe entrance, since $3^2>2^3$ and $3^3>2^4$.
If safety fails before the test, both words are excluded. All
subsequent count conditions agree. Thus this test is valid even
with the safety requirement.

### Reduced carry

Take the six length-six words containing a single one. Let $x$ be
that one's contribution to $W/Q$ in the leftmost position of the
window. It is

$$
 x=\frac{[2^{-(N-j)}]_{3^{z+1}}}{3^{z+1}}\ \text{forward},
 \qquad
 x=\frac{[2^{-(j+6)}]_{3^{s-z}}}{3^{s-z}}\ \text{in reverse}.
$$

Its contributions when moved to the right by $i=0,\ldots,5$
places are $\{2^i x\}$, where braces denote fractional part.
For the second expression of (2), the phase difference between the
first two choices is $h$ times $x$ with the extra modular factor
$2^{-d}$ in the numerator. In reverse this gives
$\theta_\leftarrow(h,d)$ exactly. Forward, its distance from an
integer differs from that of $\theta_\to(h,d;1,0)$ by at most

$$
             |h|/(2^{N-j+d}3^{z+1})=o(1).
$$

Indeed for coprime positive integers $a,b>1$ the fractions
$[a^{-1}]_b/b$ and $[b^{-1}]_a/a$ sum to $1/(ab)$ modulo one,
by the Chinese remainder theorem. Thus either direction gives
the required contraction at a good vertex.

### Unreduced carry

The fractional part of the exponent is now essential. Write

$$
 hQ/R=k_h+\beta_h,\qquad -1/2<\beta_h\le1/2,\qquad
 b_h=R\beta_h .
$$

For $1\le h<R$ we have $b_h\ne0$ since $Q$ is odd. The phase
contribution of the singleton at location $i$ is
$(k_h+\beta_h)\{2^i x\}$. Its change on moving one place is

$$
 (k_h+\beta_h)t_i,\qquad
 t_i=\{2^i x\}-\lfloor 2\{2^i x\}\rfloor,\qquad 0\le i\le4.
                                                                    \tag{4}
$$

The $t_i$ are centered representatives of $2^i x$ modulo one.
The denominator of $x$ is odd so there is no ambiguity at a half.

If $|\beta_h|\le1/16$, use the good test with $b=b_h$ at precision
$d$, with $(l,m)=(1,0)$ forward. The integer part $k_h$ is
congruent to $-b_h 2^{-d}$ modulo $Q$. Thus $k_h t_0$ has distance
from an integer greater than $1/8-o(1)$ by the reduced-carry calculation.
The additional $\beta_h t_0$ has absolute value at most $1/32$.

If $|\beta_h|>1/16$, use the good test with $b=1,d=0$ instead.
Then $\|x\|>1/16$ for large $N$. Some $i\le3$ has $|t_i|>1/4$,
since otherwise the absolute values double until this happens.
For this $i$, $2t_i-t_{i+1}=\pm1$. Thus the two changes in (4)
at $i,i+1$ cannot both have distance at most $1/48$ from integers.
This gives a uniform contraction also in the presence of a carry.

## 3. Selecting disjoint tests without losing the bound

Let $L$ be the length of the class being tested, 4 or 6.
Survey potential starts in the stretch, excluding its last $L-1$
positions. If a start is good, inspect the entire $L$-bit window
and resume just beyond it. Otherwise read one bit. This decision
is made **before** reading the new bits. The number $J_0$ of
windows inspected is at least $G/L$, with $G$ the number of good
starts along the underlying bit path. Indeed every good start
belongs to one of the disjoint inspected windows.

In an inspected window reveal its contents except that all words
in the indicated class receive one common label. Every assignment
of the hidden choices gives the same scan, including the same
numbers of ones at the next decisions. Once the revealed information
is fixed, the hidden choices are independent uniform choices.
All restrictions in section 1 are constant on the resulting set
of assignments, including the prescribed count of the stretch.
If an assignment is incompatible with the total used in (3), its
whole class can be dropped. This matters in reverse, where $s$
was specified before the scan.

Write $J_1$ for the number of times the common label was revealed.
The absolute value of the unnormalized Fourier amplitude of the
stretch with these restrictions is at most $\mathbb E r^{J_1}$
under unrestricted independent bits. In fact, within each revealed
class the varying terms of the phase add and their means multiply.
We may then drop the restrictions by the triangle inequality.

At each inspection the conditional probability of the label is
$\pi=2p^3(1-p)$ or $6p(1-p)^5$, before any restrictions.
Set $\lambda_0=1-\pi(1-r^2)$. Successive conditioning gives
$\mathbb E[r^{2J_1}\lambda_0^{-J_0}]=1$. One may pad the scan to
a deterministic number of decisions by using factors of one after
it ends. By Cauchy–Schwarz,

$$
 \mathbb E r^{J_1}
 \le(\mathbb E\lambda_0^{J_0})^{1/2}
 \le(\mathbb E(\lambda_0^{1/L})^G)^{1/2}.
$$

The base $\lambda_0^{1/L}$ is bounded strictly below one uniformly
over $J$. Applying (1) of [Phases](Phases.md) with exponent $2F$
gives $O(N^{-F})$ as claimed. We do not condition on the total
before applying the independent-bit estimate.

## 4. Summing the remaining factors

Take a fixed even $q$ large enough that the two moment bounds
$A_j(q)\ll_J1$ of [HighMoments, section 7](HighMoments.md) hold
for every $p\in J$ and every depth $j$. For $p=p_*$ one may
use $q=256$ from sections 1–6 there. Use $q$ disjoint fragments
of length $t=\lfloor N/(4q)\rfloor$ starting at $\lfloor N/3\rfloor$
and placed consecutively. These lie outside the test stretch.
The number of ones preceding the first fragment is at least
$p_-N/8$ except on a set of exponentially small probability.
Restrict to this event of sufficiently many ones. Its complement
can be paid for at all frequencies by reducing $c$ once more.

Fix all the exterior bits outside the fragments and the test stretch.
Prescribe the count in the test stretch and the individual counts of
the fragments. All preceding counts are now determined. Conditions
on prefix counts or safety can be imposed separately within each
fragment, together with the restrictions on the test stretch. A
count at a boundary or a restriction in the exterior is already
determined. In particular, this prescription determines the event
of sufficiently many ones above.

For one fragment with local bits $v$, write $s_i(v)$ for its counts.
As in [MixedMoments](MixedMoments.md), prescribe as its shape
its total $f$, the first index $l$ maximizing
$2^i3^{f-s_i(v)}$ for $0\le i\le t$, and $s_l(v)$. Define

$$
 L_v=2^l3^{f-s_l(v)},\qquad
 P(y)=\sum_{v\text{ allowed}}\Pr_p(v)e(B(v)y).
$$

Here $L_v$ is constant on the shape, and $P$ retains the original
bit probabilities. We always have $2^t\le L_v$ and $B(v)\le t L_v$.
We may impose arbitrary extra local restrictions on this shape.
By [Rate, section 1](Rate.md),

$$
                    \int_0^1 |P(y)|^q\,dy\ll_J 1/L_v.             \tag{5}
$$

In detail, the integral counts collisions of sums of $q/2$ offsets
on either side. Each collision requires equality of decoded prefix
sums modulo $2^l$ and equality of reversed gap-series sums modulo
$3^{f-s_l(v)}$. We can discard restrictions **after** this implication.
The resulting events use disjoint bits, with independent continuations
if needed for the gap series. Their probabilities multiply to
$A_l^{(2)}(q)A_{f-s_l(v)}^{(3)}(q)/L_v$. The superscripts indicate
the two bases in [HighMoments](HighMoments.md). This argument works
with every indicated restriction since the integral is a nonnegative
weighted collision count.

Suppose the fragment starts at position $j$, and write $m=N-j$
and $n$ for the number of ones up to its end. Then $m\ge N/3$
and $n\ge p_-N/8$. The first and second observables in (2)
sample $P$ respectively at

$$
 -\frac{h[3^{-n}]_{2^{m+d}}}{2^{m+d}},\qquad
 \frac{h[2^{-(m+d)}]_{3^n}}{3^n}.                                \tag{6}
$$

Indeed in the full numerator the local contribution is
$2^j3^{s-n}B(v)$. The second sample is also the one needed
for the integer part of the third observable, as shown below.

**Spacing.** In either sample, distinct indices with differences
of absolute value $\le2H$ give points with circular separation
at least $2^{-t/2}$, for all sufficiently large $N$. Take $c$
so small that $2H\le2^{t/4}$ and both powers used in each
sample are larger than $2H$. In general write the difference as
$h'[a^{-b}]_{B^l}/B^l$ with $a,B$ the two distinct primes.
Failure of spacing gives a nonzero representative $z$ with
$|z|< B^l2^{-t/2}$. Put $X'=a^b z$, $Y'=X'-h'$, both nonzero.
Use forms $X',X'-Y'$ at infinity and the coordinate forms at both
primes. As in [MixedMoments, section 3](MixedMoments.md), their
product is at most

$$
            |h'|\,|z| B^{-l}<2^{-t/4}.
$$

The height is at most $2^{O(N)}$. The Subspace Theorem would force
finitely many rational lines, impossible since
$0<|1-X'/Y'|\le2H/B^l\to0$.
This argument also applies when all the samples receive a common
translation or their indices are permuted.

Using the separated-point inequality of
[MixedMoments, section 4](MixedMoments.md) on $P^{q/2}$ now gives

$$
  \sum_h |P(y_h)|^q
  \ll_J (2^{t/2}+qtL_v)/L_v\ll_J N.                             \tag{7}
$$

In particular this is a polynomial bound at one **fixed** slope.

### The extra carry in the third observable

In this case the fragment contribution to $W/Q$ equals

$$
           a_0+\frac{[2^{-m}B(v)]_{3^n}}{3^n}
$$

for an integer $0\le a_0<t$. To check the identity, multiply
the contribution by $3^n$. Each summand is integral and agrees with
its local summand in $2^{-m}B(v)$ modulo $3^n$, and the contribution
to $W/Q$ is a sum of at most $t$ numbers in $[0,1)$.
Add $a_0$ to the shape. Its phase factor has absolute value one.

With $hQ/R=k_h+\beta_h$ as before, put $U=3^n$. For
$x$ on the grid $\{0,1/U,\ldots,(U-1)/U\}$ expand

$$
 e(\beta_h x)=\sum_{|y|\le(U-1)/2} c_y(\beta_h)e(yx),\qquad
 |c_y(\beta_h)|\ll(1+|y|)^{-1}.
$$

The coefficient is the geometric average of $e((\beta_h-y)i/U)$.
For $y\ne0$, $1/2\le|\beta_h-y|\le U/2$ gives the bound directly.
For each fixed $y$, the remaining integer frequency $k_h+y$
is congruent to $(-b_h+Ry)2^{-d}$ modulo $U$. Thus the samples
are the second family in (6) with indices $-b_h$ and a common
translation. Because $Q$ is odd, the centered $b_h$ are distinct
with differences less than $R$. The same spacing proof applies.
The triangle inequality in $\ell^q$ and $\sum_y(1+|y|)^{-1}=O(N)$
give an $\ell^q$ norm $O_J(N^{1+1/q})$ for the complete fragment
transform. This argument keeps the $h$-dependent coefficients inside
the norm until using their uniform bounds.

## 5. Final contraction

For each choice of exterior bits and shapes, the unnormalized
Fourier amplitude factors, up to a phase, into the test amplitude
and the $q$ fragment amplitudes. All terms in (1) outside these
pieces are fixed. Take a supremum over the nonzero frequencies for
the test stretch and use Hölder with exponent $q$ for every other
piece. Sections 3–4 bound the sum of absolute values by

$$
               O_{J,F}(N^{-F+q+1}).
$$

Each fragment has at most $(N+1)^4$ shapes including its count
and possible carry. The test count has at most $N+1$ choices.
The exterior bits are averaged with their own probabilities, whose
sum is at most one. Take $F=A+6q+10$, and choose $c$ last, satisfying
the requirements of the pointwise estimate, spacing, and the two
exponentially small exceptions. This proves (2).

The fixed order of these choices matters. If the moments of (5)
cost even a small fixed exponential factor, no fixed power in
section 3 would absorb it. If one took only an $o(N)$ frequency
budget, the conclusion about proportional delays would be lost.
