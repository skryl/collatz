# Counting visits without a ceiling on excursions

Let $T$ be the shortcut map. Call a set $A$ of positive integers
*parallel* if $T^j$ is injective on $A$ for every $j\ge0$.
No condition on the sizes of the images is imposed.

**Theorem.** Uniformly for every parallel set,

$$
     |A\cap[1,X]|\ll X^{0.9349},\qquad
                    \sum_{a\in A}a^{-187/200}\ll1 .              \tag{1}
$$

Two examples are all the points on all positive integer cycles
taken together and all the points of one escaping trajectory.
The first is parallel because $T$ permutes each cycle. The second
is parallel because a repeat would give periodicity.
In particular, for an escaping trajectory with odd counts $s_j$,

$$
                  \sum_{j\ge0}(2^j/3^{s_j})^{187/200}<\infty .   \tag{2}
$$

The earlier [full-input estimate](Width.md#4-a-consequence-for-separated-trajectories)
gives summability at the larger exponent $0.9499555\ldots$.
Here we read about one third more parity bits than there are
input bits. This costs a small loss in each of four Fourier
estimates. The improvement comes from retaining control of the
*fourth* moment at that longer delay.

A second consequence concerns first descent. In every interval
of $2^k$ consecutive positive integers, the number that have not
dropped below their own start by $\lfloor4k/3\rfloor$ steps is at
most $2^{0.9348k+o(k)}$. This is a counting estimate. In particular
it still allows one row of the survival matrix to persist forever.

**Proof status.** The argument is on paper. It uses the
[frequency separation lemma](MixedMoments.md#3-frequencies-seen-by-a-fragment)
based on the Subspace Theorem, so the threshold is ineffective.
[Visits.lean](../Collatz/Visits.lean) verifies the transfer to
smaller heights and the integer comparisons for the exponents.
[The convolution certificate](../checks/fourth.cpp) uses exact
integer arithmetic. The two-prime projection and its context are
described in [MixedMoments](MixedMoments.md) and
[HighMoments](HighMoments.md).

## 1. Two finite fourth moments

Put $p=\log_3 2$ and use independent parity bits of probability
$u=5/8$ of one. The tilt $u$ is chosen slightly below $p$ to
reduce the cost of the ternary fourth moment.
Use the [two digit laws](HighMoments.md#1-two-laws-one-estimate)
with this parameter. In base two we can reflect the random
variable to give the decoded input itself, since reflection
preserves absolute Fourier coefficients. In base three we use

$$
        \sum_{i=1}^n 3^{i-1}2^{-(w_1+\cdots+w_i)}\bmod 3^n,
            \qquad \Pr(w_j=l)=u(1-u)^{l-1}\quad(l\ge1).
$$

For either base $b$, write $\mu_n$ for its law, $A_n$ for the sum
of $|\widehat\mu_n|^4$ over the characters of $\mathbb Z/b^n$
and $D_n$ for the same sum restricted to primitive characters.
Then $A_0=1$, $A_n=A_{n-1}+D_n$ and

$$
                            D_n\le D_m A_{n-m}\qquad(1\le m\le n).
$$

This is just the first [projection inequality](HighMoments.md#2-a-single-projection).
The argument there works for every even moment and arbitrary
parameter in $(0,1)$. No high-order numerical estimate is used here.

The finite inputs in [fourth.cpp](../checks/fourth.cpp) are

| Base | Depth $m$ | Bound on $D_m$ |
| ---: | ---: | ---: |
| 2 | 12 | $1/20000$ |
| 3 | 15 | $43/10000$ |

By monotonicity of $A_n$, for $n\ge m$ we have
$A_n\le(1+D_m)A_{n-1}$. In particular for all $n$,

$$
        A_n^{(2)}\ll 2^{\lambda_2 n},\qquad
        A_n^{(3)}\ll 2^{\lambda_3 n},\qquad
        \lambda_2=1/12500,\quad\lambda_3=31/5000 .               \tag{3}
$$

The superscripts indicate the digit base.
[`moment_rates`](../Collatz/Visits.lean) checks the two powers.

**How the certificate works.** It stores probabilities in units
of $2^{-55}$. For the binary input,
$\mu_{n+1}(2t)=(3/8)\mu_n(t)$ and
$\mu_{n+1}(2t+1)=(5/8)\mu_n(3t+2)$ with the argument reduced
modulo $2^n$. These computations through depth 12 are exact.

For the ternary law the single-step identity is

$$
 \mu_n(t)=\tfrac58[2t\equiv1\bmod3]\mu_{n-1}((2t-1)/3)
                           +\tfrac38\mu_n(2t).
$$

Here the first term is omitted when the indicator is zero.
Only unit residues have positive mass. Starting with bounds
$0,1$ at one unit, visit the units in order of successive
multiplication by $2^{-1}$ modulo $3^n$. Each step uses the last
computed bounds for $\mu_n(2t)$ and the previous layer for the
first term, with division rounded outwards. The script checks the
order of this traversal, makes at least 128 warm-up steps and keeps
one complete lap. All resulting intervals have width at most 64
units of the scale.

Parseval gives $A_n=b^n\sum_t(\mu_n*\mu_n)(t)^2$, using cyclic
convolution. Subtract the previous level to get $D_n$. To bound
the difference, take the upper law at depth 15 and the lower law
at depth 14. The cyclic convolution is an integer multiplication
with 128 bits per coefficient followed by folding at the modulus.
The program checks the total input mass is below $2^{64}$, so
every coefficient fits. Both sums of squares and all comparisons
are made with arbitrary precision.

## 2. Looking beyond the input bits

Let $k$ be the number of free bits, $d=\lceil4\log_2 k\rceil$,
$r=\lfloor(k-d)/3\rfloor$, $N=k+r$ and $l=N-4r\in[d,d+2]$.
We count starts in an arbitrary interval $I$ of $2^k$
consecutive nonnegative integers satisfying

$$
             2^j\le 2^d 3^{s_j}\quad(0\le j\le N).                \tag{4}
$$

It is enough to retain the conditions at the four cuts
$l+ir$ for $1\le i\le4$. In particular $s=s_N\ge p(N-d)$.

Fix the initial $l$ bits. Split the remainder into four
length-$r$ fragments and fix each [shape](MixedMoments.md#1-the-cut-inside-one-fragment).
For one such fragment split after $a$ bits to maximize
$2^a3^q$, where $q$ counts ones after the split. Call the maximum
$L$. We have $L\ge2^r$, and the degree of the unnormalized Fourier
polynomial $P$ of the offset on this shape is at most $rL$.
The simultaneous projection of a sum collision onto the binary
and ternary wires gives

$$
                  \int_0^1|P|^4
      \le\frac{A_a^{(2)} A_q^{(3)}}{2^a3^q}
      \ll\frac{2^{\lambda_2 a+\lambda_3 q}}{L}.                  \tag{5}
$$

In detail, in an equality of two sums of two offsets,
[the split identity](../Collatz/Fragment.lean) forces equality of
the prefix input sums modulo $2^a$ and equality of the reverse
gap sums modulo $3^q$. The four words all have the fixed shape.
After taking the implications we drop the shape conditions and
extend the reversed suffixes by fresh bits to supply all $q$
gaps. The two events now use disjoint random inputs. Orthogonality
gives their probabilities as $A_a^{(2)}/2^a$ and $A_q^{(3)}/3^q$.

If the fragment starts at time $J$ and the cumulative odd count at
its end is $S$, the sampled phases for the normalized decoded input
are, up to sign,

$$
        \theta_h=h\overline{3^S}/2^{N-J},\qquad 0\le h<2^r,
$$

with inversion modulo $2^{N-J}$. We have $3^S\ge2^{J+r-d}\ge2^r$
by the retained cut and $J\ge l\ge d$. The
[spacing and sampling bounds](MixedMoments.md#3-frequencies-seen-by-a-fragment)
therefore give

$$
                    \sum_{h<2^r}|P(\theta_h)|^4
                       \le 2^{\lambda_2 a+\lambda_3 q+o(k)} .      \tag{6}
$$

Indeed the spacing is at least $2^{-r-o(k)}$ and the sampling cost
for $P^2$ is at most $2^{r+o(k)}+8\pi r L$. This cancels the $1/L$
in (5).

With all shapes and the initial word fixed, the Fourier transform
of the restricted measure factors into these four polynomials up
to a phase and the probability of the initial word. Apply Hölder
with exponent four to each. The sum of the four $a$'s is at most
$4r$ and the sum of the four $q$'s is at most $s$.
Summing over polynomially many shapes and averaging the initial
word at its true probability shows that for fixed total $s$ the sum
of absolute Fourier coefficients at $0\le h<2^r$ is bounded by

$$
                         2^{\lambda_2 r+\lambda_3 s/4+o(k)}.
$$

The input interval is an arc of length $2^{-r}$ after reduction
modulo $2^N$ and division by $2^N$. A Fejér kernel of order $2^r$
centered there is at least $(4/\pi^2)2^r$ throughout the arc.
Integration against the restricted measure bounds its mass on
the arc by
$2^{-r+\lambda_2 r+\lambda_3 s/4+o(k)}$.

Every individual word at total $s$ has probability
$(3/8)^N(5/3)^s$. By the parity bijection each matching residue
in the input interval represents exactly one start. Dividing the
mass by the word probability and summing over $s\ge p(N-d)$ uses
a convergent geometric series since $\log_2(5/3)>\lambda_3/4$.
Set

$$
                  C=\log_2(8/3)-p\log_2(5/3).
$$

Using $r=k/3+O(\log k)$ and $N=4k/3+O(\log k)$, we obtain the
uniform upper bound

$$
 \#\{n\in I:\text{(4) holds}\}
      \le 2^{((4C-1+\lambda_2+p\lambda_3)/3)k+o(k)}
      \le 2^{0.9348k+o(k)}.                                      \tag{7}
$$

Here $0.63092<p<0.63093$, $\log_2(8/3)<1.41504$ and
$\log_2(5/3)>0.73696$, by [`count_rates`](../Collatz/Visits.lean).
They imply $C<0.9501$ and $\lambda_2+p\lambda_3<0.004$.

For the first-descent consequence, any $n\ge N$ surviving to
$\lfloor4k/3\rfloor$ also survives to $N$ and satisfies
$2^j\le2\cdot3^{s_j}$ through $N$ by
[`alive_band`](../Collatz/Drift.lean). The $N$ smaller inputs
are absorbed in (7).

## 3. Removing the prefix condition on a parallel family

Write $V_k$ for the maximum number of parallel starts below $2^k$.
If (4) first fails at $j$, the previous prefixes bound the affine
offset by $B_j\le j2^d3^{s_j}$. Thus for $n<2^k$ and large $k$,

$$
  T^j(n)\le \frac{3^{s_j}(n+j2^d)}{2^j}
                    <2^{k+1-d},\qquad N2^d\le2^k.
$$

The images of a parallel family at any fixed $j$ are again
parallel. Applying (7) on $[0,2^k)$ gives

$$
                  V_k\le2^{0.9348k+o(k)}+(N+1)V_{k+1-d}.
$$

The [transfer lemma](../Collatz/Visits.lean) uses the weaker
barrier $2^j\le A3^{s_j}$ for arbitrary positive $A$ and gives
this estimate with $A=2^d$. Since
$(N+1)2^{-0.9349(d-1)}\to0$, induction gives $V_k\ll2^{0.9349k}$.

Summing on dyadic shells proves (1), since $187/200=0.935>0.9349$.
For an escaping trajectory, [the additive distortion bound](Escape.md#2-summing-the-additive-terms)
on a sufficiently late tail gives $x_j\le C_{x_0}3^{s_j}/2^j$.
Thus (1) implies (2). For instance, if $A$ is a finite segment of
a nonrepeating trajectory, its largest value must be at least a
constant times $|A|^{1/0.9349}$. This lower bound on large
excursions does not exclude their occurrence.
