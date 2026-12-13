# Sharper control after the last free input bit

This paper argument improves the error term in the
[first-order law](Overrun.md). It uses less conditioning than the pair
swap estimate. Its arithmetic core is checked in
[Fragment.lean](../Collatz/Fragment.lean). The analytic argument,
including the Subspace Theorem, is outside the Lean proof.

Fix $0<u\le 1/2$. Let $r=\lfloor\epsilon k\rfloor$, $N=k+r$,
$R=2^r$. Generate the first $k$ parities independently, with arbitrary
individual probabilities of one in $[u,1-u]$. Append any fixed $r$-bit
suffix and let $x$ be the least representative of the entire word
modulo $2^N$.

**Theorem.** For all sufficiently small fixed $\epsilon>0$ and every
interval $I$ of $2^k$ consecutive residues modulo $2^N$,

$$
 \Pr(x\in I)\le 2^{-r+O_u(r e^{-c_u/\epsilon})+o(k)}
 \tag{1}
$$

for some $c_u>0$. The $o(k)$ is uniform in the interval, probabilities
and suffix for fixed $u,\epsilon$. The proof is ineffective.

It follows for each of the four maxima $F$ in [Overrun](Overrun.md)
that both the lower and upper limiting exponents satisfy

$$
 \frac1k\log_2 F(k,r)
 = H-(1-H)\epsilon + O(\epsilon e^{-c/\epsilon}) + o(1)
 \tag{2}
$$

in the sense of the two-sided bounds in section 6. Here
$p=\log_3 2$ and $H=h_2(p)$. The error beyond the linear term in the
limiting exponents is smaller than every fixed positive power of
$\epsilon$. This does not assert a linear law for any fixed nonzero
$\epsilon$.

The key point is to split each fragment where its affine offset has
the largest possible summand scale. A collision of sums then imposes
**two simultaneous congruences on disjoint sets of bits**. Their moduli
multiply to exactly that same scale. This compensates for large
fluctuations in the local slope.

## 1. The cut inside one fragment

For a word $w$ of length $t$, let $s_i$ count its ones before position
$i$, and let $s=s_t$. Write

$$B(w)=\sum_{i:w_i=1}2^i 3^{s-s_i-1}.$$

Take the first index $a$ maximizing $2^i3^{s-s_i}$ on $0\le i\le t$.
Put $b=s_a$, $q=s-b$, $L=2^a3^q$. Call $(s,a,b)$ the shape.
With $w=UV$ split after $a$ bits, we have

$$
 B(w)=3^q B(U)+2^a B(V),\qquad
 2^t\le L,\qquad 3B(w)\le sL .
 \tag{3}
$$

The inequalities use the final index and the bound on each summand.
The Lean theorem `fragment_certificate` supplies a cut with these
properties.

Fix an even integer $m\ge2$. If two sums of $m/2$ offsets of words
of this same shape agree, (3) and coprimality force equality of their
prefix offset sums modulo $2^a$ and of their suffix offset sums modulo
$3^q$. This is `double_projection` in Lean. The congruences concern
different fragments of the original product measure.

## 2. The moment of an offset

For one fixed shape and a product law of the bits of this fragment, form

$$
 P(\theta)=\sum_{w\text{ of this shape}}\Pr(w)e(B(w)\theta),
 \qquad e(y)=\exp(2\pi i y).
$$

Keep the **original probabilities**, without normalizing by the mass
of the shape. Let

$$
 \alpha=1-2u,\qquad \nu=\sqrt{1-3u^2(1-u^2)}<1.
$$

We claim

$$
 \int_0^1 |P(\theta)|^m\,d\theta
 \le \frac{(1+\alpha^m)^a(1+2\nu^m)^q}{2^a3^q}.
 \tag{4}
$$

Expansion and orthogonality give the probability that $m$ independent
words all have the prescribed shape and the two sums of offsets agree.
We bound this by the two congruences from section 1, as follows.

**Binary side.** All prefixes in the event have exactly $b$ ones.
The word identity gives $B(U)\equiv-3^b x(U)\pmod{2^a}$ with
$x(U)$ the decoded prefix. Cancel the common odd factor. We now need
a signed sum of $m$ decoded prefixes to vanish modulo $2^a$. Drop the
shape and count restrictions after this implication.

Expose the prefixes one bit at a time, in time order. Given earlier
bits, the next input bit is a permutation of the next parity bit on
each copy. Each such bit has conditional bias of modulus at most
$\alpha$, and the copies are conditionally independent. Extending a
zero sum modulo $2^j$ to one modulo $2^{j+1}$ requires a prescribed
parity of these $m$ new input bits. Its probability is at most
$(1+\alpha^m)/2$. Multiplication over $a$ positions proves the
binary part of (4).

**Ternary side.** Read each suffix backwards. Let $g_1,g_2,\ldots$ be
successive gaps to ones, counting the bit containing the one. If
necessary extend the reversed fragment with independent fair bits.
For a suffix containing $q$ ones the word formula gives

$$
 2^{-(t-a)} B(V)\equiv
 \sum_{j=1}^q 3^{j-1}2^{-(g_1+\cdots+g_j)}\pmod{3^q}. \tag{5}
$$

Here inverse powers are taken modulo $3^q$. Indeed the $j$th one from
the right contributes the displayed term. A collision implies the
signed sum of the $m$ series vanishes. Now remove the count and shape
restrictions, using just the first $q$ gaps in each extended sequence.
On the original event those gaps already lie inside the suffix.

Conditional on the previous gaps, the next gap equals 1 with probability
at least $u$ and equals 2 with probability at least $u^2$. Therefore
both parities have probability at least $u^2$. In lifting the congruence
by one trit, the new contribution on each copy is a prescribed sign
times $(-1)^{g_j}$ modulo three, since $2^{-1}\equiv-1\pmod3$.
The lower terms down to the current precision are known from the earlier
gaps. A nontrivial character of a random sign with probabilities $v,1-v$
has modulus $\sqrt{1-3v(1-v)}\le\nu$. By independence of the copies
and Fourier inversion on three elements, the conditional probability of
the required trit is at most $(1+2\nu^m)/3$.

The relaxed binary event depends only on the first $a$ bits of each
copy. The relaxed ternary event depends only on the remaining bits and
their independent extensions. This independence gives the product (4),
even though conditioning on the shape alone would not preserve it.

## 3. Frequencies seen by a fragment

The whole decoded input satisfies

$$x\equiv-\sum_{i:w_i=1} 2^i3^{-(s_i+1)}\pmod{2^N}.$$

Consider a length-$r$ fragment starting at position $A$, and denote the
number of ones up to its end in the full word by $S$. Once the shapes
are fixed, $S$ is fixed. The fragment's contribution to the phase
$e(hx/2^N)$ is $e(-B(w)\theta_h)$ with

$$
 \theta_h=\frac{h\overline{3^S}}{2^{N-A}}\pmod1,
 \qquad 0\le h<R,
$$

where the bar is inversion modulo $2^{N-A}$.

**Spacing.** Suppose $3^S\ge R$ and $N-A\ge r$. For every fixed
$\zeta>0$ these points have circular spacing at least
$2^{-(1+\zeta)r}$ for all large $k$, uniformly in $A,S$.

Otherwise, let $D$ be a nonzero frequency difference, $|D|<R$, and
let $z$ represent $D\overline{3^S}$ modulo $2^{N-A}$, with
$|z|<2^{N-A-(1+\zeta)r}$. This forces $z\ne0$ and
$N-A>(1+\zeta)r$. Set $X=3^S z$ and $Y=X-D$.
Then $Y\ne0$ and $2^{N-A}\mid Y$. As in the
[frequency separation argument](Overrun.md), with forms $X-Y,X$ at
infinity and the coordinate forms at 2 and 3, the product is at most

$$
 |D|\,|X|\,|X|_2|Y|_2|X|_3|Y|_3
 \le R |z| 2^{-(N-A)} < 2^{-\zeta r}.
$$

The integer height is at most $2^{5k}$, so the
[Subspace Theorem, Theorem E](https://annals.math.princeton.edu/wp-content/uploads/annals-v165-n2-p04.pdf#page=9)
forces finitely many rational lines. As before, division by the gcd
only decreases the product. But $0<|1-X/Y|<2^{-\zeta r}$, impossible
on finitely many lines. This proves spacing.

## 4. The sampling cost cancels the projection gain

For a trigonometric polynomial $Q$ of degree at most $D$ and points
of spacing $\Delta$, we have

$$\sum_h |Q(\theta_h)|^2\le
 (\Delta^{-1}+4\pi D)\int_0^1|Q|^2.$$

Indeed, use disjoint arcs of length $\Delta$ centered at the points.
A value of $|Q|^2$ is bounded by the arc average plus its total variation
on the arc. The variation on the whole circle is at most
$2\|Q\|_2\|Q'\|_2\le4\pi D\|Q\|_2^2$ by orthogonality.

Take $Q=P^{m/2}$. Its degree is at most $mrL$ by (3). Inserting (4)
and using $L\ge2^r$ gives

$$
 \sum_{0\le h<R}|P(-\theta_h)|^m
 \le (2^{\zeta r}+4\pi mr)
       (1+\alpha^m)^r(1+2\nu^m)^r. \tag{6}
$$

Here the factor $L$ from the degree cancels $1/L$ from the two
congruences. No bound on the variation of the slope within a fragment
was needed.

## 5. Contracting all the fragments

Take an integer $B\ge64/u$. Expose the first $Br$ bits. The probability
they contain fewer than $r$ ones is at most $2^{-4r}$ by a lower-tail
Chernoff bound. For instance their expected count is at least $64r$,
and even falling below half that mean costs at most $e^{-8r}$.

Take $m$ to be the largest even integer at most $\lfloor k/r\rfloor-B$.
For sufficiently small fixed $\epsilon$ and large $k$ we have
$m\ge1/(2\epsilon)$. Split the next $mr$ bits into $m$ fragments
of length $r$. Fix all exterior bits with a good initial count. This
makes the spacing condition valid on every fragment. Exterior bits
are averaged with their actual probabilities at the end.

Partition by the $m$ shapes. For each tuple of shapes, the Fourier
coefficient of the corresponding unnormalized measure on decoded inputs
is a unit phase times the product of the $m$ polynomials evaluated at
their own frequencies from section 3. This follows from the decoded
input formula and independence. Apply Hölder over $h$ with exponent $m$
for each factor, then use (6). The sum of absolute coefficients over
$0\le h<R$ is at most the right side of (6). Summing this bound over
at most $(r+1)^{3m}$ shape tuples costs $2^{o(k)}$ at fixed $\epsilon$.

The interval majorant in [Overrun, section 4](Overrun.md) divides
this sum by $R$, up to an absolute factor. Adding back the small initial
exception, we obtain

$$
 \Pr(x\in I)\le 2^{-4r}+
 2^{-r+\zeta r+o(k)}
 \big[(1+\alpha^m)(1+2\nu^m)\big]^r.
$$

Take the upper limit in $k$ first. Then let $\zeta$ decrease to zero.
Because $\alpha,\nu<1$ and $m\ge1/(2\epsilon)$, the logarithmic cost
per extra bit is $O_u(e^{-c_u/\epsilon})$. This proves (1).

## 6. Consequences and limitations

Use a constant probability $p=\log_3 2$ for every bit, including an
independently averaged suffix. A word of nonnegative terminal log slope
has probability at least $2^{-HN}$. For survival the lower bound on
probability changes by a constant factor, apart from the at most $N$
small inputs, by [the band estimate](Cuts.md). Thus (1) implies

$$
 \limsup_{k\to\infty} k^{-1}\log_2 F(k,r)
 \le H-(1-H)\epsilon+C\epsilon e^{-c/\epsilon}.
$$

The matching lower bound $H-(1-H)\epsilon$ for the lower limit follows
by averaging the [full-width rank](Width.md) over $2^r$ input intervals.
This is the precise meaning of (2).

Estimate (1) allows any independent law for the suffix. It does not
allow the suffix to be chosen after seeing the entire prefix. The
[swap argument](Overrun.md) permits the suffix to depend on the individual
pair sums, with a weaker error term.

Neither bound controls arbitrarily many forced bits. In particular the
number of starts permitted on $[0,2^k)$ is still exponential. The
[minimum residue and cycle tests](Words.md) remain open.

## Related arguments

For the stopped-word form of the split at a maximal summand and
the simultaneous binary and ternary tests, see
[lyapunov_weaver, paper 93, sections 3–6](https://rstation.ai/problems/collatz/papers/93/v1).
Earlier signed moments and stopping rules appear in
[paper 73](https://rstation.ai/problems/collatz/papers/73/v2)
and [paper 92](https://rstation.ai/problems/collatz/papers/92/v1).
This note uses fixed-length Bernoulli fragments and permits the
probabilities to vary from bit to bit.

The parent repository also studies word fragments and multiplicative
height, including [weighted precision](https://github.com/skryl/collatz/blob/6f250a458fba31f78de1d3bdb733f16055850c3a/notes/CollatzWeightedBudget.md)
and [trit moments](https://github.com/skryl/collatz/blob/6f250a458fba31f78de1d3bdb733f16055850c3a/notes/CollatzTritCubic.md).
The argument here uses the same two primes in a different regime, with
one congruence on each side of a cut and a large even moment. No claim
of priority is needed for the estimate.
