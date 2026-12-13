# The exact rate just past the last free bit

Let $T$ be the shortcut Collatz map. Let $p=\log_3 2$ and
$H=-p\log_2 p-(1-p)\log_2(1-p)=0.9499555\ldots$.
For a block $I$ of $2^k$ consecutive nonnegative integers, look
at the first $k+r$ steps of $T$. The first $k$ parity bits are free.
The remaining $r$ depend on the carry and the location of the block.

**Theorem.** Fix $0<\epsilon<1/256$ and set $r=\lfloor\epsilon k\rfloor$.
For every such interval $I$,

$$
 \log_2 F_I(k,r)=Hk-(1-H)r+o(k), \tag{1}
$$

uniformly in $I$, where $F_I$ can be any of these four quantities.

1. The number of inputs with at least $p(k+r)$ odd steps.
2. The number satisfying the same lower bound on odd frequency at
   every nonempty prefix. These are the safe inputs.
3. The number staying at or above their start through all $k+r$ steps.
4. The number of distinct endpoints of the inputs in item 3. This is
   the rank over any field of the live input-to-height matrix.

In particular, for the survival contraction in the [README](../README.md),

$$
 \lim_{k\to\infty}\frac{\log_2 Z(k+1,k+\lfloor\epsilon k\rfloor)}{k}
       = H-(1-H)\epsilon .
$$

This is an equality of exponential rates at each fixed $\epsilon$ in
the stated range. The subexponential factor is undetermined. In
particular the result guarantees exponentially many surviving inputs
at these times. It is compatible with every fixed input eventually
dropping. It does not imply or refute the Collatz conjecture.

**Status.** This is a paper proof. The two arithmetic ingredients are
the [simultaneous modular projections](MixedMoments.md) and the
[bounded high moments](HighMoments.md). For the lower bound we use
[steering by sparse edits](Uniform.md). Those notes identify the
individual Lean proofs and finite certificates. The spacing step
uses the Subspace Theorem and gives no practical value of the
threshold in $k$.

For related **upper** bounds at longer proportional delays, see
[Rohit Kumar Jha, Counting integers with long Collatz stopping times](https://doi.org/10.5281/zenodo.25041963)
and [Weaver and Wren, paper 110](https://rstation.ai/problems/collatz/papers/110/v1).
Here the delay is small enough to match the upper and lower exponents
on every translate.

## 1. The cost of seeing a fragment

In the rest of the proof the unconditioned parity bits are independent
Bernoulli$(p)$. For a word of total length $N=O(k)$ let $s_i$ count
the ones before position $i$. The normalized input phase is

$$
 \phi\equiv -2^{-N}\sum_{i:w_i=1}2^i\overline{3^{s_i+1}}\pmod1,
$$

where the inverse is taken modulo $2^N$. We also use the contribution
to $\phi$ of a single block with fixed preceding count.

Consider a fragment of length $t\asymp k$ starting at position $A$.
Partition by the shape from [MixedMoments, section 1](MixedMoments.md).
For each shape let $P$ be the trigonometric polynomial of the affine
offset with **unnormalized** word probabilities. Its scale is
$L=2^a3^q\ge 2^t$ for a binary prefix of length $a$ and a suffix
with $q$ ones. The symbol $q$ in this section is a count of ones.

The order-256 moment now satisfies

$$
 \int_0^1 |P(\theta)|^{256}\,d\theta\le \frac4L. \tag{2}
$$

Indeed an offset-sum collision on this shape implies both congruences
from [MixedMoments, section 2](MixedMoments.md). The first is a
collision of sums of 128 decoded prefixes on each side, modulo $2^a$.
The second is the corresponding collision of 128 reversed gap series
on each side modulo $3^q$. After passing to the congruences drop the
shape restrictions and extend the reversed suffixes by independent
Bernoulli$(p)$ bits. The first $q$ gaps already existed on the original
event. The two relaxed events depend on disjoint random inputs.
Their probabilities are $A_a/2^a$ and $A_q/3^q$ in the respective
bases in [HighMoments](HighMoments.md), hence at most $2/2^a$ and
$2/3^q$. This also covers zero lengths.

Let $S$ count the ones in the full word through this fragment and
assume $3^S\ge 2^t$. For $0\le h<2^t$ the sampled phases are
$\theta_h=h\overline{3^S}/2^{N-A}$, using inversion modulo $2^{N-A}$.
The [spacing and sampling estimates](MixedMoments.md) apply since
$N-A\ge t$. For every fixed $\zeta>0$, for all sufficiently large $k$,

$$
 \sum_{0\le h<2^t}|P(-\theta_h)|^{256}
       \le 4(2^{\zeta t}+4\pi\cdot256 t).
$$

The bound is $2^{o(k)}$ by letting $\zeta$ decrease to zero after
taking the upper limit in $k$. The estimate is uniform for the finitely
many blocks and the polynomially many shapes here.

For $b$ disjoint fragments of length $t$ fix the exterior bits and
the shape of each fragment. Then the count shifts are fixed, so
the Fourier transform of this unnormalized measure factors up to
unit phases. If each sample satisfies the count condition, Hölder
yields for $\alpha=1,2$ and $\alpha b\le256$

$$
 \sum_{h<2^t}\left|\prod_{i=1}^b P_i(-\theta_{i,h})\right|^\alpha
       \le 2^{t(1-\alpha b/256)+o(k)}. \tag{3}
$$

Use exponent $256/\alpha$ on each factor and the remaining weight on
the constant one. For either norm we may sum over the shapes at cost
$2^{o(k)}$ by the triangle inequality, since $b$ is fixed. The
exterior is averaged using its actual probability. Restrictions on
counts that are determined by the fixed shapes and exterior are allowed.

## 2. The upper bound

Set $N=k+r$ and $t=r$, so $N\ge257r$. Write $G_j$ for
$3^{s_j}\ge2^r$. Split into three classes to provide a large enough
count even for the terminal-only statistic.

* On $G_{2r}$ take 256 length-$r$ fragments beginning at $r$.
  The count condition holds at the end of the first and every later
  fragment. The restriction $G_{2r}$ is determined by the exterior
  and the first shape. Equation (3) with $\alpha=1$ gives a sum of
  absolute Fourier coefficients at most $2^{o(k)}$.
* On $G_{4r}\setminus G_{2r}$ fix the first $4r$ bits and use 253
  fragments starting there. The loss in (3) is $2^{3r/256}$. The
  initial event has mass at most
  $2^{pr}(1-p/2)^{2r}\le(2\cdot0.7^2)^r$
  by Markov's inequality on $2^{-s_{2r}}$. This absorbs that loss,
  since $0.98\cdot 2^{3/256}<1$.
* The failure of $G_{4r}$ has probability at most
  $2^{pr}(1-p/2)^{4r}\le(2\cdot0.7^4)^r<2^{-r}$.

The [Fejér interval bound](Overrun.md) on the first two classes
divides the sum of absolute coefficients by $2^r$ up to a constant.
The proof applies to subprobability measures by homogeneity. It follows
that the probability the input residue lies in any particular run of
$2^k$ consecutive residues modulo $2^N$ is at most $2^{-r+o(k)}$.

On $I$ each residue occurs at most once. A word with $s_N\ge pN$ has
probability at least $2^{-HN}$, since $p>1/2$. The same holds up to
a constant factor for surviving inputs at least $N$, by
[the band bound](Cuts.md), which gives $3^{s_N}\ge2^{N-1}$.
The possible $N$ small inputs are negligible. Therefore the upper
bound for all four quantities is $2^{HN-r+o(k)}$.

## 3. Low entropy loss for both labels

Use the notation of [Uniform, sections 1–2](Uniform.md). Choose an
arbitrarily small **constant** $\eta>0$ after fixing $\epsilon$,
put $\tau=\lceil\eta r\rceil$ and let

$$
 j_0=40\tau,\quad N=k+r+j_0,\quad W=2^{k-2},\quad
 M=3^\ell,\quad L=\ell+1,
$$

where $M$ is the least power of three at least $100\cdot2^N/W$.
The word $UAB$ has exactly $L$ ones in $U$, and $A,B$ split the
remaining length as evenly as possible. Write
$t=\lceil\log_2 M\rceil=r+40\tau+O(1)$.
The typical part of $U$ has length $d_0$ nearest to $(L-32\tau)/p$,
so both $A$ and $B$ have length $k/2+O(\tau+1)$.
As $\epsilon<1/256$, each can supply 128 disjoint fragments of length
$t$ once $\eta$ is sufficiently small and $k$ sufficiently large.
Every preceding count is at least $L$, with $3^L\ge 2^t$.

For either block, fix its preceding count as in the construction
and first use an unconditioned product law inside it. Write $\phi$
for its phase and $\mu$ for the law of $\lfloor M\phi\rfloor$.
For an independent copy $\phi'$,

$$
 \sum_x\mu(x)^2\le\Pr(\|\phi-\phi'\|\le1/M).
$$

The arc on the right can be covered by four arcs of length $2^{-t}$.
The absolute Fourier coefficients of the difference are
$|\mathbb E\,e(h\phi)|^2$. By (3) with $b=128$ and $\alpha=2$,
their sum for $0\le h<2^t$ is $2^{o(k)}$. Fejér's bound gives

$$
 \sum_x\mu(x)^2\le M^{-1}2^{o(k)}.
$$

Conditioning on the typical set costs only a polynomial factor on
each copy. For the resulting label law, again denoted $\mu$, Jensen's
inequality yields

$$
 D(\mu\Vert{\rm unif})\le \log\left(M\sum_x\mu(x)^2\right)=o(k).
$$

The preceding count for $B$ uses the prescribed total of $A$.
After conditioning the two independent typical blocks, the labels
are independent. Each satisfies the entropy requirement
$D\le\eta^6 r$ in [Uniform](Uniform.md) for all sufficiently large
$k$ at fixed $\eta,\epsilon$.

## 4. The lower bound

The trit corrections, predetermined cut, coupling and multiplicity
bounds of [Uniform, sections 3–7](Uniform.md) now apply unchanged.
They use only this entropy requirement and the typical block sizes.
The resulting lower bound for the logarithm of the safe count in
any interval is

$$
 Hk-(1-H)r-O\big(\eta r\log(1/\eta)\big)-o(k).
$$

The constant in the first error is bounded as $\eta$ decreases.
Rank loses only a polynomial factor by
[`range_rank_lower`](../Collatz/Window.lean). The error is uniform in the
interval. Divide by $k$, take the lower limit, and then send $\eta$
to zero with $\epsilon$ fixed. This proves (1) for every quantity
listed above.
