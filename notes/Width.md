# The cost of keeping the output open

This is a paper proof. The arithmetic inputs are in
[Boundary](../Collatz/Boundary.lean), [Drift](../Collatz/Drift.lean) and
[Survival](../Collatz/Survival.lean). A finite version of the counting
argument is checked in [Width](../Collatz/Width.lean). The asymptotic
estimates here are separate from the Lean verification.

Take the shortcut map $T$ and the survival weight
$W_k(n)=[T^j(n)\ge n\text{ for all }j\le k]$. Consider the matrix

$$
P_k(n,m)=W_k(n)[T^k(n)=m],\qquad 0\le n<2^k,\quad 0\le m<3^k.
$$

The carry bound puts every possible output in this range. Put

$$p=\log_3 2,\qquad H=-p\log_2 p-(1-p)\log_2(1-p)=0.9499555271\ldots.$$

**Theorem.** Over every field, as $k\to\infty$,

$$
\operatorname{rank} P_k\ \asymp\ \sum_{n<2^k} W_k(n)
\ \asymp\ \frac{2^{Hk}}{k^{3/2}}.
$$

Here $\asymp$ means upper and lower bounds by positive absolute constant
multiples. The same order holds for the number of safe parity words.
For $L\ge k$ with $n<2^L$ and the output range enlarged accordingly,
both the rank and survivor count gain a factor $2^{L-k}$ up to constants.

This concerns a specified cut. If a factorization of the input-to-output
matrix passes through a single index of size $D$, its rank is at most
$D$. Thus this cut requires exponentially many possible labels even
though the [low/high input split](Cuts.md) of the scalar survival test
has rank two. This is not a bound on the running time of every method for
computing a scalar contraction.

## Finite bounds checked in Lean

For $k>0$ and $2^k\le 3^s$, the library proves
$\binom{k}{s}\le k(1+\lfloor s/3\rfloor)\operatorname{rank}P_k$.
It counts the words recursively by [Pascal's rule](../Collatz/Ballot.lean)
and [rotates](../Collatz/Rotation.lean) each word at a minimum. The
denominator allows all $k$ possible rotations and the worst possible
fiber diameter. The paper argument below improves the latter loss to a
constant for many words.

On the upper side, for any positive integer $c$ and $2\cdot 3^r<2^k$,
the library proves
$c^{r+1}\sum_{n<2^k}W_k(n)\le c^{r+1}k+(1+c)^k$.
Here Lean counts distinct coordinate rows via their endpoint labels.
The rank interpretation uses the elementary basis-vector observation.

## 1. Counting paths near the critical slope

Given a word of length $k$, let $s_j$ count the ones before time $j$ and
write $S_j=s_j-pj$. A safe word has all $S_j\ge0$. Give the letters
independent probabilities $p$ for one and $1-p$ for zero. This is a
counting device on finite words. No assumption is being made about
independence on a single trajectory.

For $\lambda=\log(p/(1-p))>0$, a word of endpoint $S_k=z$ has probability

$$
p^{s_k}(1-p)^{k-s_k}=2^{-Hk} e^{\lambda z}.
$$

Thus bounded terminal excess gives a counting factor comparable to
$2^{Hk}$ per unit of probability. Positive excess costs an additional
factor $e^{-\lambda z}$ when converting probability back to a count.

We need three elementary estimates for this centered walk. They apply
also to its negative. All logarithms in the barriers below are natural.

**Local estimate.** The probability of landing in any interval of length
one after $m$ steps is $O((m+1)^{-1/2})$. This follows from the maximal
binomial mass by Stirling's formula. The mass at $s_m=\lceil pm\rceil$
is also bounded below by a constant times $(m+1)^{-1/2}$.

**One-sided estimate.** For $u,a\ge0$,

$$
\Pr\{ S_j\ge -u-a\log(j+1)\ (1\le j\le m)\}
\ \ll_a\ (u+1)(m+1)^{-1/2}.
$$

Here are details so the estimate can be used for a slowly changing
barrier as well. Take $m\ge1$, $b=\sqrt m$ and $u\le b$, since the other
case is trivial. Stop at the first breach of the lower barrier, at the
first time $S_j\ge b$, or at $m$, whichever comes first. Write this
bounded stopping time as $\tau$. Independence and mean-zero increments
give $\mathbb E S_\tau=0$ and
$\mathbb E S_\tau^2=p(1-p)\mathbb E\tau$ by summing the stopped
increments of the two martingales.

First take $a=0$. The negative part of $S_\tau$ is at most $u+1$,
so its positive part also has expectation at most $u+1$.
Since $|S_\tau|\le b+1$, the second moment is at most
$2(b+1)(u+1)$. The probability of reaching the upper barrier is at most
$(u+1)/b$. The probability of lasting to $m$ without hitting either
barrier earlier is at most $\mathbb E\tau/m$. These events cover
survival, proving the bound.

For general $a$, reaching step $j$ requires survival through $j-1$ above
the fixed barrier $-u-a\log(j+1)$. The case just proved gives

$$
\mathbb E\log(\tau+1)
=\sum_{j=1}^m \log(1+1/j)\Pr(\tau\ge j)
\ll \sum_{j=1}^\infty\frac{u+1+a\log(j+1)}{j^{3/2}}
\ll_a u+1 .
$$

The expected negative part is therefore $O_a(u+1)$, and
$|S_\tau|\le b+u+1+a\log(m+1)\ll_a b$. The previous argument now
applies unchanged.

**Two ends.** For fixed $a\ge0$, suppose the walk obeys

$$
S_j\ge -u-a\log(1+\min(j,k-j))\quad(0\le j\le k)
$$

and finishes in $[z,z+1)$, where $z\ge-u$. The probability is at most

$$
C_a (u+1)(u+z+2)(k+1)^{-3/2}. \tag{1}
$$

Split into thirds, using $\lfloor k/3\rfloor$ steps at each end.
The first third must survive with allowance $u$. On reading the last
third backwards, the sums $S_{k-i}-S_k$ must survive with allowance
$u+z+1$ under the reversed, negated increments. The two pieces are
independent. Conditional on these increments the middle sum must land
in an interval of length one, so the local estimate contributes the
third factor of order $k^{-1/2}$. Increasing the constant covers $k<3$.

Partition the possible endpoints into unit bins starting at $-u$.
Multiplying (1) by $2^{Hk} e^{-\lambda z}$ and summing the bins shows
that, for fixed $a,u$, the number of such paths is

$$O_{a,u}\big(2^{Hk}(k+1)^{-3/2}\big). \tag{2}$$

## 2. Upper bound on all live inputs

If $n\ge k$ is alive, the Lean theorem `alive_band` at each prefix
gives $2^j\le2\cdot3^{s_j}$. Thus $S_j\ge-p$ throughout. Use (2) with
$a=0,u=p$. Every word occurs at exactly one input below $2^k$. The
remaining $n<k$ contribute at most $k$ rows, which are absorbed by the
bound. This proves the upper bound for the survivor count. It is also an
upper bound for rank.

## 3. Lower bound before and after merging

Fix $s=\lceil pk\rceil$. Every word with this many ones has a cyclic
rotation whose partial sums $S_j$ are all nonnegative. Cut just after a
minimum of the partial sums, using the nonnegative total for the part
that wraps. Each rotated word has at most $k$ preimages. Consequently at
least $\binom{k}{s}/k\gg 2^{Hk} k^{-3/2}$ words are safe at this exact
count. Each gives an alive input.

Some of these inputs might merge at the terminal cut. We will bound the
mean normalized affine error among the safe words in this layer. By the
affine identity it is

$$
E(w)=\frac{B_k}{3^s}
=\frac{1}{3}\sum_{j<k:\ p_j=1}3^{-S_j},
\qquad T^k(n)=\frac{3^s}{2^k}\big(n+E(w)\big),
$$

where $p_j$ denotes the bit at time $j$. Let $F$ be the event of a safe
word with this fixed count. We have $\Pr(F)\gg (k+1)^{-3/2}$ by the
rotation argument and the local lower bound.

For an integer $v\ge0$, the event $F$ with $S_j\in[v,v+1)$ requires
a nonnegative first segment ending in that interval. By (1) this costs at
most $C(v+2)/(j+1)^{3/2}$. The last segment read backwards is a negated
walk staying above $-1$ and ending in $[v-1,v+1)$, since
$0\le S_k<1$. Applying (1) in two bins costs at most
$C(v+3)/(k-j+1)^{3/2}$. The segment conditions are independent. Hence

$$
\mathbb E[E(w)\,1_F]
\ll \sum_{v\ge0}3^{-v}(v+3)^2
\sum_{j=0}^{k-1}\frac{1}{(j+1)^{3/2}(k-j+1)^{3/2}}
\ll (k+1)^{-3/2}.
$$

For the last step split the sum at $k/2$ and bound the longer segment
by a constant times $k^{-3/2}$. The conditional mean is bounded by an
absolute constant. Since all words in $F$ have the same probability, at
least half have $E(w)\le C'$ for an absolute $C'$.

At a common endpoint and a common $s$, the quantity $n+E(w)$ is fixed.
The selected inputs in any fiber therefore lie in an interval of length
$C'$, containing at most $1+\lfloor C'\rfloor$ integers. This proves the
same order of growth for distinct endpoints. Each live row is a standard
basis vector, so the count of these endpoints equals the matrix rank.

For $L\ge k$, each word has $2^{L-k}$ lifts. All safe lifts survive and
the formula for $E(w)$ is unchanged. The same bounded-fiber argument works
over the entire larger input range. The upper bound also picks up at
most that factor. This proves the theorem.

## 4. A consequence for separated trajectories

Let $x$ be any finite family of [parallel starts](Escape.md) and let
$M_k$ be the maximum number of such starts below $2^k$ over all families.
Then

$$M_k\ll 2^{Hk}(k+1)^{-3/2}. \tag{3}$$

This improves the exponent and polynomial factor of the elementary Lean
estimate. We make no matching lower-bound claim for parallel families.

For $1\le j\le k$ let $d_j=D+\lceil 3\log_2(1+\min(j,k-j))\rceil$
with a positive integer $D$ to be chosen. If $S_j<-p d_j$, a start below
$2^k$ has

$$T^j(n)<3^{s_j}2^{k-j}<2^{k-d_j}$$

by the carry bound with the remaining quotient. At most $M_{k-d_j}$
starts can do this at time $j$, since their images are still parallel.
A violation with $d_j\ge k$ is impossible. All other starts lie above
the logarithmic barrier of (2) with $u=p(D+1)$ and $a=3p/\log 2$.
Writing $f(k)=2^{Hk}(k+1)^{-3/2}$ yields

$$
M_k\le C_D f(k)+\sum_{1\le j\le k:\ d_j<k} M_{k-d_j}.
$$

For $d\le k$, $f(k-d)/f(k)\le(d+1)^{3/2}2^{-Hd}$. Each distance from
the nearer end occurs at most twice. Thus the sum of the ratios is at most

$$
2\sum_{m\ge1}(D+\lceil3\log_2 m\rceil+1)^{3/2}
2^{-H(D+\lceil3\log_2 m\rceil)}.
$$

Since $3H>1$, this tends to zero as $D\to\infty$. Fix $D$ making it at
most $1/2$ and induct with a constant at least $2C_D$ and large enough
for $k=0$. This proves (3).

In particular the normalized additive error on an injective trajectory
staying above $X\ge2$ is $O(X^{H-1}(1+\log X)^{-3/2})$ relative to
the terminal height, uniformly over its length. Sum (3) on dyadic shells
with weight $1/x$, then apply the contribution inequality of
[the escape proof](Escape.md). The same bound applies to the distinct
points of a cycle.

## 5. Summability at the critical exponent

For any set $A$ of distinct positive integers having no equal-time
collisions, (3) gives a uniform bound

$$
\sum_{x\in A} x^{-H}\ll 1.
$$

Indeed the contribution from $[2^k,2^{k+1})$ is
$O((k+1)^{-3/2})$. This includes all positive periodic points taken
together. The polynomial factor is essential at exponent $H$.

If $m$ escapes and $s_j$ counts its odd steps, this implies the
additional necessary condition

$$
\sum_{j=0}^{\infty}\left(\frac{2^j}{3^{s_j}}\right)^H<\infty .
$$

To see it, start a tail at $x_i$ above which the bound on additive
distortion in [the escape proof](Escape.md) applies. For $j\ge i$,
$x_j\le C_m 3^{s_j}/2^j$ with a fixed finite $C_m$.
Apply the preceding sum to the distinct values $x_j$.
In particular any infinite safe word whose displayed series diverges
cannot come from an ordinary nonnegative integer. Its residues must be
unbounded. The argument does not treat all infinite safe words, since
many of them have a convergent series.

## What the estimate leaves open

Even an exact count at input width $k$ allows a single fixed integer to
appear in every surviving set. The [minimum-residue test](Words.md)
depends on the position of those entries after undoing the parity
permutation. The rank theorem alone cannot force that minimum to grow.
