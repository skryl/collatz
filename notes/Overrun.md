# The first steps after the input runs out

**Status.** This is a paper argument. It uses the $2$-adic and $3$-adic
Subspace Theorem, so the onset of the estimates is ineffective. The
[finite boundary identities](../Collatz/Word.lean) and
[swap formula](../Collatz/Swap.lean) are checked in Lean.
The Fourier and asymptotic steps below have not been formalized.

At time $k$ all $2^k$ parity words are possible on a block of $2^k$
inputs. The next $r$ parities are constrained by the carry. How much
does this reduce the number of surviving rows and their rank?

Put $p=\log_3 2$ and $H=h_2(p)$, where $h_2$ is binary entropy in bits.
Fix a small $\epsilon>0$ and set $r=\lfloor\epsilon k\rfloor$. For an
interval $I$ of $2^k$ consecutive nonnegative inputs consider any of
the following quantities at time $k+r$.

* The number of inputs whose **terminal** slope is at least one.
* The number whose **every prefix** slope is at least one.
* The number still alive, including the additive corrections.
* The rank of the live input-to-output matrix over any field.

Let $F(k,r)$ denote the maximum of the chosen quantity over such $I$.
The four maxima can be attained on different intervals.

**First-order law.** There is an absolute $\beta>0$ such that

$$
 H-(1-H)\epsilon
 \ \le\ \liminf_{k\to\infty}\frac{\log_2 F(k,r)}k
 \ \le\ \limsup_{k\to\infty}\frac{\log_2 F(k,r)}k
 \ \le\ H-(1-H)\epsilon+O(\epsilon^{1+\beta}).
 \tag{1}
$$

In particular both envelopes have the same right derivative $H-1$ at
zero. The upper bound is uniform in the location of $I$, including
$[0,2^k)$. The lower bound is for the maximum over locations. It does
not give a lower bound of this order for the zero continuation.

**Context.** The original repository's
[barrier estimates](https://github.com/skryl/collatz/blob/6f250a458fba31f78de1d3bdb733f16055850c3a/notes/CollatzAdaptiveExcursions.md)
already improve the free-bit exponent for longer fixed horizons and give
much stronger numerical savings there. The question here is the limiting
rate at the moment the free bits run out. The proof goes through a
min-entropy bound for the high binary digits of the inverse parity
permutation under independent, possibly biased, parity weights.

## 1. The distribution of the high bits

Let $N=k+r$, $R=2^r$. Draw the first $k$ parities independently, with
probabilities $p_i$ of a one in $[u,1-u]$ for fixed $0<u\le 1/2$.
Use the disjoint pairs $(0,1),(2,3),\ldots$. Reveal the sum in each
pair and the last bit if unpaired. Call this information the skeleton
$A$. Within pairs of sum one, called active pairs, the orders are
independent conditional on $A$. Each order has probability at least
$u^2$.

Append any fixed $r$-bit parity suffix $v$, and let $x_v$ be the least
input modulo $2^N$ realizing the resulting word. The main estimate is

$$
 \mathbb E_A \max_{v,I} \Pr\{x_v\in I\pmod {2^N}\mid A\}
 \ \le\ 2^{-r+O_u(\epsilon^\beta r)+o(k)}, \tag{2}
$$

where $I$ ranges over circular intervals of $2^k$ consecutive residues
and $\beta=\beta(u)>0$. The limit in $o(k)$ is taken with $\epsilon$
fixed. All constants are uniform in the $p_i$ within the stated range.
Thus even after fixing the pair sums and the entire suffix, the high
input block is typically hard to predict.

This controls the carry as well. Let $s_i$ count the ones before position
$i$, let $s=s_k$ and let $b$ be the height at step $k$ of the least
representative of the first $k$ parities. Write $x_v=x+2^k q$ with
$0\le x<2^k$. At the cut,

$$
 b+3^s q\equiv \operatorname{decode}(v,r)\pmod R .
$$

Given $A$ and $v$, the high part $q$ is a permutation of $b\bmod R$.
Consequently (2) also bounds the expected largest conditional atom of
the carry modulo $R$.

## 2. Which frequencies can evade the swaps?

For a word in time order, interchange 10 and 01 at an active pair
starting at $i$. Calling the associated inputs $x_{10},x_{01}$, the
Lean theorem `swap_residue` gives

$$
 x_{10}-x_{01}\equiv 2^i 3^{-(s_i+1)}\pmod{2^N}. \tag{3}
$$

The inverse here is modular. Indeed the two affine offsets differ by
$2^i3^t$ with $t$ the number of ones after the pair, and the common
coefficient is $3^{s_i+1+t}$. In particular the difference does not
depend on the order in any other active pair, or on $v$.

Write $e(t)=\exp(2\pi i t)$. Fix an ordering of the pairs to define
the intermediate $s_i$ and bits $w_i$. At a pair start $s_i$ is fixed
by $A$. For $0\le m<R$ define centered residues

$$
 z_i=\frac{a_i}{2^{N-i}},\qquad
 3^{s_i+1} a_i\equiv m\pmod {2^{N-i}},\qquad
 -1/2\le z_i<1/2.
$$

By (3) and conditional independence, the modulus of
$\mathbb E[e(m x_v/2^N)\mid A]$ is the product over active starts $i$
of $|1-q_i+q_i e(z_i)|$, where $q_i$ is an orientation probability.
Each active position with $|z_i|\ge\tau$, $0<\tau<1/2$, costs a factor
at most $\exp(-c_u\tau^2)$, by squaring the modulus and using
$\sin(\pi |z_i|)\ge2|z_i|$.

At consecutive positions the congruences defining the residues give

$$
 d_i=2z_i-3^{w_i}z_{i+1}=
 \frac{a_i-3^{w_i}a_{i+1}}{2^{N-i-1}}
 \in\{-2,-1,0,1,2\}. \tag{4}
$$

**Separation on a short interval.** Take $0\le a<b'\le k/2$ with
$s_{b'}-s_a\ge2r$. For all sufficiently large $k$ the string
$(d_i)_{a\le i<b'}$ determines $m$ uniquely. The threshold is uniform
in the interval and bits, for fixed $\epsilon$.

Suppose two different frequencies give the same string. Denote their
differences by $\Delta$ and put

$$
 D=\Delta m,\qquad X=3^{s_a+1}\Delta a_a,\qquad Y=X-D .
$$

We have $0<|D|<R$. By (4),
$\Delta a_a=3^{s_{b'}-s_a}\Delta a_{b'}$. Thus $3^{s_{b'}+1}\mid X$.
By the defining congruence, $2^{N-a}\mid Y$. Both divisors exceed $R$,
so $X,Y$ are nonzero.

Apply the Subspace Theorem to $(X,Y)$ at the places $\infty,2,3$.
At infinity use the forms $X-Y,X$ and at the finite places the two
coordinates. All pairs of forms are linearly independent. Since
$|\Delta a_a|\le 2^{N-a}$, the product of absolute values is at most

$$
 |D|\,|X|\,|X|_2 |Y|_2 |X|_3 |Y|_3
 \le R\,3^{s_a-s_{b'}}\le 2^r 3^{-2r}. \tag{5}
$$

The maximum norm of this integer pair is at most $2^{5k}$.
Consequently (5) is smaller than a fixed negative power of the norm.
One may first divide by the gcd. This does not increase the product
because only primes outside the three places can decrease it on division.
Use, for example, [Adamczewski and Bugeaud, Theorem E, p. 555](https://annals.math.princeton.edu/wp-content/uploads/annals-v165-n2-p04.pdf#page=9).
For primitive integer pairs the projective height is the Euclidean norm,
so the normalized formulation yields finitely many rational lines. But

$$0<|1-X/Y|\le 2^{r-(N-a)}\le 2^{-k/2}.$$

No finite set of lines can accommodate these nonzero differences as
$k\to\infty$. This proves separation.

## 3. Counting exceptional frequencies on many intervals

Here are parameters for keeping the loss in (2) smaller than a fixed
power of $\epsilon$. Let

$$
 \gamma=2u(1-u),\qquad \kappa=-\tfrac12\log(1-\gamma),\qquad
 \eta=e^{-\kappa G/2},\qquad \tau=4^{-(2G+1)},
$$

where $G$ is a sufficiently large even integer. Logs without subscripts
are natural. Assume $\epsilon<1/(4G)$. Partition the initial part of the
word into $J=\lfloor k/(2Gr)\rfloor$ disjoint windows of length $Gr$.
These all lie in the first half of the word. Each window consists of
$r$ groups of $G$ bits aligned to the original pair boundaries.

Call a window usable if it contains at least $2r$ active pairs and at
most $\eta r/16$ groups containing none. Each pair is active independently
with probability at least $\gamma$. Each group is empty with probability
at most $(1-\gamma)^{G/2}=\eta^2$. For large $G$, Hoeffding's inequality
for these independent indicators bounds the probability a window is
unusable by $2\exp(-c_u\eta^2 r)$. By independence across windows, the
probability fewer than $J/2$ are usable is at most

$$2^J (2\exp(-c_u\eta^2 r))^{J/2}
  \le \exp(-c'_u\eta^2 k/G)$$

for large $k$, since $Jr\ge k/(4G)$. All these conditions involve the skeleton alone.

Fix a skeleton meeting the requirements. In a usable window call a
frequency quiet if fewer than $\eta r/16$ active starts satisfy
$|z_i|\ge\tau$. Mark groups with no active pair or with any such large
phase. At most $\eta r/8$ groups are marked. In each
unmarked group choose an active start with $|z_i|<\tau$.

For anchors $i<j$ in adjacent unmarked groups, $j-i\le2G$. By (4),
$2^{j-i}z_i-3^{s_j-s_i}z_j$ is an integer. Its absolute value is less
than one, so it vanishes. In fact
$z_l=2^{l-i}3^{s_i-s_l}z_i$ throughout $i\le l\le j$.
To see this, the difference between the two sides becomes integral
upon multiplication by either $3^{s_l-s_i}$ or $2^{j-l}$, by propagation
from the two ends. These multipliers are coprime. The actual value lies in $[-1/2,1/2)$ and
the proposed value has absolute value less than $1/2$. Thus all the $d_l$ between the anchors
vanish.

With $B$ marked groups, at most $GB+2G(B+1)$ positions are left
uncontrolled, allowing two boundary groups per unmarked run. This is
at most $\eta Gr$ for large $r$. By separation, the number of quiet frequencies in a usable window is therefore at most

$$
 \sum_{i\le\eta Gr}\binom{Gr}{i}4^i
 \le 2^{\delta_G r},\qquad
 \delta_G=G(h_2(\eta)+2\eta). \tag{6}
$$

There are at most $J2^{\delta_G r}$ frequencies quiet in any usable
window. Every other frequency has at least
$J\eta r/32\ge\eta k/(128G)$ active starts with large phase. Its
conditional Fourier coefficient has modulus at most
$\exp(-c''_u \tau^2\eta k/G)$.

## 4. From the spectrum to an interval

Let $y$ be the center of the interval on the unit circle after division
by $2^N$. Throughout that interval, the distance from $x_v/2^N$ to $y$
modulo one is at most $1/(2R)$. For $|t|\le1/(2R)$,

$$
 \left|\sum_{j=0}^{R-1}e(jt)\right|\ge 2R/\pi .
$$

This follows from the sine quotient, with the value at zero obtained by
continuity. Majorize the interval indicator by the squared sum divided
by $(2R/\pi)^2$. Expanding this Fejér kernel, taking expectations and
pairing the positive and negative frequencies gives the bound

$$
 \Pr(x_v\in I\mid A)
 \le\frac{\pi^2}{2R}\sum_{m=0}^{R-1}
       \left|\mathbb E[e(m x_v/2^N)\mid A]\right|.
$$

The right side does not depend on $v$ or $I$. For a good skeleton it is

$$
 \ll J 2^{-r+\delta_G r}+\exp(-c''_u \tau^2\eta k/G).
$$

On the remaining skeletons bound the probability by one. For all
sufficiently large $G$ depending on $u$, the two exponential decay
rates $c'_u\eta^2/G$ and $c''_u\tau^2\eta/G$ are both at least
$e^{-8G}$. This follows directly from $\kappa\le(\log 2)/2$ and the
chosen $\tau$. Choose $G$ to be the largest even integer at most
$\log(1/\epsilon)/16$. Then $e^{-8G}\ge\sqrt\epsilon$ and
$\delta_G\ll_u G^2 e^{-\kappa G/2}\ll_u\epsilon^{\kappa/64}$.
This proves (2), for instance with $\beta=\kappa/64$.

## 5. The derivative

Equation (2) applies in particular to the full word with independent
bits, since the suffix can be averaged after conditioning on the
skeleton. Now take every bit with probability $p=\log_3 2$ of one.
A word with $s$ ones and $N=k+r$ steps has probability

$$
2^{-HN}\exp\big((s-pN)\log(p/(1-p))\big).
$$

All words satisfying $3^s\ge 2^N$ have mass at least $2^{-HN}$.
For true survival with $n\ge N$, [the band estimate](Cuts.md) gives
$s-pN\ge-p$, costing just a constant factor. The smaller starts add at
most $N$ to the count. Input residues in an interval of length $2^k$
are distinct modulo $2^{k+r}$. Hence every one of the four quantities
is at most

$$
N+2^{H(k+r)-r+O(\epsilon^{1+\beta} k)+o(k)}.
$$

For the lower bound, partition $[0,2^{k+r})$ into $2^r$ intervals.
The [width argument](Width.md) gives at least
$c\,2^{H(k+r)}/(k+r)^{3/2}$ safe words with distinct endpoints.
One interval receives at least the average. Its selected inputs count
toward all four tests. This proves (1).

## 6. What follows for actual trajectories?

Fix any sufficiently small positive $\epsilon$ for which the error in
(1) is smaller than half the linear improvement. At $k+r$ steps
the rank and live count for $[0,2^k)$ are at most $O(2^{(H-\delta)k})$
for some $\delta>0$. By monotonicity of live counts this holds at all
longer times. It is still an exponentially growing bound.

The same improvement applies to [parallel families](Escape.md). Indeed
the probability argument permits terminal excess $s-p(k+r)\ge-\xi k$
at an additional cost $\exp(\xi k\log(p/(1-p)))$. Take $\xi>0$ small
enough to retain a strict power saving. For every other start take the
first prefix with $s_i-pi<-\xi k$. On earlier prefixes the normalized
affine offset increases by at most $3^{\xi k}/3$ per step. Thus

$$
T^i(n)\le 3^{-\xi k}2^k+(k+r)/3 < 2^{(1-c)k}
$$

for some $c>0$ and all large $k$. For any one $i$ the images remain
parallel. The bound from [Width, section 4](Width.md) applied at this
smaller scale absorbs the $k+r$ possible times and still saves a power.
A divergent path must therefore satisfy a convergent reciprocal-power
sum at **some exponent strictly below** $H$. The stronger numerical
fixed-time barrier estimates on the original branch can also be used
for this last implication.

These arguments constrain the distribution of the decoded input bits.
They do not force the [least safe residue](Words.md) to grow without
bound, and they do not exclude every nontrivial cycle.
