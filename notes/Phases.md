# Cancellation inside a prescribed part of a binary word

The estimates in [HighMoments](HighMoments.md) pay for summing over
frequencies. Here we pay for the remaining polynomial losses using
a separate part of the word. All estimates in this note are on paper.
The inputs are the fixed-place Subspace Theorem and elementary
probability. The constants are ineffective.

The proof uses the arithmetic triangles in [Tao's Syracuse analysis](https://arxiv.org/abs/1909.03562)
and in particular the count crossing, random residue at the crossing,
and visits to a band below a boundary in
[Weaver and Wren, paper 90](https://rstation.ai/problems/collatz/papers/90/v1)
and [paper 91](https://rstation.ai/problems/collatz/papers/91/v1).
Here we work before conditioning, allow two directions, and use an
ineffective bound on the length of **each** possible run. We give
the proof since we need the estimate on a short part of the word
even when we keep all the exterior bits.

[Resonance.lean](../Collatz/Resonance.lean) checks the integer
transition at two small phases, accumulation along a run and the
cleared-denominator identity used at a crossing. The analytic
estimates below do not follow from these identities alone.

## 1. The walk and its Fourier phase

Let $p_*=\log_3 2$. Fix a compact interval of probabilities in $(0,1)$.
Let $w_1,w_2,\ldots$ be independent bits of common mean $p$ in this
interval. Choose one of the rows

| Direction | $B$ | $a$ | Decrease $U$ | Increase $V$ | Allowed $p$ |
| --- | ---: | ---: | ---: | ---: | --- |
| Forward | 2 | 3 | 1 | $w$ | $p\ge p_*$ |
| Reverse | 3 | 2 | $w$ | 1 | $p\le p_*$ |

Write $D_j=D_0-\sum_{i=1}^j U_i$ and $C_j=C_0+\sum_{i=1}^j V_i$.
Let $b$ be a nonzero integer. Let $r_j$ be the centered integer
representative in $(-B^{D_j}/2,B^{D_j}/2]$ of

$$
 b a^{-C_j}\pmod{B^{D_j}}.
$$

Call position $j$ **good** if $|r_j|>B^{D_j}/8$. The test at
position $j$ uses the first $j$ bits, before reading bit $j+1$.

**Lemma.** Fix $K>1$, $A>0$ and $0<\lambda<1$. On a stretch of $m$
positions $0,\ldots,m-1$ suppose throughout that

$$
 n/K\le m\le Kn,\qquad n/K\le D_j\le Kn,\qquad 0\le C_j\le Kn.
$$

Assume the bounds for every possible bit sequence up to and including
the last update. There is $c>0$ such that, uniformly for
$1\le |b|\le 2^{cn}$, the number $G$ of good positions satisfies

$$
                    \mathbb E\lambda^G\ll n^{-A}.                 \tag{1}
$$

The constants may depend on the fixed interval, $K,A,\lambda$.
In particular, $c$ is allowed to decrease when $A$ is increased.

## 2. A uniform cap on a valuation

Fix any small constant $\delta>0$. We can choose $c>0$ so that for
every possible vertex and all sufficiently large $n$,

$$
 r_j\ne0,\qquad v_a(r_j)\le\delta n.                             \tag{2}
$$

Take $c<\min\{1/(2K),\delta/2\}$. The first claim follows since
$B^{D_j}>|b|$. Write $X=a^{C_j}r_j$, $Y=b$. If $X=Y$ the second
claim follows from $|b|\le2^{cn}$. Otherwise use the coordinate
forms at infinity and at $a$, and the forms $X-Y,Y$ at $B$.
Their product of local absolute values is at most

$$
 |r_j|\,|b|\,a^{-v_a(r_j)} B^{-D_j}.
$$

If the valuation exceeds $\delta n$, this is exponentially small
in $n$, while the height is at most $2^{O_K(n)}$. Dividing the
coordinates by their gcd cannot increase the product. The fixed-place
[Subspace Theorem, Theorem E](https://annals.math.princeton.edu/wp-content/uploads/annals-v165-n2-p04.pdf#page=9)
therefore puts the exceptional pairs on finitely many rational lines.
But $|X/Y|\ge B^{D_j}/|b|-1$ tends to infinity and $Y\ne0$.
This proves (2), also for negative $b$.

At two successive positions which are both bad,

$$
 a^{V_{j+1}} r_{j+1}= r_j.                          \tag{3}
$$

Indeed the difference vanishes modulo $B^{D_{j+1}}$ and its absolute
value is at most $(a+B) B^{D_{j+1}}/8<B^{D_{j+1}}$. The decrease
in the conductor enters this size bound through
$B^{D_j}=B^{U_{j+1}}B^{D_{j+1}}$. Thus each such step
uses up $V_{j+1}$ factors of $a$ in the current representative.

## 3. One interval with a long bad run

Divide the stretch into $M$ successive intervals of lengths differing by
at most one, with $M$ a fixed positive integer. We prove a bound
$O_M(n^{-\gamma})$ for the conditional expectation of $\lambda$
to the number of good positions in each interval, uniformly given the
past. The positive $\gamma$ will be independent of $M$.
Choose $\delta$ in (2) much smaller than the minimum mean of $V$
divided by $KM$, for example one hundredth of that quotient.

If the first half of this interval has more than $\log n$ good
positions, the discount is at most $n^{\log \lambda}$.
Otherwise there is a bad run of length $\gg_M n/\log n$.
Except with probability $O_M(n^{-10})$, every subinterval of
$\lfloor n^{2/3}\rfloor$ steps in the interval has sum of the
$V_i$ greater than $\sqrt n$. This follows by a union bound and
the binomial lower tail, and is automatic when $V_i=1$.
By (3), a bad position with $v_a(r_j)\ge\sqrt n$ then occurs
in the first half.

Use the **first** such bad position as a stopping time. The preceding
run argument only bounds the contribution if there is no such time.
We impose no restrictions on the future after stopping. Reset the
indices to zero there. Write $r_0=a^v u$ with $a\nmid u$ and
$\sqrt n\le v\le\delta n$. For the subsequent independent bits put

$$
 L_i=\sum_{t=1}^i U_t,\quad P_i=\sum_{t=1}^i V_t,\quad
 \tau=\min\{i:P_i=v+1\},\quad q=\left\lfloor\tfrac12\log_a v\right\rfloor .
$$

There is room left for $\tau+q$ further positions except with probability
$O_M(n^{-10})$, by the choice of $\delta$ and the same binomial tail
bound. For estimates we can extend the independent bits indefinitely
and discard the exceptional cases before using the phases.

The continuous part of the phase has logarithmic size

$$
 Z_i=\log(8|r_0|/B^{D_0})+L_i\log B-P_i\log a.
$$

This walk starts at or below zero and has nonpositive drift. Before
$\tau$, the phase is congruent modulo one to
$r_0 B^{L_i}/(a^{P_i} B^{D_0})$ because $P_i\le v$.
In particular every visit to $0<Z_i\le\log3$ before $\tau$ is good.
This assertion still holds after any earlier exit from that band.

## 4. Crossing with a small continuous part

First suppose $Z_\tau\le-10\log(v+1)$. For $0\le j<q$ put
$L'_j=L_{\tau+j}-L_\tau$, $P'_j=P_{\tau+j}-P_\tau$.
The phase $r_{\tau+j}/B^{D_{\tau+j}}$ is congruent modulo one to

$$
 \frac{u}{a^{1+P'_j} B^{D_{\tau+j}}}
       +\frac{[\xi B^{L'_j}]_{a^{1+P'_j}}}{a^{1+P'_j}},
 \qquad
 \xi=[-u B^{-D_0+L_\tau}]_{a^q}.                                 \tag{4}
$$

Here $[z]_m$ is the least nonnegative residue and powers with
negative exponents are evaluated by modular inversion. To see (4),
multiply its right side by $B^{D_{\tau+j}}$. The numerator after
clearing the remaining denominator is divisible by $a^{1+P'_j}$,
and the resulting integer is $u a^{-(1+P'_j)}$ modulo
$B^{D_{\tau+j}}$. This agrees with the defining residue since the
initial representative reduces to the same value at lower precision.
The first summand in (4) has magnitude $e^{Z_{\tau+j}}/8=o(1)$,
as $q\log3<\log v$.

The unrestricted law of $L_\tau$ is either the number of trials to
get $v+1$ successes or a binomial count in $v+1$ trials. In either
case its largest atom is $O(v^{-1/2})$ and an interval of length
$O(\sqrt{v\log v})$ contains all but $O(v^{-3})$ of its mass.
For the first law, an atom at $t$ is $p$ times the probability of
$v$ successes at $t-1$, and the two tails are binomial tails.
These estimates are uniform on the compact parameter interval.

The multiplicative order of $B$ modulo $a^q$ is at least $a^q/4$,
as shown in [HighMoments, section 3](HighMoments.md).
Thus within this central interval the mass of each possible seed
$\xi$ is $O(\sqrt{\log v}/a^q)$. The bits after $\tau$ have their
original law independently of the seed. For an upper bound on the
discount in the present case we may now drop the restriction on
$Z_\tau$ after retaining only the second summand of (4) as a test.

Except with probability $O(v^{-\gamma_1})$ for some $\gamma_1>0$,
$P'_{q-1}\gg q$ by the binomial lower tail. Fix the future bits
with this property. At the first indices with $1+P'_j$ equal to
$4,8,12,\ldots$ up to $1+P'_{q-1}$, test whether the second
summand in (4) lies in $[1/4,3/4]$. Each success gives a good
position for large $v$. For a uniform seed, conditional on the
previously read low digits, four new digits are uniform and their
images under multiplication by the unit $B^{L'_j}$ occupy an
equally spaced grid of $a^4$ points. The conditional probability of
success is at least $1/3$. Consequently the expected discount under
a uniform seed is at most

$$
       (1-(1-\lambda)/3)^{\lfloor(1+P'_{q-1})/4\rfloor}.
$$

The factor $O(\sqrt{\log v})$ for the true seed and the discarded
tails still give a bound $O(v^{-\gamma_2})$ for a $\gamma_2>0$.

## 5. Crossing with a larger continuous part

It remains to handle $Z_\tau>-10\log(v+1)$. On this event the
probability of every stopped word under $p$ is at most twice its
probability under $p_*$, for all sufficiently large $v$.
Indeed if the word has $t$ bits and $z$ ones, then $t\ge v+1$.
In the forward direction $z\le p_* t+O(\log v)$ and $p\ge p_*$.
In reverse $z\ge p_* t-O(\log v)$ and $p\le p_*$.
The likelihood ratio for a word is
$(p/p_*)^z((1-p)/(1-p_*))^{t-z}$. On the side of $p_*$ opposite
to $z/t$ it is at most one. Otherwise its maximum is attained at
$z/t$, and Taylor expansion of binary relative entropy bounds it by
$\exp(O((\log v)^2/t))$. We need only events up to $\tau$ here.

Under $p_*$ the increments of $Z$ are centered, bounded by $\log3$
in magnitude, and have positive variance. Let $T=(v+1)/p_*$ forward
and $T=v+1$ in reverse. Except with probability $O(T^{-3})$,

$$
 |\tau-T|\le T^{3/4}.
$$

This follows by binomial tails forward and is automatic in reverse.
Put $t_0=\lfloor T-2T^{3/4}\rfloor$. Consider two possibilities.

* If the walk has crossed above zero by $t_0$, each upward crossing
  lands in $(0,\log3]$. Starting at the first crossing, ask for
  $\lceil\log v\rceil$ more alternating downward and upward passages,
  where downward means reaching a nonpositive point. They fit within
  $\lfloor\sqrt T\rfloor$ steps except with probability
  $O((1+\log v)^{3/2}T^{-1/4})$. To check this, allow each passage
  $\lfloor\sqrt T/(2\lceil\log v\rceil)\rfloor$ steps. Each starts
  within $\log3$ of zero. Its failure probability is $O(m^{-1/2})$
  for an allowance of $m$ steps by the fixed-barrier estimate in
  [Width, section 1](Width.md), applied to the walk or its negative
  after rescaling. Use the strong Markov property at the crossings
  and a union bound. On success at least $\lfloor(\log v)/2\rfloor$
  positions before $\tau$ are good. All passage estimates are under
  the unrestricted centered law, before intersecting with the event
  about $\tau$.
* Otherwise $Z_{t_0}\le0$. Over the next $4T^{3/4}$ steps the
  maximal absolute displacement is at most $T^{7/16}$ except with
  probability $O(T^{-3})$, by Hoeffding's inequality and a union
  bound. Thus $Z_{t_0}\ge-10\log(v+1)-T^{7/16}$ in the case under
  consideration. This interval for $Z_{t_0}$ has probability
  $O(T^{-1/16})$ by the maximal binomial atom estimate. Its lattice
  spacing is $\log3$ in either direction.

These two bounds show that the late contribution is also
$O(v^{-\gamma_3})$ for some $\gamma_3>0$. One can first restrict to
the stopped event of few good positions and the late inequality,
transfer it to $p_*$, then use the two estimates. This avoids any
change of law on bits after $\tau$.

## 6. Multiplying the discounts

All savings in sections 3–5 are positive powers of $n$ because
$v\ge\sqrt n$. Their exponents depend only on the parameter
interval and $\lambda$. Thus the conditional estimate
$O_M(n^{-\gamma})$ holds for each interval for some $\gamma>0$
independent of $M$. Choose $M>A/\gamma$, then $\delta$ as in
section 3 and $c$ as in section 2. Iterating conditional expectation
over the intervals proves (1). No independence of the starting
representatives of different intervals is required.
