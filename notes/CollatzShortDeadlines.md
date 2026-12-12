# How a short Collatz window changes the deadline test

Write $C,T$ for the ordinary and shortcut Collatz maps. Test for a
first visit to one, including time zero. The three clocks below
are the number of ordinary steps, shortcut steps or odd inputs
before arrival. Write $h$ for the natural density of the visiting
set. As in [the Gaussian law](CollatzGaussianClocks.md), let
$$
 x=\log_2 X,\qquad \alpha=\log_2 3,\qquad d=1-\alpha/2
$$
and use the appropriate center and standard deviation per unit
of $x$ and $\sqrt x$ respectively.

| Clock $\tau$ | $c$ | $\sigma$ |
|---|---:|---:|
| Ordinary | $3/(2d)$ | $(1+\alpha)/(2d^{3/2})$ |
| Shortcut | $1/d$ | $\alpha/(2d^{3/2})$ |
| Odd inputs | $1/(2d)$ | $1/(2d^{3/2})$ |

On failure each clock is infinite. Take $n$ uniform on the
positive integers through $X$, and put
$$
 a=\log_2 D,\qquad a\to\infty,\qquad a=o(\sqrt x),\qquad
 \Gamma_0=\frac{d}{\kappa-\alpha},
$$
where $\kappa$ is the [optimal inverse cost](CollatzEarlyRange.md).
Let $\phi,\Phi$ be the standard normal density and distribution
function. Define
$$
              V(u)=\frac{\Phi(\sqrt2u)}{\sqrt\pi}-\phi(u)\Phi(u).
$$

## 1. The first correction

**Theorem.** For any of the three clocks, uniformly in the integer
deadline $k$ with $u=(k-cx)/(\sigma\sqrt x)$,
$$
 \Pr\{\tau(n)>k,\ \min_{0\le i<D}\tau(n+i)\le k\}
   =\frac{2\sqrt d\,a}{\sqrt x}
       \left(\Gamma_0 h(1-h)V(u)+\frac{h\phi(u)}2\right)
                         +o(a/\sqrt x).                            \tag{1}
$$
Thus the fraction of missed windows equals the observed single-start
miss fraction minus (1). The single-start Gaussian limit alone
does not supply the requisite precision on that baseline.

The probability that the deadline decides differently for at least
two members of the window is
$$
       \frac{2\sqrt d\,\Gamma_0 a}{\sqrt x}
            \big(2h(1-h)V(u)+h\phi(u)\big)+o(a/\sqrt x).             \tag{2}
$$
In particular the correction persists at a fixed finite $u$ even
if $h=1$. When $u\to+\infty$, (1) reduces to the
[unlimited-time estimate](CollatzShortWindows.md), and when
$u\to-\infty$ it is $o(a/\sqrt x)$. The correction is relative
to the short-window scale. At a moving extreme deadline it need
not be a relative error bound on the gain itself.

## 2. Changes in exact first clocks and in eventual outcomes

The exact record of a start is its triple of finite first clocks
or a single symbol $\dagger$ on failure. Let $B$ denote the event
that the window has more than one record. Then
$$
                  \Pr(B)=
    \left(2\sqrt{d/\pi}\,\Gamma_0 h(2-h)+o(1)\right)\frac a{\sqrt x}.
                                                                    \tag{3}
$$
In the coefficient, the contributions from a change of eventual
outcome and from different finite clocks without a change of
outcome are obtained by replacing $h(2-h)$ with $2h(1-h)$ and
$h^2$, respectively.

There is a joint description. Put $M=\lceil44\log D\rceil$, where
$\log$ without a subscript is natural. Write $q_i(t)$ for the odd
count in the first $t$ shortcut steps from $n+i$ and set
$$
                     z_i=\frac{q_i(M)-(M-a)/2}{a}.
$$
Sort the members by $z_i$, breaking ties by index. On $B$, let
$U_X$ be the coordinate of the first member whose record differs
from the first record in this order. With probability tending to
one conditional on $B$, the first and last records are different.
For any fixed $\varepsilon>0$, also with conditional probability
tending to one, every member with $z_i<U_X-\varepsilon$ has
the first record and every member with $z_i>U_X+\varepsilon$
has the last. In fact with conditional probability tending to one
there are exactly two records in the window.

For a finite record use its score $(\tau-cx)/(\sigma\sqrt x)$,
and keep $\dagger$ for failure. In the conditional limit given
$B$, the position $U_X$ and the two endpoint scores have the
following law.

* The position is uniform on $[0,\Gamma_0]$, independently of
  the other variables.
* Draw $s<t$ with joint density
  $\sqrt\pi(t-s)\phi(s)\phi(t)$. Independently keep each coordinate
  with probability $h$ and replace it by $\dagger$ otherwise,
  conditioning the two marks on keeping at least one.

The score description holds jointly for the three clocks, with
identical limiting scores on any given successful record. The
ordering here uses early counts, not the natural order of starts.
The joint description assumes $h>0$, as supplied for the basin
of one by [the density results](CollatzFormalReduction.md).

## 3. A two-coordinate estimate after exposing a prefix

We give details of the transfer from a fixed-scale limit. In
particular, the qualitative error in that limit will be paid only
on surviving edges. The space of scores is
$\mathcal S=[-\infty,\infty]\sqcup\{\dagger\}$ with isolated failure.
Define the finite measure $\nu$ on $\mathcal S^2$ by using
$$
                  (t-s)\phi(s)\phi(t)\,ds\,dt,\qquad s<t,
$$
marking the two coordinates independently as in §2 and discarding
the mass of $(\dagger,\dagger)$ without renormalizing. It has mass
$h(2-h)/\sqrt\pi$. We test this measure on rectangles formed from
intervals and the failure symbol, allowing all endpoint conventions,
finite unions of a bounded number of such rectangles and the whole
space. The finite marginals have no atoms.

First work on the octave $[2^x,2^{x+1})$. Fix
$0<\delta<.005$ and expose $N=\lfloor\delta x\rfloor$ binary
digits. As in [short windows, §3](CollatzShortWindows.md), this
leaves fair digits and a uniform independent suffix $Z$ in an
interval of $H=2^{x-N}+O(1)$ integers starting at $2^{x-N}+O(1)$,
up to $O(2^{N-x})$ error. There is no visit to one through this
prefix since $2^{x-N}>1$.

Order the distinct charged classes after $N$ steps by count.
A class consists of equal counts and equal states on the remaining
suffix. Consider either all adjacent edges in that ordering, an
edge between its extremes, or a single pair. We can restrict to
any subset chosen from the first $M$ bits. On each edge oriented
by increasing count, with charges $p,p+g$, the states are
$$
                 w=3^p Z+b,\qquad 3^g w+c',\qquad
                 0\le b\le3\cdot3^p,\qquad y=x-N+\alpha p.
$$
We estimate the conditional probability of **distinct exact
records** with their ordered scores in a test set $E$. Equal
classes give zero. First suppose $0\le g\le\sqrt x$ and
$|c'|/3^g\le x^{10}$.

By the [two-coordinate progression comparison, §1](CollatzSiblingLoss.md)
we may replace $w$ by a uniform point of $[2^y,2^{y+1})$
at cost $o_\delta(1)$. Here $p\le.01\log_2 H$, and the change
from its comparison interval costs $O(1/H)$. The coupling there
matches each coordinate by **equal charge and state** after
at most $.9\log_2 H$ additional bits. Both states in these lists
start above $H/2$ for large $x$ and so remain above one during
this comparison. The lists extend only to the right of their
initial endpoints. Thus the coupling also preserves first times
in each of the three clocks. The initial charge $g$ on the second
coordinate is the same on both lists.

Apply the [charged finite-system limit, §3](CollatzWindowProfile.md)
on this octave. For the odd clock $P$ it uses the two successful
scores
$$
   \frac{P(w)-y/(2d)}{\sqrt y/(2d^{3/2})},\qquad
   \frac{g+P(3^g w+c')-y/(2d)}{\sqrt y/(2d^{3/2})}.
$$
Its Brownian motions have variance rate one in these units and
start at $0$ and $b_*=2\sqrt d\,g/\sqrt y$. A common survivor
gives the same exact record after adding the prefix costs.
Distinct survivors get independent success marks and, if both
successful, their limiting scores differ almost surely. Thus on
distinct records use the nonmeeting density
$$
       \mathbf1_{s<t}
          \big(\phi(s)\phi(t-b_*)-\phi(t)\phi(s-b_*)\big)          \tag{4}
$$
by reflection, with the marking and deletion convention of $\nu$.
The error is $o_\delta(1)$ uniformly over our parameters and
rectangle endpoints. Indeed one can pass to convergent subsequences
of the bounded initial separation and of the extended endpoints,
and the limiting finite-coordinate distributions are atomless.

The actual two scores in the original sample undergo the same
affine change
$$
                s\longmapsto\sqrt{y/x}\,s+
                           \frac{2\sqrt d\,(p-N/2)}{\sqrt x}.       \tag{5}
$$
For the odd clock this follows by adding $p$ to both charged
counts and using $2d+\alpha=2$. For the other clocks it holds
up to an error tending to zero in probability on finite outcomes.
Indeed on first arrival from $m$,
$$
       \tau_T(m)=\log_2 m+\alpha P(m)+O(\log(P(m)+2)),
             \qquad \tau_C(m)=\tau_T(m)+P(m),
$$
by multiplying step ratios and summing the reciprocals of the
distinct odd inputs. The charged octave scores are tight on
success and $p,N=O(x)$, so the error after scaling is negligible.
The original $m$ has $\log_2m=x+O(1)$. Equivalently one can use
this identity on the shifted octave pair, whose two input logs
are $y+O(1)$ and $y+\alpha g+O(1)$, adding $N$ to both shortcut
clocks. The estimates are uniform even with the possibly large
common shift in (5), by translating the test endpoints before
using the limit.

The density (4) equals $b_*$ times the unmarked density of $\nu$
up to $O(b_*^2)$ in $L^1$, by the integrable second derivative of
$\phi$. Affine scaling by $1+O(\delta)$ and translating by $v$
change the unmarked measure in total variation by
$O(\delta+|v|)$, since its density
$(t-s)_+\phi(s)\phi(t)$ has integrable first derivatives also
with one power of the coordinates. Marking can only contract
these bounds. We obtain the conditional estimate
$$
                   \frac{2\sqrt d\,g}{\sqrt x}\nu(E)                \tag{6}
$$
with absolute error at most
$$
 o_\delta(1)+O\left(
    \frac{\delta g}{\sqrt x}+\frac{g^2+g|p-N/2|}{x}
                     +x^{-5}\sqrt{|c'|/3^g}\right).                 \tag{7}
$$
The last term and the square term cover the trivial bounds
outside the restricted range. An identical class comparison
requires no error.

## 4. Summing errors on the surviving edges

For the full block in the fair experiment let $J_t$ count
charged classes minus one, $G_t=\max q_i(t)-\min q_i(t)$,
and $W_t$ be the sum of $1+\sqrt{|c'|/3^g}$ over adjacent
representatives chosen as in
[short windows, §2](CollatzShortWindows.md). For all
$t\ge C_0 a$, using that note's (3) and (6),
$$
  \mathbb E G_t\ll a,\qquad \mathbb E G_t^3\ll a(t+a^2),
       \qquad \mathbb E(J_t+W_t)\ll a/\sqrt t .                     \tag{8}
$$
The same offset bound at $N$ holds for any list in §3, using
the full class count at $\lfloor N/10\rfloor$ for the contraction.
The representatives can be chosen in the desired subset since
$M<\lfloor N/10\rfloor$ for large $x$. A single arbitrary pair
can also use the two selected representatives. When the full
family is already one class, no edge is required.

The term involving the common shift requires some care.
We claim
$$
           \mathbb E[G_N |q_0(N)-N/2|]\ll a(a+\sqrt N).             \tag{9}
$$
Take $b=\lceil C_0 a\rceil$ and charge the first $b$ steps
trivially. Split the rest at $b,2b,4b,\ldots$, truncating the
last interval. For a centered increment $Z_s$ of the tagged
member over at most $s$ steps from time $s$, one has
$$
   \mathbb E[|Z_s|^{3/2}\mathbf1_{J_s>0}]
                      \ll s^{3/4}\mathbb E J_s\ll a s^{1/4}.
$$
This uses fresh fair bits, and $G_N$ vanishes if $J_s=0$.
Hölder and (8), with $a^2=o(N)$, bound
$\mathbb E[G_N|Z_s|]$ by $O(a N^{1/3}s^{1/6})$. The sum over
these intervals proves (9). For any edge endpoint charge $p$,
$|p-q_0(N)|\le G_N$ and
$\mathbb E G_N^2\le(\mathbb E G_N\,\mathbb E G_N^3)^{1/2}
\ll a\sqrt N$.

For each list $\sum g\le G_N$ and $\sum g^2\le G_N^2$.
Consequently (7) summed over its actual edges has expected
absolute error at most
$$
                   \big(O(\sqrt\delta)+o_\delta(1)\big)
                                  \frac a{\sqrt x}.                \tag{10}
$$
In particular the qualitative error in (7) is multiplied by
$O(a/\sqrt N)$. The implied constant on $\sqrt\delta$ is
absolute. First let $x\to\infty$ and then $\delta\downarrow0$.

## 5. Passing to the early counts

For any subset $I$ selected at time $M$, let $G_t(I)$ denote
its count span and $B(I)$ the event that it contains different
records. Use zero spans and event probability zero for fewer
than two indices. At $N$, the number $R$ of adjacent changes
in its sorted list is at least $\mathbf1_{B(I)}$, which is at
least the indicator of different records on the extreme pair.
Both bounding expectations are given by (6) with mass
$\nu(\mathcal S^2)$ times the same span factor, up to (10).
This also works conditionally on the prefix with errors in
$L^1$. In particular $\Pr(R\ge2)$ is bounded by the same
order as (10).

As in [short windows, §4, (10)](CollatzShortWindows.md),
uniformly over such subsets,
$$
  \mathbb E\left|\mathbb E(G_N(I)\mid n\bmod2^M)-G_M(I)\right|
                              =o(a).                               \tag{11}
$$
Taking conditional expectations therefore gives
$$
 \Pr(B(I)\mid n\bmod2^M)
       =\frac{2\sqrt d}{\sqrt x}G_M(I)\nu(\mathcal S^2)
                                     +o_{L^1}(a/\sqrt x).           \tag{12}
$$
For a pair $i,j$ chosen at $M$ with $q_i(M)\le q_j(M)$, one
can keep the **original orientation** and test for different
records whose scores lie in $E$. The answer in (12) uses
$\nu(E)$ in place of $\nu(\mathcal S^2)$. Indeed
$D_N=q_j(N)-q_i(N)$ has conditional expectation
$q_j(M)-q_i(M)$, and (11) for this pair shows
$\mathbb E(-D_N)_+=o(a)$. Thus reversing any incorrect order
at $N$ costs $o(a/\sqrt x)$ in the main term.

The assertions through (12) pass to the uniform sample through
$X$. Use the octaves with lower logarithms $x-j$ for positive
integers $j\le x/2$, discarding the remaining exponentially small
fraction. Apply the estimate at each octave's own center and
scale, uniformly by the same sequence hypotheses. For each fixed
$j$ the return to center $cx$ and scale $\sigma\sqrt x$
changes the affine factor by $1+o(1)$ and shift by $o(1)$.
All main terms and errors have magnitude $O(a/\sqrt x)$ in
averaged absolute value since $G_M\le M=O(a)$, so geometric
summability suffices. Incomplete periods and rounding are
exponentially negligible. Conditional bounds pass by the triangle
inequality, using each octave's actual posterior weight given
the low bits. The bound on three or more distinct records persists,
since it only uses $R\ge2$ before averaging.

## 6. One transition and the deadline formulas

The [early range theorem](CollatzEarlyRange.md) gives Hausdorff
convergence of the full set of $z_i$ to $[0,\Gamma_0]$ in
probability. Also $z_0\to1/2$ by the single-coordinate binomial
bound. These statements hold after conditioning on $B$ as well.
Indeed (12) with $I$ the whole block and $G_M/a$ bounded gives
(3), and on any exceptional prefix event of probability $o(1)$
it gives joint probability $o(a/\sqrt x)$. By §5 at most two
records occur with conditional probability tending to one.

To obtain the transition description, subdivide $[0,\Gamma_0]$
into $l$ equal intervals. In the list sorted at $M$, retain both
ends and representatives nearest the interior division points,
in order. They split the list into $l$ pieces overlapping at the
selected endpoints. Each piece span divided by $a$ converges
to $\Gamma_0/l$. By (12), conditionally on $B$, the probability
that a fixed piece has two or more records tends to $1/l$.
The probability that its endpoints have different records with
scores in $E$ tends to
$$
                        \frac{\nu(E)}{l\,\nu(\mathcal S^2)}.
$$
The number of mixed pieces is at least one, and its conditional
expectation tends to one. Also a mixed piece without different
endpoint records has vanishing conditional probability. Thus
with conditional probability tending to one the ambiguity is
inside just one piece, and the two scores at its ends are the
two extreme scores for the whole list. Taking $l$ arbitrarily
large proves the joint law in §2. The contribution in (3) for
each type of mark follows from the same law and the bound on
having more than two records.

Let $A$ denote success by the given deadline and $F$ its
complement, so $\dagger$ always belongs to $F$. For a finite
score the test is comparison to $u$. Integration gives
$$
 \begin{aligned}
  \int_{s<t\le u}(t-s)\phi(s)\phi(t)\,ds\,dt
      &=\int_{-\infty}^u(t\Phi(t)+\phi(t))\phi(t)\,dt=V(u),\\
  \int_{s\le u<t}(t-s)\phi(s)\phi(t)\,ds\,dt&=\phi(u).
 \end{aligned}
$$
In particular the joint measures of the two possible changes are
$$
      \nu(F,A)=h(1-h)V(u),\qquad
      \nu(A,F)=h(1-h)V(u)+h\phi(u).                                \tag{13}
$$
Their sum yields (2), since a third record is negligible.
For the gain at the anchor, if the first score belongs to $A$
and the last to $F$, the anchor must lie to the right of the
transition. Given these endpoint marks and scores the limiting
chance is $1/(2\Gamma_0)$, since $z_0\to1/2$. In the other
orientation it is $1-1/(2\Gamma_0)$. This calculation can be
made with joint probabilities even if a mark pattern has zero
mass. The chance the anchor is within $\varepsilon$ of the cut
vanishes as $\varepsilon\downarrow0$ after taking the limit.
Substitution of (13) into (3) now gives (1).
Taking subsequences of $u$ in the extended real line proves
uniformity, because the nonfailure coordinates have continuous
laws with no mass at infinity.

## 7. Fixed or sparse patterns and a two-start test

Let $D\ge2$ with $a=\log_2D=o(\sqrt x)$, now allowing bounded
$D$. Select any deterministic subset $I\subseteq\{0,\ldots,D-1\}$
of cardinality at least two and any anchor $r\in I$. Use independent
fair bits for the limits
$$
 \ell_-=\lim_{t\to\infty}\mathbb E\big(q_r(t)-\min_{i\in I}q_i(t)\big),
 \qquad
 \ell_+=\lim_{t\to\infty}\mathbb E\big(\max_{i\in I}q_i(t)-q_r(t)\big).
$$
Both sequences are nondecreasing by conditional Jensen and sum to the
mean span. Hence the limits exist with
$1\le\ell=\ell_-+\ell_+=L(I)\ll a$ by
[short windows, §2](CollatzShortWindows.md). They are independent
of the deterministic choice of $r$ since all counts have mean $t/2$.

Uniformly over these choices and deadlines,
$$
 \begin{aligned}
  &\Pr\{\tau(n+r)>k,\ \min_{i\in I}\tau(n+i)\le k\}\\
  &\qquad=\frac{2\sqrt d}{\sqrt x}
           \big(\ell h(1-h)V(u)+\ell_-h\phi(u)\big)
                    +o(\ell/\sqrt x).
 \end{aligned} \tag{14}
$$
The analogues of (2) and (3) replace $\Gamma_0 a$ by $\ell$
with error $o(\ell/\sqrt x)$.

Use §§3–4 directly on $I$. The estimates (8) hold with the
leading factor $a$ replaced by $\ell$ in each bound, retaining
$a^2$ inside $t+a^2$. These are the uniform span bounds from
the cited proof. In (9) tag index $r$, again replacing the leading
factor $a$ by $\ell$. Consequently (10) holds on the scale
$\ell/\sqrt x$. At $N$, the number of exact changes minus the
indicator of different records on the extreme pair has expectation
bounded by the same error. The sum of directed changes from $A$
to $F$ on the left of $r$ or from $F$ to $A$ on its right equals
the gain indicator when there is at most one change. Otherwise its
discrepancy is at most twice this excess. The left and right sums
of gaps have expectations differing from $\ell_-$ and $\ell_+$
by at most $O(\ell/\sqrt N)$ in total, by span convergence (3)
of the same reference and monotonicity. Thus (6) and (13) give (14),
and the octave transfer is unchanged.

**An adjacent pair.** In the pair $n,n+1$ let $i_-,i_+$ denote the
two indices ordered by their counts after $m$ shortcut steps,
breaking ties by index. Take any $m=m(X)\to\infty$ with
$m=o(x)$. With $\ell=L(\{0,1\})$ one has
$$
    \sqrt x\,\Pr\{\tau(n+i_+)\le k<\tau(n+i_-)\}
               = 2\sqrt d\,\ell h(1-h)V(u)+o(1).                 \tag{15}
$$
Indeed on each retained octave $m<N$ eventually, and the expected
cost of a reversed order at $N$ is bounded as in §5 by half the
difference of mean spans from $m$ to $N$, now $O(\ell/\sqrt m)$.
The given event uses $\nu(F,A)$ only. The other orientation has
the same formula with $h\phi(u)$ added to $h(1-h)V(u)$.

For instance at $X=2^s$, take $m=\lceil\log_2 s\rceil$ and odd
budget $k=\lfloor s/(2d)\rfloor$. Count anchors passing the test
inside braces in (15). Universal convergence is equivalent to
the liminf of this count times $\sqrt s/2^s$ being zero.
Indeed $V(0)>0$, $\ell\ge1$ and $h>0$, while $h=1$ is
equivalent to convergence by the density theorem. The limit
formula does not settle that arithmetic estimate.
