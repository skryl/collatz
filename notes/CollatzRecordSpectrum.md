# The Fourier cost of a complete Collatz landing record

[Sparse spectrum](CollatzSparseSpectrum.md) (SS) · [Translation powers](CollatzTranslationPowers.md) (TP) · [Landing records](CollatzLandingVariation.md) (LR)

Take integers $X\ge R\ge1$ with
$$
                      Y=X/R\longrightarrow\infty .
$$
Use a real Hilbert space $\mathcal H$, with no dimension bound.
For every triple of nonnegative integers let $g(n,t,q)$ take values
in its closed unit ball. Require only
$$
       g(n,t,q)=g(Tn,t+1,q+(n\bmod2))\qquad(n>R),                \tag{1}
$$
where $T$ is the shortcut map. Write $f(n)=g(n,0,0)$. Both $g$ and
the Hilbert space can change with $X,R$. In the complexification set
$$
   A(\xi)=\sum_{X\le n<2X}f(n)e(n\xi),\qquad
                 e(t)=\exp(2\pi i t).
$$
The energy measures on $[-1/2,1/2)$ are given in continuous and discrete form by
$$
     d\mu(\xi)=X^{-1}\|A(\xi)\|^2d\xi,\qquad
     \mu\{r/X\}=X^{-2}\|A(r/X)\|^2\quad(r\in\mathbb Z).
$$
Both have mass $X^{-1}\sum_{X\le n<2X}\|f(n)\|^2\le1$.

**Theorem 1.** For each $\epsilon>0$ one deterministic list
$\mathcal R_{X,R}$ of at most $R Y^\epsilon$ integers gives
$$
   \mu\{\lfloor X\xi\rfloor\notin\mathcal R_{X,R}\}=o(1)            \tag{2}
$$
uniformly over these choices. The same list works for both measures.

**Theorem 2.** Follow each start to its first visit to $[1,R]$.
The record consists of the landing site, elapsed shortcut time and
elapsed odd count, with one extra symbol for nonarrival. Use orthonormal
unit vectors for the distinct records. Then $\mu$ is a probability,
and the Shannon entropy of its cell index in bits satisfies
$$
 \log_2 R-O(1)\ \le\ H(\lfloor X\xi\rfloor)\
                      \le\ \log_2 R+o(\log Y).                   \tag{3}
$$
Every list of $o(R)$ cells has mass $o(1)$, uniformly in the list.
The latter conclusion can also be attained by a choice of scalar
labels in $\{-1,1\}$ on the records.

These results concern the complexity of approximating the entire
record function, without prescribing any particular set of times.
In (1) the orthonormal example adds $t,q$ to the remaining costs
on a finite visit and uses the nonarrival vector otherwise.
On the discrete grid, projecting the vector function onto the list in
(2) and taking the nearest record vector recovers the **exact** record
with error probability $o(1)$ under uniform sampling. Indeed distinct
vectors are at distance $\sqrt2$, and the mean squared projection error
is $o(1)$. This uses the Fourier coefficients for the given record
function. It does not provide them or rule out nonarrival.

## 1. Common and independent evolution with charged labels

Use $x=\log_2 Y$, $\alpha=\log_2 3$ and $d=1-\alpha/2$.
Fix $0<\tau<T_0<1$. Take any finite set of shift experiments of
SS §1 with the same $\tau$, replacing its $X$ by $Y$. Thus each
experiment reserves intervals
$$
  0<s_1<u_1<\cdots<s_m<u_m<\tau,\quad
  W=\sum_{i=1}^m (u_i-s_i)/d,\qquad 4W<\tau-u_m
$$
and all times after $\tau$. The list before $\tau$ may be empty.
For experiment $i$ let $E_i$ denote the union of its reserved
intervals **before** $\tau$, let $V_i$ be its random real shift,
$|V_i|\le Y^\tau$, and put $K_i(\xi)=|\mathbb E e(\xi V_i)|^2$.

For $E\subset[0,\tau]$ a finite union of intervals let $B_1,B_2$
start at 0. On $E$ and $[\tau,T_0]$ they follow a common coalescing
Brownian motion, so are independent until meeting and identical
afterwards for the rest of each common stretch. Elsewhere they evolve
independently even from equal positions. Use fresh motions for
successive stretches and variance per unit time $1/(4d^3)$ throughout.
Endpoints between stretches are immaterial.

At depth $V=\lfloor T_0 x\rfloor$ put
$$
 \begin{aligned}
      j(a)&=\max(0,\lfloor V/(2d)+\sqrt x\,a\rfloor),\\
      P(V,j)&=V+\lfloor\alpha j\rfloor,\qquad b(V,j)=3^j2^{-P(V,j)},\\
      \Phi(a,U)&=g(\lfloor b(V,j(a))U\rfloor,P(V,j(a)),j(a)).
 \end{aligned}
$$
Take $U$ uniform real on $[X,2X)$ independent of the motions.
Define
$$
     C(E)=\mathbb E\left\langle
           \Phi(B_1(T_0),U),\Phi(B_2(T_0),U)
                                 \right\rangle .                \tag{4}
$$
This need not have a limit. We claim that for every subfamily $I$,
$$
     \int\prod_{i\in I}K_i\,d\mu=C\Big(\bigcap_{i\in I} E_i\Big)+o(1),
                                                                    \tag{5}
$$
where the empty intersection means $[0,\tau]$. Errors are uniform in
(1) for fixed experiments.

**Marginal estimates.** We detail why the projection argument of
SS §3 works in this setting. At any depth $0\le V'\le V$ the real
inputs to the floor have the form
$$
                    b(V',j)(U+D),\qquad |D|\ll Y^\tau,
$$
at deterministic indices. Their lengths and sizes are comparable to
$X2^{-V'}\ge R\,Y^{1-T_0}$, with density $O(2^{V'}/X)$ for fixed
$D$. Thus all the fresh-bit arguments there work on the scale $x$,
even when $\log R$ is much larger than $x$. In particular we can
use $c x$ fresh bits after a local count step of length less than
$c x$, with $c=(1-T_0)/20$. Throughout these comparisons every state
stays above $R$, since one step can at most halve it. All local steps
in the argument below are chosen sufficiently small for this margin.

In the full marginal integral a change of angular index $j$ by one,
including the associated change in **both** elapsed costs
$(P(V',j),j)$, changes the label with probability $O_{T_0}(x^{-1/2})$.
Indeed spend one or two steps to equalize the first cost, as in
[Window profile](CollatzWindowProfile.md) §2. The two remaining
strides on the common binary suffix then have powers of three whose
exponents differ exactly by the difference of the odd charges.
Their normalized offset is bounded. The
[fair pair estimate](CollatzFairPairProof.md) on $\lfloor cx\rfloor$
bits implies a merger at matching charges with the stated error,
hence equality by (1). Specifically, writing $z=b(V',j)(U+D)$,
the next input is $\lfloor3z/2^e\rfloor$ with $e\in\{1,2\}$.
Condition on the low $e$ bits and fractional part of $z$ and use
the remaining bits, at negligible endpoint cost. With $b'$ odd steps
spent, the two multipliers are $3^{b'}$ and $3$, and the charge
difference is $b'-1$. A bounded integer change in the input at
unchanged costs has the same error bound by the equal-stride estimate.
In particular
$$
 \mathbb E_U\|\Phi(a,U)-\Phi(a',U)\|
                     \ll_{T_0}|a-a'|+x^{-1/2}.                   \tag{6}
$$
The fixed-shift agreement at depth zero also justifies both
Plancherel conventions of SS §3 without division by the variance.
Indeed the energy away from every fixed neighborhood of zero is
$o(1)$ by first differences. Thus real shifts can be rounded on the
grid and the real-line step function can be used on the circle,
as there. The marginal bounds absorb changes by bounded offsets and
the wrap boundary costs $O_I(Y^\tau/X)$. The resulting expression
is the expected inner product at the two inputs
$\lfloor U+\sum_{i\in I}V_{i,r}\rfloor$, $r=1,2$, using independent
shifts in the two copies and across experiments.

**Transitions.** Run the argument of SS §3 and
[Ordinary spectrum](CollatzSpectrum.md) §2 only up to $V$.
At a local step starting at $V'$ and continuing to $V'+v$, write
$D_*=\lfloor v/d\rfloor$. Omit short neighborhoods of all switching
times and zero for now.
The count comparison concerns only the first $D_*$ letters, not the
labels. Inside every reserved set the projected shifts can be dropped
there since their nonnegligible parts become multiples of $2^{D_*}$.
Outside some reserved set SS (5) supplies independent anchors modulo
$2^{3D_*}$ for the replicas, one per replica retained for both
auxiliary shifts. The estimates use $x$ and $Y$ in place of the
exponents and base scale in SS, with the same strict margins.
The longer $U$ interval can only decrease the marginal periodicity
error and the boundary cost of the common auxiliary shifts.
Consequently the empirical box comparison of
[Prefix patterns](CollatzPrefixPatterns.md) §5.4 gives the
corresponding deterministic common or independent Brownian transition
at each step. Here the box probabilities are averaged over the
auxiliary shift and the error tends to zero in $L^2$ over the original
sample **including** the experiment shifts. This is the two-auxiliary-
copy argument there and in SS §3. In particular no independence of
the random shifts at successive steps is required.

For clarity, use TP §2.2 to keep the elapsed costs in the transition.
At a deterministic current index $j$ write
$a=(j-V'/(2d))/\sqrt x$, and let $Q(D_*)$ be the new odd count.
Use boxes of mesh $\delta$ on bounded sets for
$$
                  a+\frac{Q(D_*)-D_*/2}{d\sqrt x}.
$$
If the upper endpoint is $w$, take the new index
$j'=\lceil(V'+v)/(2d)+\sqrt x\,w+x^{.45}\rceil$.
Up to vanishing probability $l=j'-j$ is between the first crossing
count $q$ for binary depth $v$ and $q+\delta\sqrt x+O(x^{.45})$.
The crossing replacement costs $o(1)$ since the intercept at
the crossing is $O(x)$ at equal charges. All adjacent comparisons
from the stopped count through this range cost $O(\delta)+o(1)$
together by TP. The new elapsed cost difference
$P(V'+v,j')-P(V',j)$ is either $\lceil v+\alpha l\rceil$ or one
less. In the latter case the new floor is twice the corresponding
linear floor plus zero or one, so one extra step on that side restores
the elapsed time and the difference of odd charges matches the
difference of ternary exponents as above.
These comparisons give equality outside the indicated errors on
each marginal before selecting any count box. Freezing the lower
inputs under the auxiliary shift costs $o(1)$ per fixed box since
the displacement before flooring is $O(2^{-(\log x)^2})$.
The inner product there is bounded by one, so the empirical box
comparison removes the indicators exactly as for a scalar product of
two bounded labels. At the new depth, replacing representatives by
indices from the independent Brownian transition costs $O(\delta)+o(1)$
by the charged adjacency estimate. Refine the mesh and remove the
compact truncations, using the marginal Gaussian bounds.

For an omitted interval of duration at most $2\zeta$, add just
$\lfloor v/(2d)\rfloor$ to each index. The cost in the marginal
is $O_{T_0}(\zeta^{1/4})+o(1)$ by the variance and adjacent-index
argument in Ordinary spectrum §2, with the same elapsed costs as
above. The finitely many omitted intervals can be shrunk to zero
after the projection. Indeed the limiting pair positions vary
continuously in law under these time changes by Brownian continuity
and the reflection bound on the meeting time from nearby positions.
This suffices uniformly for the varying terminal inner products by
(6) and compact truncation. Finally the shifts at $V$ move the real
arguments by $O(Y^{\tau-T_0})$ and can be dropped. This proves (5).

## 2. A positive decomposition on a finite mesh

Partition $[0,\tau]$ into $n$ consecutive equal intervals. Write
$E_J$ for the union of intervals indexed by $J\subseteq\{1,\ldots,n\}$.
There are nonnegative weights $\omega(S)$ on subsets of the mesh
indices with
$$
        C(E_J)=\sum_{S\subseteq J}\omega(S),\qquad
              \sum_S\omega(S)=C([0,\tau])\le1.                  \tag{7}
$$
Indeed for each interval take an independent random map on the
line which sends one or two starting points to the endpoints of
their common coalescing evolution. One construction starts
independent Brownian drivers at a countable dense set in order of
enumeration, following the earlier path after meeting. Every pair
has the coalescing law, since the two coordinate martingales have
zero covariation until meeting, and thereafter agree. The endpoints
are nondecreasing in the starting point, so extend by right limits.
This gives a jointly measurable map. At deterministic starts the
pair law follows by approximation from above and continuity of the
pair transition probabilities. Independent maps can therefore be
composed at their random outputs.

Compose the maps from zero, followed by a separate independent
common map through the remaining time $T_0-\tau$. Apply $\Phi$ to
the result and the independent $U$, calling the vector $F$.
Treat $U$ and the last map as shared background. If we also share
precisely the maps in $J$ between two copies, the expected inner
product is $C(E_J)$. Equivalently it is the expected squared norm
of the conditional expectation of $F$ given the background and those
maps. For each mesh variable let $P_i$ average over just this
variable. The operators are commuting orthogonal projections in
vector-valued $L^2$. Taking
$$
     \omega(S)=\left\|\prod_{i\in S}(1-P_i)
                           \prod_{i\notin S} P_i F\right\|_{L^2}^2
$$
proves (7).

For any consecutive group $G$ of mesh indices occupying duration $h$,
$$
        \sum_{S:S\cap G\ne\varnothing}\omega(S)
          =C([0,\tau])-C(E_{G^c})
                      \ll \sqrt{h/(T_0-\tau)} .                   \tag{8}
$$
Indeed the difference is half the expected squared distance of
two outputs with maps resampled on that group.
They agree on entry to it. At exit the expected absolute gap of the
motions is $O(\sqrt h)$, and at least $T_0-\tau$ remains in common.
Reflection bounds the probability of still being apart by the
indicated order. The argument also applies at the initial and final
endpoints of the mesh. In particular
$$
                  \sum_S |S|\omega(S)\ll_{\tau,T_0}\sqrt n.        \tag{9}
$$
No regularity of the terminal vector is needed in this argument.

## 3. Universal lists of frequencies

Take $0<\epsilon<1$ and fix $1-\epsilon/8<\tau<T_0<1$.
Write $\ell=\tau/n$. For this mesh use the finite family of all
subsets $J$ satisfying
$$
     1\notin J,\qquad
     W_J=|J|\ell/d<\epsilon/8,\qquad
     4W_J<\tau-\ell\max J,
$$
taking $\max\varnothing=0$. Merging consecutive intervals gives
experiments of §1 with preterminal sets $E_J$.
Uniformly in the terminal vector, the total weight of the subsets
$S$ not belonging to this family tends to zero as $n\to\infty$.
Indeed first discard those meeting the first or last $\lceil h n\rceil$
intervals, at cost $O_{\tau,T_0}(\sqrt{h+1/n})$ by (8). For fixed
small $h>0$ all other failures require $|S|\gg_{\tau,h,\epsilon}n$,
costing $O_{\tau,T_0,h,\epsilon}(n^{-1/2})$ by (9). Take $n\to\infty$
and then $h\downarrow0$.

For each experiment use the same frequency list as SS §4, on
replacing its $X$ by $Y$ but **retaining cell width $1/X$**.
That is, take all cells meeting
$$
           \left|\xi+\sum_j k_j/M_j\right|
                                   \le Y^{-\tau+\epsilon/8},
$$
where $M_j$ are the real spacings in SS §1 for the merged intervals,
$|k_j|\le Y^{w_j+\delta}$ and $w_j$ is the interval length divided
by $d$. Choose $\delta>0$ with $m\delta<\epsilon/8$ for $m$ intervals.
The kernel is uniformly $o(1)$ outside these cells by SS (3).
The number of cells is
$$
       O\left(Y^{W_J+m\delta}(1+X Y^{-\tau+\epsilon/8})\right)
                                 =O(RY^{\epsilon/2}).
$$
Take the union over all these families for mesh sizes up to the
largest $N\le x$ fitting the budget in (2). Every fixed $n$ is
eventually included. Since $0\le K_J\le1$, its family gives
$$
 \begin{aligned}
   \mu\{\lfloor X\xi\rfloor\in\mathcal R_{X,R}\}
       &\ge\int\Big[1-\prod_J(1-K_J)\Big]\,d\mu-o(1)\\
       &=\sum_{S:\ S\subseteq J\text{ for some } J}\omega(S)+o(1).
 \end{aligned}
$$
The equality follows by finite expansion, (5) and (7).
Since the total weight is $\mu([-1/2,1/2))+o(1)$, the estimate
on omitted subsets proves Theorem 1 by letting $n$ grow.

## 4. Lower bounds for the exact record

Use the orthonormal encoding of Theorem 2. Write $Z$ for the record
of a uniform integer $n$ in $[X,2X)$ and $p_z=\Pr(Z=z)$.
The spectral law is the mixture with weights $p_z$ of the normalized
spectra of the individual record indicators. In either convention
each cell in the $z$th conditional spectrum has probability at most
$p_z$, since the corresponding sum has modulus at most $Xp_z$.
Concavity therefore gives
$$
                 H(\lfloor X\xi\rfloor)\ge H(Z).                \tag{10}
$$
Use the decoder of LR §4, clipping $y\,2^t3^{-q}$ to $[X,2X]$
for the finite record $(y,t,q)$ and setting $\widehat n=X$ on
nonarrival. For $R\ge4$ and any $K\ge1$ that proof gives
$$
     \Pr\{Z=\infty\text{ or }|\widehat n-n|>K Y\}
                  \ll K^{-1}+(1+\log R)^{-2}.                   \tag{11}
$$
Indeed use grid margin $\tfrac12\log_2 R$ with exponent two on
$[X,2X)$, retaining the explicit bound on grid failure.
For sufficiently large $R$ the terminal state at the grid crossing
is below $R$ and the expected intercept restricted to success is
bounded by LR §2. Smaller $R$ are absorbed by the constant.

Let $D=\lfloor n/Y\rfloor-\lfloor\widehat n/Y\rfloor$.
By (11), $|D|\le R$ and $\mathbb E\log_2(1+|D|)=O(1)$, summing the
tail over dyadic $K\le2R$. This gives $H(D)=O(1)$ by comparison
to a distribution proportional to $(1+|j|)^{-2}$ on the integers.
Since $\lfloor n/Y\rfloor$ has atoms at most $2/R$, and is
determined by $(Z,D)$, this proves
$$
            H(Z)\ge\log_2 R-O(1).
$$
For the spectral upper bound record membership in the list from
Theorem 1, of mass $1-\zeta$ with $\zeta=o(1)$. There are at most
$X+1$ cells in total, giving
$$
  H(\lfloor X\xi\rfloor)
       \le 1+(1-\zeta)\log_2(RY^\epsilon)+\zeta\log_2(X+1)
       \le \log_2 R+(\epsilon+\zeta)\log_2 Y+2.
$$
Letting $\epsilon\downarrow0$ proves (3).

Finally restrict the vector function to starts good in (11) for
a fixed $K$. For each record the number retained is at most
$2K Y+1$, by proximity to its decoded point. Thus every cell
has restricted mass $O(K/R)$ by the argument preceding (10).
The squared error of the restriction is bounded by (11).
For $R\to\infty$ take the limit on any $o(R)$ cells, then send
$K\to\infty$. Bounded $R$ gives an eventually empty list.

The same conclusion can be obtained with scalar signs.
Choose independent uniform signs on the records. For a fixed
$\xi$ the expected fourth power of the restricted normalized
amplitude $A_{\rm good}(\xi)/X$ is at most three times the squared
sum of squared individual normalized amplitudes. That sum is
pointwise $O(K/R)$ and integrates to at most $1/X$ on the circle,
or sums to at most one on the grid. Hence the expected sum of
squared restricted **cell masses** is $O(K/R)$ in either convention,
using Cauchy–Schwarz on each cell on the circle. Choose signs for
which these sums are $O(K^2/R)$ simultaneously for both measures
and all dyadic $K\ge1$, by summing their expectations with weights
$R/K^2$. The signs may depend on $X,R$, but are independent of any
tested list. For fixed $K$ the restricted mass on any $o(R)$ cells
is now $o(1)$ by Cauchy–Schwarz. The restriction error is the same
as for the vector labels. This proves the last assertion.
