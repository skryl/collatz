# Sparse Fourier approximations to Collatz odd counts

[Record spectrum](CollatzRecordSpectrum.md) (RS) · [Sparse spectrum](CollatzSparseSpectrum.md) (SS) · [Translation powers](CollatzTranslationPowers.md) (TP)

Let $T$ be the shortcut Collatz map, including $T0=0$, and let
$Q_D(n)$ be its number of odd departures in the first $D$ steps.
The input is a real number reduced modulo $2^D$ before flooring.
Write $\alpha=\log_2 3$, $d=1-\alpha/2$ and $e(t)=\exp(2\pi i t)$.

**Theorem.** Fix $\epsilon,\delta>0$. For any interval $I\subset\mathbb R$, set
$$
 F_I(u)=\mathbf1_{\{(2Q_D(\lfloor u\rfloor)-D)/\sqrt D\in I\}}.
$$
For all sufficiently large integers $D$ there is a real-valued trigonometric
polynomial $G_I$ of period $2^D$, with
$$
 \|G_I\|_\infty\ll_{\epsilon,\delta}1,\qquad
 \|G_I-F_I\|_2\le\delta.                                          \tag{1}
$$
The mean is exactly preserved. Both assertions concerning means or mean square
hold on the real period and on every translate of the integer grid therein.
The frequencies of $G_I$ belong to the following list independent of $I$.
Take finitely many patterns
$$
 0<s_1<u_1<\cdots<s_m<u_m<1,\quad w_i=u_i-s_i,\quad
 \sum_i(w_i+\rho)<\epsilon,\qquad 0<2\rho<\min_i(s_i-u_{i-1}),
$$
where $u_0=0$ and $\rho$ may depend on the pattern. Take zero and
all frequencies
$$
   \sum_i j_i 3^{b_i}2^{-a_i},\quad a_i=\lfloor u_iD\rfloor,\quad
   b_i=\lfloor s_iD/2\rfloor,\qquad j_i\in\mathbb Z,\quad
                         |j_i|\le 2^{(w_i+\rho)D}.                \tag{2}
$$
The list has $O_{\epsilon,\delta}(2^{\epsilon D})$ entries. Its form,
including separation in the **binary denominators** of successive terms,
is useful for sampling on long arithmetic progressions. This count
theorem itself does not need Diophantine approximation.

## 1. Fully periodic shifts

Consider $\Omega=\bigcup_i[s_i,u_i]$ with strict separations as above,
allowing also $\Omega=\varnothing$. Use $a_i,b_i$ in (2), and put
$M_i=2^{a_i}3^{-b_i}\asymp 2^{(d s_i+w_i)D}$.
With $\psi$ smooth, nonnegative, supported in $[-1,1]$ and of integral
one, set
$$
 g_\Omega(v)=\prod_i\left(2^{w_iD}
     \sum_{k\in\mathbb Z}\psi\left(2^{w_iD}(v/M_i-k)\right)\right).
$$
This is periodic modulo $2^D$. Draw the shift $V_\Omega$ there with
this density relative to normalized Lebesgue measure, divided by
its mean. Its distance from $M_i\mathbb Z$ is $O(2^{d s_i D})$.

As in SS (3), smooth Fourier expansion gives exactly the frequencies (2)
up to discarded coefficients of total absolute value $O_A(2^{-AD})$
for every fixed $A>0$. Indeed each periodic factor has coefficients
bounded by $C_L(1+|j_i|2^{-w_iD})^{-L}$ for every fixed $L$, and
$\rho$ can be any sufficiently small fixed positive number.
There is no cancellation to zero among these frequencies except
the all-zero choice. After clearing the denominators a latest
nonzero term would have to absorb the whole preceding binary gap,
whereas $\log_2 |j_i|\le a_i-a_{i-1}-\rho D+O(1)$, taking $a_0=0$.
The density therefore has mean $1+O_A(2^{-AD})$ before normalization.

Consider a projected depth $L$ with $L/(dD)$ in the complement of
$\Omega$ and a fixed positive distance from its endpoints and from
$0,1$. Take
$$
             J=L/(2d)+O(\sqrt D),\quad P=L+\lfloor\alpha J\rfloor,
                       \qquad b=3^J2^{-P}.
$$
For $r\asymp D$ with $r/D$ sufficiently small,
$$
 \max_{1\le h\le 2^{3r}}\left|\mathbb E e(hbV_\Omega/2^r)\right|
                                    \ll_A 2^{-AD}.                \tag{3}
$$
Indeed $P+r<D$ and all phases are characters on the real period.
For this calculation shrink $\rho$ if necessary, without changing
the density. Insert the extra term with denominator exponent $P+r$
in the ordered list. The same binary gap argument applies, since
$P=L/d+O(\sqrt D)$ and the position $L/(dD)$ stays away from the
intervals. In particular $3r$ is smaller than the preceding gap and
the next gap still exceeds the logarithmic coefficient bound there.
Thus (3) follows by integrating the characters. Erdős–Turán and
quantiles give a coupling of $bV_\Omega$ modulo $2^r$ to a uniform
real point there with circular error $O(2^{-2r})$.

## 2. Two projected counts

For $\xi\in 2^{-D}\mathbb Z$ put $K_\Omega(\xi)=|\mathbb E e(\xi V_\Omega)|^2$,
and use Fourier coefficients on the real period with normalized measure.
For any finite family of experiments,
$$
 \sum_\xi |\widehat F_I(\xi)|^2\prod_j K_{\Omega_j}(\xi)
   = C_I\Big(\bigcap_j\Omega_j\Big)+o(1),\quad
 C_I(E)=\Pr\{B_1(1),B_2(1)\in I\}.                                  \tag{4}
$$
The two motions start at zero. On each component of $E$ they use a
common coalescing Brownian motion, independent up to meeting and
identical after meeting within that component. Elsewhere they run
independently. The variance rate is one. The empty intersection
means $[0,1]$. The error is uniform over $I$, as follows also by
a finite Gaussian quantile net and the binomial marginal limit.

We detail the adaptation of RS §1 and SS §3 to this precise period
and finite count. The left side is the expected product of indicators at
$$
        U_i=U+\sum_j V_{\Omega_j,i}\qquad(i=1,2),
$$
where $U$ is uniform real on $[0,2^D)$, and all shift copies are
independent of $U$ and each other. Use nonnegative representatives.
There is no wrapping error, since the first $D$ parities depend only
on the integer modulo $2^D$.

Fix $0<\tau<1$ and project only to depth $\lfloor d\tau D\rfloor$.
At depth $L$ with indices as in §1 keep the test
$$
      \mathbf1_{\{(2J+2Q_{D-P}(\lfloor bU_i\rfloor)-D)/\sqrt D\in I\}},
             \qquad z=\frac{2d}{\sqrt D}\left(J-\frac L{2d}\right).       \tag{5}
$$
For fixed shifts the input $bU_i$ covers exactly $3^J$ real periods
of length $2^{D-P}$. In particular the fractional part is independent
of the low $D-P$ bits, which are fair. All bounded $z$ give
$D-P\ge(1-\tau)D-O(\sqrt D)$.
Test (5) is preserved by any further actual steps within this
horizon charging time and odd count, so there is no lower barrier.
Changing $J$ by one costs $O_\tau(D^{-1/2})$ in probability of
disagreement by the charged comparison of RS §1. Indeed spend
$P(L,J+1)-P(L,J)\in\{1,2\}$ steps on the smaller index,
where $P(L,j)=L+\lfloor\alpha j\rfloor$. At the common time the
two odd strides differ by a factor $3^{\Delta}$ with $\Delta$ the
charge difference, and the normalized offset is bounded. Use
[the fair pair estimate](CollatzFairPairProof.md) on a fixed small
fraction of the remaining bits. A charged merger suffices for
equality in (5).

At a local step $L\to L+v$, put $D_*=\lfloor v/d\rfloor$,
with $D_*/D$ small and fixed. Use TP §2.2 on bins of
$$
      z+\frac{2}{\sqrt D}
                  (Q_{D_*}(\lfloor bU_i\rfloor)-D_*/2).
$$
A bin with upper endpoint $e$ selects
$J'=\lceil(L+v)/(2d)+\sqrt D\,e/(2d)+D^{.45}\rceil$.
For fixed initial indices (5) agrees with the new version except
for probability $O_\tau(\text{mesh})+o(1)$ plus the marginal
truncation tails. The proof uses only fair digits through
$D_*+O(D^{3/5})$ and a fixed small positive fraction of $D$ further
digits for the charged comparison. The first crossing has intercept
$O(D)$, its odd count is below $J'-J$ by at most
$O(\text{mesh}\sqrt D+D^{.45})$ outside the errors, and consecutive
charged comparisons from that stopping point cover the chosen index
without conditioning on its bin. This includes TP's possible one-step
adjustment to the elapsed cost.

Use the auxiliary shift of length $2^{L+v-(\log_2 D)^2}$ in the common
base $U$. The boundary cost is negligible and each deterministic
new floor can be frozen at the unshifted $U$ outside probability
$o(1)$. The empirical box argument in RS §1, with the following
checks, therefore replaces the two bin indicators by their common
or independent Brownian transition probabilities.

* On a common step a fixed distance inside all the $\Omega_j$,
  every shift consists of a multiple of the relevant $M_i$ plus
  an error $O(2^{d s_iD})$. For each replica the projected multiple
  is divisible by $2^{D_*}$ since $J>b_i,\ a_i-P>D_*$, taking the
  local step short enough. The projected error is exponentially
  small. The local words thus have the common-anchor law, including
  for two copies of the auxiliary shift.
* On an independent step outside at least one $\Omega_j$ by a fixed
  margin, condition on $U$ and all other shifts. For that experiment
  use (3) with the smaller of the two $J$'s and $r=3D_*$.
  The two replicas then have independent uniform anchors. Each anchor
  is retained for both copies of the auxiliary shift. Changing the
  projection to the other index uses a delay $O(\sqrt D)$, so
  reduction modulo $2^{3D_*}$ preserves the words. The circular
  coupling error causes negligible probability of a floor error.
* The real anchor on a common step covers complete binary periods,
  and the projection delays are $O(\sqrt D)$. Thus the
  two-auxiliary-copy calculation of SS §3, using
  [Prefix patterns](CollatzPrefixPatterns.md) §5.4, applies with
  the same low-bit and shift-length margins. It gives convergence in
  mean square of the conditional box probabilities given the original
  inputs and shifts. Only the local comparisons use the replacement
  anchors. All shift variables are retained in the lower tests (5).
  No independence between successive steps is asserted.

In our normalization the marginal transition variance is
$v/(dD)+o(1)$, and initial differences in $z$ are retained.
Iterate as in RS §1, refining bins, removing tails and shrinking
omitted neighborhoods of zero and the finitely many switching dates.
For an omitted segment of duration at most $\eta$ use only the
deterministic increment $\lfloor v/(2d)\rfloor$, at marginal
cost $O_\tau(\eta^{1/4})+o(1)$ by the binomial variance and
adjacent-index comparison there. The latter comparison also controls
rounding Brownian outputs back to representatives. This gives at
depth $\lfloor d\tau D\rfloor$ the two indices prescribed by the
Brownian positions at $\tau$ independently of $U$ and the shifts,
up to vanishing error in the integral of the product.

At that depth keep the shifts in (5). Given a bounded prescribed
position $z$, the standardized count there has mean $z+O(D^{-1/2})$
and variance $1-\tau+o(1)$ by the complete periods. Hence replacing
(5) by membership of the Brownian position in $I$ costs
$O((1-\tau)^{1/4})+o(1)$ after averaging, by Chebyshev and the
Gaussian density at both endpoints for $\tau>1/2$. Truncate the
positions and then remove this truncation. Letting $\tau\uparrow1$
proves (4).

## 3. From the motion to a bounded polynomial

Partition $[0,1]$ into $n$ equal intervals and write $E_J$ for the
union indexed by $J\subseteq\{1,\ldots,n\}$. By the orthogonal
projection argument of RS §2,
$$
  C_I(E_J)=\sum_{A\subseteq J}\omega(A),\qquad
  \omega(A)\ge0,\qquad\sum_A\omega(A)\le1.
$$
Here take the terminal function to be $\mathbf1_I$ and omit the
extra final shared motion of RS. Thus the set of shared map indices
is exactly $J$. The influence of one resampled mesh variable is
$$
 \sum_{A:i\in A}\omega(A)= C_I([0,1])-C_I(E_{\{i\}^c})\ll n^{-1/4}.
$$
Indeed the expected absolute distance on exiting that interval is
$O(n^{-1/2})$ and does not increase in the subsequent common
motion, by order and the martingale property. Markov at $n^{-1/4}$
and Gaussian density within that distance of either endpoint give
the bound uniformly in $I$. In particular $\sum |A|\omega(A)\ll n^{3/4}$.
The total weight of sets meeting the first or last mesh interval,
or having $|A|/n\ge\epsilon/2$, tends to zero uniformly.

Use as experiments all $E_J$ for the remaining sets, merging adjacent
pieces into single intervals. Choose $\rho$ as in the theorem for
each resulting pattern, shrinking it further to have
$\rho<d s_1/2$ for nonempty patterns.
Use the multiplier
$$
  M(\xi)=1-\prod_J(1-K_{E_J}(\xi)).
$$
It has values in $[0,1]$ and $M(0)=1$. Expanding the finite product
and applying (4), the mean square error from applying $M$ to $F_I$
is bounded by
$$
 \sum_\xi (1-M(\xi))|\widehat F_I(\xi)|^2
    =\sum_{A:\ A\not\subseteq J\text{ for every chosen }J}\omega(A)
       +o(1).
$$
Choose $n$ fixed large enough for an $L^2$ error less than $\delta/3$
for large $D$. Each $K$ is convolution by a probability on the period.
Thus the result of applying $M$ is bounded in supremum norm by a
constant depending only on this finite family. Outside the union
of the lists (2), each $K$ has arbitrarily small exponential
$\ell^1$ tail by §1. Since $M\le\sum_J K_{E_J}$, truncating to this
union has uniformly negligible cost even in supremum norm.
This gives the desired polynomial on the real period with the same
mean and real values.

Every frequency has size at most $O(2^{-\chi D})$ for some $\chi>0$
by the further choice of $\rho$ above. Thus on the translated integer
grids the frequencies are still orthogonal, and the mean is unchanged.
For $0\le t,t'<1$, the root mean square of
$G_I(n+t)-G_I(n+t')$ on the integer grid is $O(2^{-\chi D})$ by
Parseval. The corresponding difference of $F_I$ vanishes. Averaging
over $t'$ yields the asserted bound at every $t$.
