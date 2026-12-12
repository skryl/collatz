# Sublinear entropy in the Collatz Fourier spectrum

Let $f$ be a bounded real label invariant under the shortcut Collatz
map, with mean $h$ and limiting variance $\sigma^2>0$. These
hypotheses hold for the indicator of reaching one if the conjecture
fails. We make no assumption of a counterexample.

Use the setup of [Ordinary spectrum](CollatzSpectrum.md), abbreviated
OS. For positive integers $x\to\infty$ set $X=2^x$ and write
$$
    A_x(\xi)=\sum_{X\le n<2X}(f(n)-h)e(n\xi),\qquad
                 e(t)=\exp(2\pi i t).
$$
Consider two probability measures on $[-1/2,1/2)$. In each case
normalize the weight $|A_x(\xi)|^2$ to probability, using

* Lebesgue measure, or
* counting measure on the grid $\xi=r/X$.

We prove that **nearly all the Fourier energy fits in subpolynomially
many cells of width $1/X$**. This holds for both conventions.

**Theorem.** For every $\epsilon>0$ there are sets $R_x$ of at most
$X^\epsilon$ integers, independent of the label, such that
$$
                   \Pr\{\lfloor X\xi\rfloor\in R_x\}\to1 .          \tag{1}
$$
In particular, for Shannon entropy in bits and every fixed $q>1$,
$$
      H(\lfloor X\xi\rfloor)=o(x),\qquad
   \sum_{r=-X/2}^{X/2-1}|A_x(r/X)/X|^{2q}=X^{-o(1)} .             \tag{2}
$$

The key experiment uses **simultaneous** approximate divisibility
of a shift by several real numbers of the form $2^a/3^b$.
Each condition reserves a separate short interval of common
evolution for two copies. The union of these intervals can cover
the Brownian zero set at arbitrarily small total cost. Fourier
expansion and the Subspace Theorem ensure that the conditions
leave independent evolution elsewhere. We use the projection
arguments of OS, including its references [Prefix patterns](CollatzPrefixPatterns.md)
and [Walsh spectrum](CollatzWalsh.md).

## 1. A family of shifts

Put $\alpha=\log_2 3$ and $d=1-\alpha/2$. Fix intervals and a
terminal time with
$$
 0<s_1<u_1<\cdots<s_m<u_m<\tau<1,\quad
  w_i=(u_i-s_i)/d,\quad W=\sum_i w_i,\quad 4W<\tau-u_m .
$$
Write
$$
 \Omega=[\tau,1]\cup\bigcup_i[s_i,u_i],\qquad
 a_i=\lfloor u_i x/d\rfloor,\quad b_i=\lfloor s_i x/(2d)\rfloor,
 \quad M_i=2^{a_i}3^{-b_i}\asymp X^{s_i+w_i}.
$$
An empty list is allowed with $u_m=0$ in the margin condition.
Choose a nonnegative smooth function $\psi$ supported in $[-1,1]$
of integral one. On the line take the density
$$
 g_x(v)=X^{-\tau}\psi(v/X^\tau)
      \prod_{i=1}^m\left(
        X^{w_i}\sum_{k\in\mathbb Z}\psi(X^{w_i}(v/M_i-k))\right).
$$
Its support has $|v|\le X^\tau$ and
$\operatorname{dist}(v,M_i\mathbb Z)\ll X^{s_i}$ for every $i$.
We will prove $\int g_x=1+o(1)$. Denote by $V_x$ a random shift
with the normalized density.

Write $\widehat g(\xi)=\int g(v)e(v\xi)\,dv$. For each fixed
$\delta>0$ and $L>0$, uniformly in $\xi$,
$$
 \widehat g_x(\xi)=
   \sum_{\substack{j\in\mathbb Z^m\\|j_i|\le X^{w_i+\delta}}}
   c_j\,\widehat\psi\left(X^\tau(\xi+\sum_i j_i/M_i)\right)
                       +O_{\delta,L}(X^{-L}),                      \tag{3}
$$
where $c_j=\prod_i\widehat\psi(-j_i/X^{w_i})$, $|c_j|\le1$ and
$c_0=1$. Indeed these are the Fourier series of the smooth periodic
factors. Rapid decay gives the stated truncation even after charging
$O(X^{w_i})$ for the full absolute sum in each other coordinate.

## 2. Separation after projection

Here is the arithmetic assertion needed in (3). Fix a margin
$\beta>0$ from every endpoint, including zero. Take integer depths
$V$ with $V/x$ in the complement of $\Omega$, respecting that
margin. Use any integers
$$
    J=V/(2d)+O(\sqrt x),\qquad P=V+\lfloor\alpha J\rfloor,
                  \qquad \eta=3^J2^{-P}.
$$
Take $r\asymp x$ with $r/x$ sufficiently small, and then take
$\delta>0$ sufficiently small in (3). All constants can depend on
the fixed intervals and margins, and on the indicated implicit
bounds. Then for some $\chi>0$ and all sufficiently large $x$,
$$
 \left|\sum_i j_i/M_i + j_0\,\eta\,2^{-r}\right|
                                     \ge X^{-\tau+\chi}            \tag{4}
$$
for $|j_i|\le X^{w_i+\delta}$, $|j_0|\le 2^{3r}$ and not all
coefficients zero. The assertion with $j_0=0$ holds independently
of any projection.

**Proof.** A lone projection term has size
$\gg 2^{-V-r}$, so assume at least one ordinary term. Retain
only nonzero terms, putting $a_0=P+r,\ b_0=J$. Order them by
increasing $a_i$. In this order every term except the first
satisfies
$$
                    |j_i|<2^{a_i-a_{\rm prev}}X^{-\omega}
$$
for a fixed $\omega>0$. Indeed the differences in exponent between
successive ordinary terms are at least
$(w_i+(s_i-u_{\rm prev})/d)x-O(1)$, and the extra term is inserted
at $a_0=(V/x)x/d+r+O(\sqrt x)$, outside the reserved intervals
by the fixed margin. In particular one can take $4r/x<\beta/(2d)$
and $\delta$ smaller than a fixed fraction of every positive
interval separation divided by $d$.

Set $A=\max a_i$ over the retained terms and
$Y_i=j_i3^{b_i}2^{A-a_i}$. No fixed nonzero rational relation on
the $Y_i$ can hold for arbitrarily large $x$. Indeed clear the
fixed denominators and consider the last term with nonzero
coefficient. If there are at least two, divisibility by the power
of two in the preceding terms contradicts the displayed bound,
since $3^{b_i}$ is odd. This also rules out exact cancellation.

Use the rational $S$-adic Subspace Theorem as in OS §2 with places
$\infty,2,3$. Take coordinate forms, replacing one ordinary
coordinate $Y_i$ at infinity by the sum. At a violation of (4)
the product is at most
$$
   \left(\prod_j |j_j|\right)
   \frac{|\sum_j Y_j|}{|Y_i|}
    \ll X^{W+m\delta+3r/x-\tau+\chi+s_i+w_i}.
$$
Here the product runs only over retained terms. This is a fixed
negative power of $X$ for small enough $r/x,\delta,\chi$, since
$s_i+w_i\le u_m+W$ and $4W<\tau-u_m$. A single term is impossible
directly. Otherwise the height is at most $2^{O(x)}$, so the
theorem forces one of finitely many fixed rational relations, a
contradiction. There are just finitely many choices of the retained
coordinates, the distinguished one and the ordering. This proves
(4).

By (3), (4) and rapid decay, $\int g_x=1+O_L(X^{-L})$ for every
fixed $L$. Also
$$
      \max_{1\le j\le 2^{3r}}
        |\mathbb E e(j\eta V_x/2^r)|\ll_L X^{-L}.               \tag{5}
$$
Erdős–Turán gives discrepancy $O(2^{-3r})$ on the unit circle.
Equivalently $\eta V_x$ modulo $2^r$ can be coupled with a
uniform real point there with circular error $O(2^{-2r})$,
by quantiles. This conclusion holds also for every fixed translate.

## 3. The spectral test

Let $K_x(\xi)=|\mathbb E e(\xi V_x)|^2$. For each of finitely many
choices of $\Omega$ attach its own kernel, and write
$Z=\{t\in[0,1]:B(1-t)=0\}$ for standard Brownian motion $B$.
We claim, under either Fourier measure,
$$
       \mathbb E_\xi\prod_i K_{x,i}(\xi)
              \longrightarrow\Pr\{Z\subseteq\bigcap_i\Omega_i\}.
                                                                   \tag{6}
$$

For Lebesgue measure use OS §1. With $U$ a uniform real point of
the octave $[X,2X)$, take
$$
               U_r=U+\sum_i V_{x,ir},\qquad r=1,2 ,
$$
with independent shifts in the two copies and across tests.
Plancherel gives the expectation on the left of (6), up to $o(1)$,
as the expectation of the product of the centered labels at
$\lfloor U_r\rfloor$, divided by $\sigma^2$. The bound
$\sum_i X^{\tau_i}=o(X)$ controls the boundary error, and each
replica marginal has density at most $1/X$.

This also holds for the grid measure. Its mass outside any fixed
neighborhood of zero tends to zero by fixed-shift agreement, using
Parseval for the first difference on the cyclic octave. Thus
the kernels may use each $V_{x,ir}$ rounded to an integer at mean
cost $o(1)$. Finite cyclic Plancherel gives exactly the analogous
correlation with integer shifts and reduction into the octave.
One may drop the wrapping at negligible cost, and the rounding
changes arguments by bounded offsets. The expected difference of
labels tends to zero by the same fixed-shift estimate and marginal
domination.

Apply the common and independent evolution argument of OS §2.
We detail the checks for these new shifts. Keep a fixed margin
from zero and every switching time, dropping it after passage to
the limit as in OS. At depth $V$ use a local step of length a
sufficiently small fixed fraction of $x$, requiring $D$ letters in
the local comparison. With $J,P,\eta$ of §2 the replica indices
are $J_r=V/(2d)+O(\sqrt x)$, $P_r=V+\lfloor\alpha J_r\rfloor$,
and $J=\min_r J_r$.

* If $V/x$ lies in each $\Omega_i$, consider a single test with
  the notation of §1. Past $\tau$ its projected shift is negligible.
  Inside a reserved interval $(s_j,u_j)$, write the shift as an
  integer multiple of $M_j$ plus $O(X^{s_j})$. After projection
  by $3^{J_r}2^{-P_r}$ the first part is a multiple of $2^D$
  since $J_r>b_j$ and $a_j-P_r>D$. The remainder is exponentially
  small. Floor errors are negligible by the continuous marginal,
  also in the auxiliary shifts of OS. Thus all shifts can be
  discarded for these local parity words. The combined list uses
  a common motion.
* Otherwise condition on $U$ and all shifts except those from
  one test with $V/x$ outside its $\Omega_i$. Apply (5) with
  modulus $2^{3D}$ (so the $r$ of §2 is $3D$). The uniform
  coupling supplies independent binary anchors for the two
  replicas, with each anchor used for both auxiliary shifts.
  As in OS, reducing modulo $2^{3D}$ preserves all required parity
  words since the delays $P_r-P$ are $O(\sqrt x)$. The small
  coupling error, after the remaining comparable multipliers,
  causes negligible floor error on the marginal. Thus these steps
  give independent motions.

The final portion after the greatest $\tau_i$ uses the common
terminal law. All replacements are for the local word comparison
only. Shifting $U$ has the same boundary cost as in OS, the
rounding and freezing estimates there hold on each marginal, and
the original shifts are retained at the next depth. This verifies
the hypotheses for the rest of OS §2, including omission of the
finitely many short transition intervals and removal of the
margins. By the Brownian duality there, the limiting normalized
correlation is the probability that $Z$ avoids the independent
times. The deterministic endpoints can be included on either side
since $B(1-t)$ has no atom at zero for $t<1$. This proves (6).

## 4. Covering all but vanishing energy

Take $0<\epsilon<1$. Use all rational choices in §1 with
$1-\tau<\epsilon/8$ and $W<\epsilon/8$. Almost surely some such
$\Omega$ contains $Z$. Indeed choose a fixed rational $\tau$ as
indicated. Almost surely $Z$ misses both $\tau$ and zero, and is
compact of Lebesgue measure zero by Fubini. Thus one can cover its
part below $\tau$ by finitely many separated intervals with rational
endpoints, keeping a positive fixed distance from $\tau$ while
making the sum of their lengths arbitrarily small.

For each fixed choice of $\Omega$, take $\delta$ in (3) so small
that $m\delta<\epsilon/8$. Let $R_x(\Omega)$ be all indices
$\lfloor X\xi\rfloor$ in the fundamental interval for which a point
of the corresponding cell satisfies
$$
        \left|\xi+\sum_i j_i/M_i\right|\le X^{-\tau+\epsilon/8}
$$
for one of the retained tuples in (3). Outside these cells
$K_x(\xi)=o(1)$ uniformly by rapid decay, while
$$
   |R_x(\Omega)|\ll_\Omega X^{W+m\delta}X^{1-\tau+\epsilon/8}
                                         \ll_\Omega X^{\epsilon/2}.
$$
Enumerate the countable family and take $R_x$ to be the union for
the longest initial segment of length at most $x$ fitting the
budget $X^\epsilon$. Its length tends to infinity. For any fixed
first $N$ choices we thus have
$$
 \liminf_{x\to\infty}\Pr\{\lfloor X\xi\rfloor\in R_x\}
   \ge\lim_{x\to\infty}\mathbb E_\xi
                \left[1-\prod_{i\le N}(1-K_{x,i}(\xi))\right]
   =\Pr\{Z\subseteq\Omega_i\text{ for some }i\le N\}.
$$
Here the inequality uses $0\le K_{x,i}\le1$, and the equality
uses (6) by expansion. Let $N$ tend to infinity to prove (1).

Recording membership in $R_x$ first bounds entropy by
$1+\epsilon x+o(x)$. For the grid, Hölder gives the lower bound
$\gg_q X^{-(q-1)\epsilon}$ for the sum in (2) using the retained
indices, while Parseval gives an upper bound $O_q(1)$. This
proves (2).

Under failure of the Collatz conjecture the indicator of reaching
one therefore satisfies (1), even with the zero Fourier coefficient
omitted. Indeed its centered sum at zero is $o(X)$. In particular
the conjecture is equivalent to
$$
     \liminf_{x\to\infty}
       \sum_{r\in R_x\setminus\{0\}}
       \left|\frac1X\sum_{n=X}^{2X-1}
             \mathbf1_{\{n\ \mathrm{reaches}\ 1\}}e(nr/X)\right|^2
                  =0 .
$$
Under failure this sum tends to $h(1-h)>0$, and under convergence
it vanishes. An upper bound forcing the displayed condition is
open.
