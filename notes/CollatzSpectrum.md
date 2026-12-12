# The ordinary Fourier spectrum of a Collatz label

Let $f$ be a bounded real label invariant under the shortcut map $T$. Write $h,h_2$ for the natural means of $f,f^2$ and assume $h_2>h^2$. This condition holds for the indicator of reaching one if a counterexample exists, by the density result cited in [Linear forms](CollatzLinearForms.md). We do not assume there is such a counterexample.

For $X=2^x$ with $x$ an integer, sample $\xi\in[-1/2,1/2)$ from the probability density proportional to
$$
                  \left|\sum_{X\le n<2X}(f(n)-h)e^{2\pi i n\xi}\right|^2 .
$$
This is the squared modulus of the ordinary additive Fourier transform on the circle. Put
$$
              \alpha=\log_2 3,\qquad d=1-\alpha/2,\qquad
              S_x=-\log_X|\xi| .
$$
For standard Brownian motion $B$, write
$$
                  Z=\{t\in[0,1]: B(1-t)=0\},\qquad S=\min Z.
$$

**Theorem 1.** Consider any fixed finite list of tests with parameters
$$
   0\le a<b<1,\qquad 0\le c\le a/2,\qquad
     k=\lfloor ax\rfloor,\quad l=\lfloor cx\rfloor.
$$
Then jointly, including $S_x\Rightarrow S$,
$$
 \mathbf 1\left\{\operatorname{dist}\left(\xi,3^l2^{-k}\mathbb Z\right)
                                     \le X^{-b}\right\}
    \ \Longrightarrow\
      \mathbf 1\big\{Z\cap([0,2dc]\cup[da,b])=\varnothing\big\}.       \tag{1}
$$
In particular $S$ has the arcsine law. The value $a=c=0$ gives the tests $S_x\ge b$ in (1).

**Theorem 2.** Fix $0<a<b<1$. Write $m$ for the integer nearest to $2^k\xi$, and condition on the event
$$
                  E_x=\{m\ne0,\quad |\xi-2^{-k}m|\le X^{-b}\}.
$$
This event has limiting probability
$$
   \frac2\pi\left(\arcsin\sqrt{\frac{1-b}{1-da}}-
                     \arcsin\sqrt{1-b}\right)>0.
$$
On this event the following relation determines the valuation at three to first order from the frequency size.
$$
 \frac{\nu_3(m)}x-\frac{S_x}{2d}\ \longrightarrow\ 0
                      \quad\text{in conditional probability}.     \tag{2}
$$
The limiting law of $S_x$ here is that of $S$ given $S<da$ and $Z\cap[da,b]=\varnothing$. Every other fixed odd prime has valuation $o_{\Pr}(x)$ on $E_x$. Thus for finitely many simultaneous nonzero approximants the trit valuations agree up to $o_{\Pr}(x)$ whenever the joint event has positive limiting probability.

We use the projection of [Prefix patterns](CollatzPrefixPatterns.md), PP, and the switching and duality arguments of [Walsh spectrum](CollatzWalsh.md), WS. In particular this proof inherits an ineffective application of the Subspace Theorem. The additional arithmetic here is the use of rational spacings in the progression, so a period of common evolution can now start **after** a period of independent evolution. The location of the first switch detects the power of three in the numerator.

## 1. Sampling by real progressions

Put $F(u)=f(\lfloor u\rfloor)-h$ on $X\le u<2X$ and zero elsewhere. By Plancherel the squared Fourier density on the real line, divided by $\int F^2=(h_2-h^2+o(1))X$, is a probability. The part outside $[-1/2,1/2)$ is $o(1)$. Indeed the discrete Fourier probability from the theorem concentrates at zero in the usual unscaled circle metric, since integration against $|1-e^{2\pi i\xi}|^2$ gives the normalized squared first difference, $o(1)$ by fixed-shift agreement (PP and its reference LF). On this fundamental interval the real transform modifies the squared density only by $(\sin(\pi \xi)/(\pi\xi))^2$. Thus the two probability measures, viewed on the line, differ by $o(1)$ in total variation.

For each test use the spacing $M=2^k3^{-l}$ and length $H=\lfloor X^b/M\rfloor$. For a supplementary test we also allow $M=2^k p^{-l}$ for a fixed prime $p\ge5$ and $0<c<a/\log_2 p$. Write $M_i,H_i$ for a finite collection. Average over independent $h_{ir}$ uniform on $0,\ldots,H_i-1$ for each test $i$ and each of two copies $r=1,2$. For a common uniform real $u\in[X,2X)$ set
$$
                       u_r=u+\sum_i M_i h_{ir}.
$$
Plancherel for the average of the translates gives
$$
 \mathbb E_\xi\prod_i
    \left|H_i^{-1}\sum_{j<H_i} e^{2\pi i j M_i\xi}\right|^2
         =\frac{\mathbb E_{u,h} F(u_1)F(u_2)}{h_2-h^2}+o(1).
                                                                    \tag{3}
$$
Restriction to the octave on the right costs only $O(\sum_i X^{b_i-1})$, and one can use the centered label there even at shifted inputs just outside the octave. Both replicas separately have density at most $1/X$ and differ from the unshifted marginal by $o(1)$ in total variation.

## 2. The order of common and independent evolution

For each test define its independent times by
$$
 U_i=[0,2dc_i]\cup[d a_i,b_i]\qquad(p_i=3),\qquad
 U_i=[0,b_i]\qquad(p_i\ge5).
$$
Use $U=\bigcup U_i$. We claim that the limit on the right of (3) is
$$
                          \Pr(Z\cap U=\varnothing).                \tag{4}
$$
Here and below empty or singleton intervals of times at zero have no effect.

We detail the changes needed to PP §§4–6 and WS §1. In their projection take a single site per copy. At depth $V$ bits, with $x-V\asymp x$, the current arguments have the form
$$
       \left\lfloor3^{J_r}2^{-P_r}u_r\right\rfloor,\qquad
 J_r=V/(2d)+O(\sqrt x),\qquad P_r=V+\lfloor\alpha J_r\rfloor .
$$
The indices are deterministic and nonnegative at each individual comparison, with updates subsequently averaged using Brownian positions. At a local step of depth $v\asymp x$ write $J=\min J_r,\ P=V+\lfloor\alpha J\rfloor$,
$\eta=3^J2^{-P}$ and $D=\lfloor v/d\rfloor$. Thus $P=V/d+O(\sqrt x)$ and $\eta\asymp2^{-V}$. As in PP use one or two auxiliary common real shifts of size at most $2^{V+v-(\log x)^2}$, added to $u$.

Fix a small $\delta>0$ and omit for the moment $\delta$-neighborhoods of all the finitely many switching times, including zero. Take $\delta$ small enough that these neighborhoods of distinct times are disjoint and bounded away from 1. On the remaining intervals up to the last such neighborhood, use finitely many steps of lengths $v\sim\theta x$ for sufficiently small fixed fractions $\theta>0$, as in PP §5. The positive durations can be split in any fixed way respecting these size conditions. We discuss the terminal portion and omitted times below.

### Common times

If $V/x\notin U$, for each $i$ either $V/x>b_i+\delta/2$, or $p_i=3$ and
$2dc_i+\delta/2<V/x<da_i-\delta/2$.
In the first case $M_i h_{ir}$ can be dropped at this step in the parity comparison. The real argument moves by $O(2^{-\delta x/2})$ and rounding costs $o(1)$ by the continuous marginal, also after the auxiliary shifts. In the second case
$$
                 3^{J_r}2^{-P_r}M_i=3^{J_r-l_i}2^{k_i-P_r}
$$
is an integer multiple of $2^D$ for sufficiently small $\theta$, since both exponents are at least a fixed positive multiple of $x$. Hence, for the count through $D$ letters at either index, all these offsets may be discarded. Apply the common-sample argument of WS §1.2 at the original $u$ with both indices. This yields a common coalescing motion, including the empirical comparison via two auxiliary shifts.

### Independent times

Otherwise there is an active test $i$ with $V/x<b_i-\delta/2$ satisfying at least one of the following conditions.

* $p_i\ge5$,
* $p_i=3$ and $V/x<2dc_i-\delta/2$,
* $p_i=3$ and $V/x>d a_i+\delta/2$.

Condition on $u$ and on all other test offsets. Then each $\eta u_r$ is sampled independently on a progression of length $H_i$ and spacing
$$
                W=\eta M_i=A/B,\qquad \gcd(A,B)=1 .
$$
Here $B\ge2^{\omega x}$ for some fixed $\omega>0$. Indeed the denominator contains respectively $p_i^{l_i}$, $3^{l_i-J}$, or $2^{P-k_i}$. The numerator and denominator are supported on a fixed finite set of primes and bounded by $2^{O(x)}$. Also $H_i\ge2^{\omega x}$ and $H_i W\gg2^{b_i x-V}\ge2^{\delta x/2}$, reducing $\omega$ if necessary.

Take $t=3D$ with $100t<\min(\delta,\omega)x$. We can replace $\eta u_r$ modulo $2^t$ by a uniform continuous variable, independently for the two copies, with error $o(2^{-t})$ in circular distance. To verify this, if $W<2^{-2t}$ use full turns and a Riemann sum, with discrepancy after division by $2^t$ at most $O(2^{-3t}+2^t/(H_iW))$. Otherwise we claim
$$
                     \|jW/2^t\|\ge 2^{-5t}
                   \quad (1\le j\le 2^{3t})
$$
for all sufficiently large $x$. A nearest integer of zero suffices directly.
A violation with a positive nearest integer $q$ would give coordinates $(jA,q B2^t)$. Use their difference and the second coordinate at infinity, both coordinates at every prime in the finite set including two. The product is at most
$$
                (B2^t)2^{-5t}\cdot 2jA\cdot (AB2^t)^{-1}
                          \le 2^{1-2t}.
$$
As in PP §3 the Subspace Theorem forces a fixed ratio on a subsequence if there are infinitely many violations. It must be one, impossible since this would give $B\mid j$. Thus Erdős–Turán and geometric summation give discrepancy $O(2^{-3t}+t2^{5t}/H_i)=o(2^{-2t})$. Coupling by quantiles proves the assertion after rescaling.

This supplies precisely the independent binary anchors of PP §5.3, using one per copy for both auxiliary shifts. Indeed changing $\eta u_r$ by a multiple of $2^t$ leaves the parity word unchanged through $D$ letters since the relative delays $P_r-P$ are $O(\sqrt x)$, and a rounding discrepancy from the small remainder has probability $o(1)$ before conditioning. The within-copy estimates apply on the marginal and transfer by the coupling. Fresh binary digits are independent between copies. The joint count comparison is therefore with independent motions.

### Completing the projection

In either case PP §5.4 now applies. A common shift in $u$ costs $o(1)$ in total variation since $V+v$ stays a fixed fraction of $x$ below $x$. Each marginal allows the depth crossing, rounding and lower-label freezing estimates there. Thus each step has its stated motion followed by an updated integral on the original sampling law.

Across each omitted interval of depth $v\le 2\delta x+O(1)$, replace $J_r$ by $J_r+\lfloor v/(2d)\rfloor$ deterministically. This costs $o(1)$ in the successive limits $x\to\infty$, $\delta\downarrow0$, per site. Here are details. At fixed $\delta$ the marginal crossing count in PP §5.4 differs from $v/(2d)$ by at most $\delta^{1/4}\sqrt x$ except on probability $O(\sqrt\delta)+o(1)$ by the binomial variance bound and its $o_{\Pr}(\sqrt x)$ remainder. Use the upper integer endpoint of this interval in the adjacent comparisons there. The comparison cost is $O(\delta^{1/4})+o(1)$ since the whole window has that length in units of $\sqrt x$, and the remaining height is bounded below by a fixed multiple of $x$. Return to the deterministic index by the one-rotation estimate of RP (4), at the same cost. Here RP is [Rotation profile](CollatzRotationProfile.md), and the comparison with angular normalization uses PP §4. The bounds are uniform at the fixed indices used in the projection, and are integrated against probability measures. There are only boundedly many omitted intervals independently of $\delta$.

After the final neighborhood, all offsets move the real normalized arguments by $o(1)$ and may be discarded by the marginal estimate. As in WS §1.3, use the combined-list limit on one real sample for the rest of the time. The terminal common interval has positive limiting length. Passing to the limits, using Brownian continuity as in WS §1 and finite-color approximation for bounded labels, gives the pair switching rule with independent times $U$. Here deterministic steps on omitted intervals cause no change in the centered positions in the limit, and the omitted durations tend to zero.
The limiting normalized covariance is the probability of sharing one final survivor. By WS §2, duality of the reflected and absorbing kernels identifies this probability with (4).

## 3. Sharp tests and the valuation law

Write $K_i(\xi)$ for the factor in (3). It lies in $[0,1]$, is $1-o(1)$ uniformly for distances to $M_i^{-1}\mathbb Z$ below $X^{-b_i-\zeta}$ and is $o(1)$ uniformly above $X^{-b_i+\zeta}$ for any small fixed $\zeta>0$. This follows from $M_iH_i\sim X^{b_i}$ and the geometric sum. Sandwich the probability of the intersection of the sharp tests by (3) with all $b_i$ shifted up and down by $\zeta$, up to vanishing errors. The limiting avoidance probabilities are continuous at the endpoints since $B$ almost surely has no zero at any prescribed positive time, and $Z$ is closed. Letting $\zeta\downarrow0$ proves (1) by inclusion-exclusion. This includes joint convergence with $S_x$ by testing its upper tails in $(0,1)$, since $S$ has a continuous law there with no endpoint atoms.

For $c=0$ the limiting hit probability in (1) is
$$
               \Pr\{Z\cap[da,b]=\varnothing\}
               =\frac2\pi\arcsin\sqrt{\frac{1-b}{1-da}}
$$
by the last-zero law. The zero numerator event within this test is simply $S_x\ge b$. On subtracting it, we obtain the stated probability of $E_x$, and the conditional law of $S_x$ converges to the one indicated in Theorem 2.

On $E_x$ the test with general $0\le c\le a/2$ says exactly that $3^l\mid m$ for all sufficiently large $x$, since $X^{-b}=o(2^{-k})$. By (1), in conditional probability the indicator differs by $o_{\Pr}(1)$ from $\mathbf 1_{\{S_x>2dc\}}$. This holds jointly on every fixed finite mesh of such $c$. The test at $c=a/2$ has vanishing conditional probability. Therefore arbitrarily fine fixed meshes give (2). For any fixed odd prime $p\ge5$ use a supplementary test with arbitrarily small $c>0$. Its limiting event is contained in $S\ge b$, so $p^{\lfloor cx\rfloor}\mid m$ has vanishing probability on $E_x$.

The result detects an exact arithmetic concentration of the spectral energy under the nonzero variance hypothesis. It does not exclude such concentration or prove that the hypothesis is impossible.

## 4. Sparse integer frequency tests for convergence

Write
$$
         A_x(r)=\sum_{X\le n<2X}f(n)e^{2\pi i nr/X}.
$$
Fix $0<a<1$, $0<\epsilon<\min(da,1-a)/10$ and $0<a/2-c<\epsilon/10$. Take $k,l$ as in Theorem 1. For all sufficiently large $x$ one has
$$
  \sum_{\substack{1\le q\le X^\epsilon\\ |j|\le X^\epsilon}}
          |A_x(2^{x-k}3^l q+j)|^2\gg X^2 .                      \tag{5}
$$
Thus some coefficient in this list has size $\gg X^{1-\epsilon}$. The implied constants can depend on all the fixed parameters and the label.

Indeed take $b=1-\epsilon/5$. By (1) the event
$$
       X^{-b}<\xi\le X^{-2dc},\qquad
       \operatorname{dist}(\xi,3^l2^{-k}\mathbb Z)\le X^{-b}
$$
has limiting probability bounded away from zero. Use symmetry and the positive probability that the Brownian path stays away from zero on the two reversed intervals $[0,2dc]$ and $[da,b]$ and changes sign in the intervening gap. These frequencies lie in a union $E$ of intervals of radius $X^{-b}$ centered at $3^l2^{-k}q$ with
$$
             1\le q\ll X^{a-\alpha c-2dc}=X^{a-2c}
                     \le X^{\epsilon/5}.
$$
In particular $|E|\ll X^{-1+2\epsilon/5}$. The indices $r=2^{x-k}3^l q+j$ in (5) are distinct integers in $(0,X)$ since the spacing of the centers in index units is at least $X^{1-a}$ and the maximum index is $O(X^{1-da+\epsilon})$.


Write $A(\xi)$ for the centered trigonometric sum defining the spectral measure. Fourier inversion gives
$$
 A(\xi)=\sum_{r=0}^{X-1} A(r/X)\, K(\xi-r/X),
 \qquad K(y)=X^{-1}\sum_{X\le n<2X} e^{2\pi i n y}.
$$
On $E$ all indices excluded from (5) are at circular distance at least $X^\epsilon/2$ from $X\xi$ modulo $X$. By the geometric sum the sum of $|K(\xi-r/X)|^2$ over these indices is $O(X^{-\epsilon})$. Cauchy–Schwarz and $\sum_r|A(r/X)|^2=O(X^2)$ imply that the excluded component has squared integral $O(|E| X^{2-\epsilon})=o(X)$ on $E$. Hence the retained component has squared integral $\gg X$ there. Its squared integral on the whole circle is exactly the left side of (5) divided by $X$, by orthogonality and the irrelevance of centering at nonzero integer indices.

For the indicator of reaching one, convergence of every orbit is therefore equivalent to the left side of (5) divided by $X^2$ having liminf zero for **one** admissible triple of constants. Under convergence that sum vanishes identically for all sufficiently large $x$. Any fixed uniform power saving on all nonzero Fourier coefficients would also suffice by taking $\epsilon$ small enough. No such cancellation estimate is assumed or proved here.
