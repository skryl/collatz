# A logarithmic range for the sharp coverage rate

Use [Supercritical coverage](CollatzSupercritical.md) (SC), [Rotation profile](CollatzRotationProfile.md) (RP), [Critical sets](CollatzCriticalSets.md) (CS), [Early range](CollatzEarlyRange.md) (ER) and [Angular concentration by sparse frequencies](CollatzHighpass.md) (HP). Throughout $T(2n)=n$, $T(2n+1)=3n+2$, $\alpha=\log_2 3$, $d=1-\alpha/2$, and $f$ is a binary invariant label of natural mean $0<h<1$. Write
$$
 x=\log_2 X,\qquad a=\log_2 D,\qquad A=a/\sqrt x,\qquad
 M_X(D)=X^{-1}\#\{1\le n\le X:\ \forall\,0\le i<D,\ f(n+i)=0\}.
$$
Unsubscripted logs are natural. The constants $\rho_h,\kappa$ are those of SC.

**Theorem 1.** For some $b_h>0$, if $A\to\infty$ and $A\le b_h\log x$, then
$$
                 -\log M_X(D)\sim \frac{\rho_h}{\kappa-\alpha}\,A .
                                                                     \tag{1}
$$
Furthermore there are constants $c_h,C_h>0$ such that for all sufficiently large $x$ and $A\ge1$,
$$
                       M_X(D)\le C_h\exp(-c_h\min(A,\log x)).                \tag{2}
$$
Thus the inverse-logarithm power saving applies already for $D$ of order $2^{\epsilon\sqrt x\log x}$ for every fixed $\epsilon>0$. Under a counterexample to Collatz the indicator of a visit to one has $0<h<1$ by [Natural density](CollatzNaturalDensity.md), so improving the rate in (1) to a superlinear exponent along even one such sequence would prove the conjecture. No such improvement is claimed.

The new point of the proof is that a **polynomial** number of rotation labels can be compared simultaneously at a descent step, with an error bounded by a negative power of $x$. Use many independent shifts of one common anchor. The corresponding Brownian copies are independent of each other. They need not be independent of the lower labels. This last dependence is handled by the small number of changes in the lower label as its rotation index varies. Sections 1–3 do not use HP.

## 1. Many copies in the Brownian approximation

Write
$$
 g_x(s)=f(\lfloor2^{x+\{s\}}\rfloor),\qquad
 v=\lfloor x/100\rfloor,\quad y=x-v,\quad T_*=\lfloor v/d\rfloor,\quad
 H=2^{v-(\log x)^2}.
$$
Set $\gamma=10^{-6}$, $R=\lfloor x^\gamma\rfloor$. Let $0\le j_i\le x^{.55}$ be integer indices, $1\le i\le m\le x^{\gamma/100}$. On a piece with all $p_i=\lfloor s+\alpha j_i\rfloor$ constant, write $\beta_i=3^{j_i}2^{-p_i}$. On any interval of length $2^{x/2}$ in the variable $u=2^{x+s}$ within that piece, take $u$ uniform and $z_r,\ 1\le r\le R$, independent uniform on $[0,H]$, independent of $u$. Let $q_{ri}$ count odd inputs in $T_*$ steps from $\lfloor\beta_i(u+z_r)\rfloor$, and set
$$
              V_{ri}=j_i/\sqrt x+(q_{ri}-T_*/2)/(d\sqrt x).
$$
There is a coupling with $R$ independent copies of a coalescing Brownian system $B_i$ starting at $j_i/\sqrt x$ of variance rate $1/(4d^3)$ such that
$$
       \Pr\{\max_{r,i}|V_{ri}-B_{ri}(v/x)|> x^{-10\gamma}\}
                                           \ll x^{-10\gamma}.         \tag{3}
$$

This is SC §2 with a changed dimension. We specify the checks. The total number of coordinates is $D_0\le x^{2\gamma}$. The exceptional events for initial and terminal time changes and pair brackets in SC §2.1 cost at most $O(D_0^2 x^{-2})$. Indeed the estimates there are per pair, including the distinct-copy estimate of RP §2.2, which uses only two independent shifts. All signs of active rows still flip with the same next bit. All deletions in SC §2.2 are within one copy, with $r_*=x^{-.0003}$ as distance cutoff. Retained coordinates in different copies do not meet in the Brownian construction. The per-block Gaussian contact and martingale maximal bounds cost $O(D_0^2 e^{-c_1 r_*^2 x^{.001}})$. The joint conditional smoothing comparison, summed over blocks and averaged over initial histories, costs
$$
        O\left(x^{.02}(D_0^2 x^{.004-.10}
                                +D_0^3 x^{.006-.03})\right)
                                             =O(x^{-.002}).
$$
In particular its partial derivative bounds are independent of dimension, as in SC. Per-coordinate errors while retained are $O(x^{-.001}\log x)$. The remaining deletion-edge error, both in probability and in position after following all partners, is $O(D_0 r_*^{1/4})$. These estimates imply (3). Coupling separately on each interval with its uniform linear law suffices. The change to the actual angular weight within that interval costs $O(2^{-x/2})$ in total variation.

## 2. A power-saving descent for whole label vectors

For any test $\Phi:\{0,1\}^m\to[0,1]$ define
$$
 F_x(j)=\int_0^1\Phi\big((g_x(s+j_i\alpha))_{i=1}^m\big)\,ds .
$$
For some absolute $c>0$, uniformly for all such tests and index sets in §1,
$$
  F_x(j)=\mathbb E F_y\big((\lfloor\sqrt x B_i(v/x)\rfloor)_i\big)
                                                     +O(x^{-c}).   \tag{4}
$$
Thus the comparison holds in total variation, with no factor for the number of assignments.

For the proof, first take the unshifted counts $V_i$ at $z=0$. Set $C_x=T_*/2+x^{.45}$, and $k_i=\lceil C_x+\sqrt x V_i\rceil$. By RP §4 the upper labels can be replaced by $g_y(s+k_i\alpha)$ at cost $O(mx^{-.05})$. Indeed at the first slope crossing there, with odd count $q$, one has $0\le k_i-j_i-q\le 3 x^{.45}$ except for super-polynomially small tails by RP (7) and its binomial proof. Sum the pair bounds of RP §4 over this entire range beginning at the stopped prefix, without conditioning on $V_i$. This works for any bounded test as the error is a probability that a coordinate differs.

In the resulting integral replace $u$ by $u+z_r$, averaging over the $R$ copies. This costs $O((1+m)H2^{-x})$ in endpoint and weight errors and at the boundaries of the upper pieces. Freeze the lower labels at $u$, still using the shifted counts $V_{ri}$. All possible integer indices $k_i$ lie in $[-C x,C x]$ for an absolute $C$. For each such index the lower function has $O(2^y)$ breakpoints on the octave. Thus freezing costs $O(x H2^{-v})$ by a union bound, smaller than any inverse power. Discarding leftover intervals on partition into §1 intervals costs $O((1+m)2^{-x/2})$.

Write $I_i$ for the integers within $3\sqrt x\log x$ of $C_x+j_i$. The strings
$$
                   (g_y(s+l\alpha))_{l\in I_i}
$$
have expected total number of changes $O(m\log x)$ under uniform angle, counting each string separately. This follows by summing RP (4) over the indicated edges. Thus outside a set of angular mass $O(m x^{-\gamma/3}\log x)$ their total changes are at most $x^{\gamma/3}$. No assertion on a single linear interval is needed for this observation.

Consider every possible array of strings satisfying this last restriction, extending each of them constantly at its ends. The number of arrays is bounded by $\exp(O(x^{\gamma/3}\log x))$, by specifying their initial bits and change locations. For one such array $w$, define the two tests on a vector $b$ as follows.

* Apply $\Phi$ to the values of the strings at $\lceil C_x+\sqrt x b_i\rceil$.
* Test if any coordinate $C_x+\sqrt x b_i$ lies within $2x^{1/2-10\gamma}$ of a change of the corresponding string.

For a Brownian copy $b=B(v/x)$ the second test has mean $O(x^{\gamma/3-10\gamma})$ by the uniform bounded marginal densities, even for arrays with repeated starting points. By Hoeffding, with probability $1-O(x^{-100})$ the empirical means over all Brownian copies agree with their expectations to $x^{-\gamma/6}$ for both tests and **all** these arrays. Indeed $R x^{-\gamma/3}\gg x^{2\gamma/3}$ absorbs the logarithm of their number. We use this at each interval separately under its uniform law. Only one $\Phi$ is needed, and the bounds are independent of its choice.

Outside a further super-polynomially small Gaussian tail, every Brownian endpoint is within $\log x$ of its starting position, in scaled units. On (3)'s good event the actual indices are then in the indicated strings.
For the array given by the actual lower labels, substituting Brownian values in the empirical first test therefore costs at most the empirical second test. Its expectation bound, the two Hoeffding bounds, and all discarded probabilities together cost $O(x^{-c})$ after integration. The comparison in the other direction with the theoretical expectation uses the same empirical controls and extends from the strings to the full lower functions by the Gaussian tail. This replaces the empirical arithmetic integral by an independent Brownian expectation at each angle, even though the labels and coupled copies may originally be dependent. Finally subtract $\lfloor C_x\rfloor$ using angular translation invariance. Changing the remaining integers to $\lfloor\sqrt x B_i(v/x)\rfloor$ costs $O(m/\sqrt y)$ by RP (4). This proves (4).

## 3. A common comparison up to the last height

Use the height schedule $x_0=x$, $x_{l+1}=x_l-\lfloor x_l/100\rfloor$ to the first $x_N\le x^{.97}$, and write $t_l=1-x_l/x$. For $m\le x^{\gamma/200}$ and initial index diameter at most $x^{.53}$,
$$
  F_x(j)=\mathbb E F_{x_N}\big((\lfloor\sqrt x B_i(t_N)\rfloor)_i\big)
                                                      +O(x^{-c}),    \tag{5}
$$
where $c>0$ can decrease at each occurrence. The same holds for the left hand side using angular weight $(\log 2)2^s$, reducing the dimension exponent to a smaller absolute $\tau>0$ if necessary.

Indeed at each application use common integer translation of the indices to make the smallest zero. On scaling back, the same integer translation of Brownian starting indices is exact. The span condition holds except for super-polynomially small Brownian tails since $.97\cdot .55>.53$. Round initial positions at each step as in SC §3.2. Coalescing their union with the unrounded ones bounds the expected displacement in integer units by one, and a further rounding costs at most one more unit.
Thus RP (4) costs $O(m/\sqrt{x_{l+1}})$ and these losses and (4) sum to another power saving over $O(\log x)$ steps. For the weight use the final argument of SC §3.2, averaging the initial integral over $\lfloor x^{.1}\rfloor$ consecutive rotations at cost $O(mx^{-.4})$ by RP (4). The averaged weight is within $O(x^{-c})$ of one by interval discrepancy and bounded variation.

Here is the corresponding comparison with charged states. For a uniform integer $Z$ on $[2^x,2^{x+1})$ take
$$
                w_i=3^{k_i}Z+b_i,\qquad
                0\le k_i\le\sqrt x\log x,\quad |b_i|\le e^{x^{.53}},
                      \qquad m\le x^\tau .                          \tag{6}
$$
Replace the left hand side of (5) by $\mathbb E\Phi((f(w_i))_i)$ and the Brownian starting points by $k_i/(d\sqrt x)$. Then (5) still holds. This follows exactly as in SC §4. Replace the states by angular references with integer indices $\lfloor k_i/d\rfloor$, losing $O(mx^{-.23})$ by the fair pair comparison there, and apply weighted (5). The shift by less than one in Brownian starting index costs $O(m/\sqrt x)$ by coalescing the union to time $t_N$ and using reflection. These arguments compare whole label vectors by probability of disagreement.

## 4. A relative comparison on logarithmic spans

Use $Q_h(S)=\mathbb E(1-h)^{K}$ with $K$ the number of Brownian classes alive at time one from a finite set $S$, as in SC. For (6) write $S=\{k_i/(d\sqrt x)\}$. For the rotation law in (5), put $S=\{j_i/\sqrt x\}$.

**Theorem 2.** In either model, for $m\le x^\tau$ as in (6), if the diameter of $S$ is $O((\log x)^C)$ for a fixed $C$, the whole label vector is within $O_{B,C,f}((\log x)^{-B})$ in total variation of the time-one coalescing Brownian labels, for every fixed $B>0$. The latter labels are assigned independently on distinct surviving classes with success probability $h$.

Furthermore, for some $b'_h>0$, when $\operatorname{diam} S\le b'_h\log x$ one has the relative comparison
$$
         \Pr\{\text{all labels zero}\}
                  =\left(1+O_{B,f}((\log x)^{-B})\right) Q_h(S).       \tag{7}
$$
This last conclusion extends to all $m\le x^2$ in the charged model (6).

To prove this, first use (5) for families of size at most $x^\tau$. Freeze the Brownian partition at $t'=1-x^{-.005}$ as in SC §3.2. The probability of any further merger before time one is $O(m^2 x^{-.005})$ by the pair reflection formula. Ignoring it we continue each survivor independently from $t'$ to $t_N$. Conditional on positions and partition at $t'$, and an independent uniform angle $s$, this gives $K'$ independent binary labels, where $K'$ is the number of these survivors. Their failure probabilities as functions of $s$ average $1-g_{x_N}$ over translates by $\alpha$ times the floor of a normal variable with arbitrary center and standard deviation comparable to $x^{.4975}$. One may insert an additional independent shift by a uniform integer among $0,\ldots,J-1$ with $J=\lfloor x^{.49}\rfloor$, at a uniform cost $O(x^{-.0075})$ per factor by normal density variation.

Apply HP (1) at $x_N\asymp x^{.97}$. By [Density and clocks (1)](CollatzDensityClocks.md), each failure probability differs from $1-h$ by a term of supremum norm at most
$$
                        \Delta=O_{B',f}((\log x)^{-B'})
$$
plus one of $L^1$ norm $O_{B',f}(x^{-c})$ for any fixed $B'>0$, with $c>0$ independent of $B'$. Indeed $(\sqrt{x_N}/J)^{1/2}\ll x^{-.0025}$, and both bounds are preserved by translates and mixtures.
By summing adjacent survival probabilities, $\mathbb E K'\ll1+\operatorname{diam} S$. Coupling each color to a Bernoulli color of parameter $h$ and summing the integrated costs thus proves the total variation claim, taking $B'>B+C+1$. This uses the estimate for arbitrary tests in (5).

For the all-zero event, clip each factor to $[1-h-\Delta,1-h+\Delta]$. This costs only $O_{B',f}(K'x^{-c})$ in the integral of the product by telescoping. The clipped product lies between $(1-h-\Delta)^{K'}$ and $(1-h+\Delta)^{K'}$. Replacing $K'$ by the count at time one costs at most the previous merger exception. Together with (5), these comparisons place the all-zero probability between $Q_{h+\Delta}(S)$ and $Q_{h-\Delta}(S)$, up to additive errors $O_{B',f}(x^{-c})$ with $c>0$ still independent of $B'$.

We obtain the same sandwich with $m\le x^2$ in (6). Use the mesh argument of SC §4 with a power width. In more detail take $c_0>0$ in SC (4), choose $0<\epsilon<\min(c_0/4,.01)$ and set $s_0=\lfloor x^{1-\epsilon}\rfloor$. The preparation there gives at most $x^\epsilon$ classes, centered displacements bounded by $x^{1/2-\epsilon/3}$, and polynomial offsets, except with probability $O(x^{-c})$. This uses only the span $O(\sqrt x\log x)$, as in the displayed recursion in SC §4. In scaled coordinates use cells of length $\xi=x^{-b}$ with $0<b<\min(\tau/4,\epsilon/10)$, selecting an initial least and greatest charge in each occupied cell. There are at most $O(\xi^{-1}\log x)\le x^\tau$ selections.
From the prepared prefix follow the classes in that cell another $\lfloor x/8\rfloor$ bits. As in SC §4, the probability of a surviving class with neither selected representative is bounded by the sum of survival probabilities on the current sorted adjacent pairs minus that of the selected pair. By SC (4) and the cubic remainder of the error function this costs
$$
                O(\xi^3+x^{-\epsilon/3}+x^{\epsilon-c_0})
$$
per cell, summable with a power saving. Indeed each gap is now $O((\xi+x^{-\epsilon/3})\sqrt x)$, and the sum of the adjacent gaps differs from the selected gap by $O(x^{1/2-\epsilon/3})$. All tests here use fewer than $x/3$ binary digits of $Z$, incurring exponentially small period errors. For the Brownian comparisons CS §2 costs $O(\xi^3)$ per cell independently of the color probabilities. This proves the sandwich with a possibly reduced absolute power saving.

For any finite starting set $S$, and any $0<p<1$, define
$$
                   r(p)=\frac{\log(1-p)}{\log(1-h)}.
$$
By Jensen,
$$
 \begin{array}{ll}
          Q_h(S)^{r(p)}\le Q_p(S)\le Q_h(S),&p\ge h,\\
          Q_h(S)\le Q_p(S)\le Q_h(S)^{r(p)},&p\le h .
 \end{array}                                                        \tag{8}
$$
By reflection and Jensen,
$$
     Q_h(S)\ge (1-h)^{\,1+2d^{3/2}\operatorname{diam} S/\sqrt\pi}.
$$
Take $b'_h>0$ sufficiently small that this is $\gg_h x^{-c/2}$ on the stated span. The power errors are thus negligible in relative terms. Equation (8) bounds the remaining relative errors by $O_h(\Delta\log x)$, proving (7) with $B'>B+1$.

## 5. From charged states to intervals

We give the modifications of SC §5 to check the varying errors. Take first an integer octave $[2^x,2^{x+1})$ and dyadic width $D=2^a$, with $A\to\infty$ and $A\le b_0\log x$ for a sufficiently small fixed $b_0$.
Use $M=\lceil44a\log2\rceil$ low binary bits and apply (7) on the remaining suffix at height $y=x-M$. The event of successful preparation in SC §5 has complement of probability $O(e^{-c_1 a})$, since the first slope crossings there fail with at most that probability. There are $O(M^2)\le y^2$ charged classes, counts $q_i\le M\le\sqrt y\log y$ by the choice of $b_0$, and offsets bounded by $\exp(O(M))\le\exp(y^{.53})$. The comparison is uniform conditionally on this prefix and the suffix law differs from the uniform octave by an exponentially small endpoint error. In particular $b_0$ can be chosen so that every possible span satisfies the hypothesis of (7). Write $\Lambda=1/(\kappa-\alpha)$ and $S=\{q_i/(d\sqrt y)\}$.

For each fixed $\nu>0$ small enough the span of $S$ is at most $(\Lambda+\nu)A$ with probability $1-o(1)$ by ER, since $y/x\to1$. In the other direction there is a mesh of $[0,(\Lambda-\nu)A]$ of width $\asymp x^{-.01}$ such that, except with probability $O_\nu(x^{-c_2})$, every mesh point is within $O(x^{-.2})$ of a common translate of $S$. Indeed take a regular mesh including both endpoints and multiply by $\sqrt x$. Round these values down to multiples $j$ of the fixed block length in ER §3. The smallest positive $j$ is $\gg x^{.49}$. As in SC §5, except with probability $O_\nu(e^{-c_\nu j})$ one can select a path of count $j$ at date $L=a+\lfloor\alpha j\rfloor-v_0$ on the prefix through that date, for fixed padding $v_0$. Apply the binomial bound to its remaining increments to get count $(M-a)/2+dj+O(x^{.3})$ at $M$, except with probability $O(e^{-x^{.08}})$. Use the all-even word of length $a$ for $j=0$.
Sum the exceptions over $O(A x^{.01})$ choices. The scale change costs $O(A^2/\sqrt x)$ as in SC. Brownian pair comparison for these mesh errors costs $O(A x^{.01-.2})$ in the all-zero probability, and refining to the interval costs $O(A x^{-.02})$ by RP §7.1. Neither estimate depends on the color probability.

Consequently, by (7) and monotonicity, for some absolute $c_3>0$ the octave miss probability $P_x$ satisfies
$$
 \begin{aligned}
 P_x&\ge (1-o(1))\Psi_h((\Lambda+\nu)A),\\
 P_x&\le (1+o(1))\Psi_h((\Lambda-\nu)A)
                                      +O_{f,\nu}(x^{-c_3}).
 \end{aligned}                                                       \tag{9}
$$
Here the lower bound uses only the qualitative probability of the outer span, which thus costs a multiplicative error. We have assumed the fixed margin $\nu$ small enough that the ER paths fit by date $M$, exactly as in SC §5.

By the Brownian rate $-\log\Psi_h(B)\sim\rho_h B$, choosing $b_0$ sufficiently small in terms of $h$ makes the last error negligible relative to the main term throughout $A\le b_0\log x$. Send $\nu\downarrow0$ to get (1) on the octave. For general widths sandwich between adjacent dyadic widths. For anchors through $X$ use dyadic octaves down to $X/2^{\lceil\log x\rceil}$, the lower binary logarithms changing by $O(\log x)$ and hence $A$ changing by a relative $o(1)$. Take $b_h$ less than $b_0/2$ to allow for these changes and small enough that the remainder fraction $O(x^{-\log 2})$ is negligible. The octave conclusions are uniform by the sequential criterion. This proves (1).

For $A\le b_h\log x$, (1) gives the upper bound $M_X(D)\le C_h\exp(-\rho_h\Lambda A/2)$ for all sufficiently large $x$. To justify uniformity, if this bound with $C_h=1$ were to fail along a sequence, either $A$ would stay bounded on a subsequence or a subsequence would contradict (1). In the bounded case any positive limiting $A$ gives $M_X(D)\to\Psi_h(\Lambda A)$ by CS, and $\Psi_h(B)\le\exp(-\rho_h B)$ by the interval rate inequality of RP §7.1. Finally for larger $A$ use monotonicity at the dyadic width with log rounded down from $b_h\sqrt x\log x$. This proves (2).
