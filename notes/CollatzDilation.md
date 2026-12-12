# Exact profile at a near-resonant dilation

Let $f$ be a fixed bounded real label invariant under the shortcut Collatz map. Write $h,h_2$ for its natural means of orders one and two, and $v_f=h_2-h^2$. Set
$$
             x=\log_2 X,\quad\alpha=\log_2 3,\quad d=1-\alpha/2.
$$
We use [Resonance](CollatzResonance.md), R, [Smooth curves](CollatzCurves.md), SC, and their references RP (rotation profile) and LF (linear forms).

## 1. Result

Let $n$ be uniform on $[X,2X)\cap\mathbb Z$, and let the positive real number $t_X$ stay bounded above and away from zero. Put
$$
        C_X(t_X)=\mathbb E f(n) f(\lfloor t_X n\rfloor)-h^2 .
$$
Suppose there are integers $u,v$ depending on $X$ such that
$$
       \frac{v}{\sqrt x}\longrightarrow a\in\mathbb R,\qquad
       \frac{-\log_2|t_X-2^u3^v|}{x}
                       \longrightarrow b\in(0,\infty]              \tag{1}
$$
using $+\infty$ on exact equality. Then
$$
             C_X(t_X)\longrightarrow v_f\,F(a,b),\qquad
 F(a,b)=\int_{(1-b)_+}^1 \frac{\exp(-d^3a^2/s)}{\pi\sqrt{s(1-s)}}\,ds .
                                                                    \tag{2}
$$
For $a=0$ this reduces to $(2/\pi)\arcsin\sqrt{\min(1,b)}$ in units of the variance. At $b\ge1$ the multiplier is $\operatorname{erfc}(d^{3/2}|a|)$.

Every subsequential limit different from zero has this form on a further subsequence, by R (1). More precisely for fixed $c,C>0$ there is at most one approximant with $|v|\le C\sqrt x$ and error $\le X^{-c}$, for all large $X$, by rational separation. Thus this gives the full transition, including between distinct resonances of a fixed ratio, without an unspecified error threshold in the limiting law.

The formula remains true when we weight $n$ by a fixed continuous probability density on the rescaled octave, normalized to a probability. We prove that version too. For finite-valued labels there is a joint-law description. With probability $F(a,b)$ sample one color from the natural distribution for both positions. Otherwise sample independently. The same description works for finitely many labels by treating the vector as a single color.

## 2. Evolution until the resonance scale

First let $0<b<1$, put $w\in[1,2]$ with the stated density, and use the angular tests
$$
             g_x(\log_2 w),\qquad g_x(\log_2 w+\log_2 t_X),
          \qquad g_y(s)= f(\lfloor 2^{y+\{s\}}\rfloor).
$$
The marginal reductions of R §2 apply by fixed bounded shifts and octave changes. By approximation with step densities, it suffices to work on any fixed nondegenerate subinterval of the octave under uniform real $w$. We can also first take finite-valued labels and test joint indicators, by uniform approximation.

Fix $b<\Delta<1$, and put
$$
       Y=x-\lfloor (1-\Delta)x\rfloor,\qquad
       \beta=\{\alpha\lfloor(x-Y)/(2d)\rfloor\}.
$$
We claim that the product integral differs by $o(1)$ from the integral, in the same variable $w$, of the expected product at
$$
 g_Y(\log_2 w+\beta+\alpha\lfloor\sqrt x\,Z_1\rfloor),\qquad
 g_Y(\log_2 w+\log_2 t_X+\beta+\alpha\lfloor\sqrt x\,Z_2\rfloor),       \tag{3}
$$
where $Z_1,Z_2$ are independent centered normals of variance $(1-\Delta)/(4d^3)$.

Here is the modification of the torus construction of R, needed because the two slopes approach a resonance. Use $b<\sigma<\Delta$ and choose
$$
                0<\eta<\min(b,\sigma-b,\Delta)/1000 .
$$
At every height $Y\le y\le x$, take the real coordinate $u_0'=2^{y+\beta'}w$ of R §2 with arbitrary phase $\beta'$. After splitting by constant floors as there, partition into intervals of length $2^{\sigma x}$ in this coordinate. The discarded length is negligible since $\sigma<\Delta$. On such a full interval with left endpoint $a_0$ we may couple
$$
      (1,t_X)(u_0'-a_0)/2^P,\qquad P=\lfloor\eta x\rfloor,
$$
modulo one to the continuous uniform measure on the two-torus, with distance at most $2^{-5\eta x}$ outside probability $o(1)$.

Indeed $r=2^u3^v$ in (1) has numerator and denominator at most $2^{O(\sqrt x)}$. For every nonzero integer vector $(j,k)$ of height at most $2^{10\eta x}$ we have
$$
          |j+k t_X|\ge2^{-b x-o(x)}
$$
uniformly. If $j+k r=0$ use (1) directly, otherwise use rational separation and $|k(t_X-r)|\le 2^{-(b-10\eta)x+o(x)}$. Thus every such nonzero Fourier coefficient of the displayed torus sample has absolute value $\ll 2^{(\eta+b-\sigma)x+o(x)}$. Their sum is $o(1)$. The Fejér coupling of R §1 gives the assertion.

In particular the surrogate matrix in R §2 is now the identity. The actual input rounding error modulo the required low binary powers tends to zero, since the angular factors have bounded real slopes and the angular delays are $O(\sqrt x)$. One coupling works for both auxiliary common real shifts. Thus within a copy the two surrogate inputs have independent fresh bits after the delays. Between copies the bracket estimate of RP §2.2 works with the original derivatives in the auxiliary shifts, as in R §3. Consequently the empirical count law needed in LF §4 holds for a step with any fixed depth fraction $0<\theta\le d\eta/4$. The marginal crossing and freezing arguments are unchanged, since all calculations after the parity comparison are on the original inputs, with real marginal densities $O(2^{-y})$.

This proves the independent transition LF (3) at these heights. Take a fixed large $m$ and $\theta=1-\Delta^{1/m}$ small enough for the stated bound, and iterate $m$ times ending at $Y$, as in SC §1.3. The common rotation differs from $\beta$ by $O_m(x^{.45})$ rotation steps, harmless by RP (4). Telescoping the variances and ignoring the bounded rounding errors gives (3).

## 3. Identification at the lower height

Write $\delta_X=\log_2 t_X-(u+\alpha v)$, with $|\delta_X|=2^{-b x+o(x)}$. Replace $\log_2 t_X$ in (3) by $\alpha v$ modulo one. After integration in $w$ this costs at most
$$
                      O\left(\sqrt{\frac{\Delta-b}{b}}\right)+o(1)
                                                                    \tag{4}
$$
uniformly in both normal realizations. In fact for the new second angular input the real argument before flooring has density $O(2^{-Y})$ over the octave. Up to a wrap event of probability $O(|\delta_X|)$, the old argument differs by multiplication by $2^{\delta_X}$. Divide the octave into consecutive intervals on which the displacement before flooring has constant integer part. There are $O(1+2^Y|\delta_X|)$ such intervals. On each use both possible signed integer shifts, applying the equal-slope fair pair estimate through $l=\lfloor b x/2\rfloor$ bits and allowing $O(2^l)$ boundary inputs per interval. The total cost is
$$
 \ll \sqrt{\frac{1+\log(1+2^Y|\delta_X|)}l}
                 +(1+2^Y|\delta_X|)2^{l-Y}+|\delta_X|.
$$
This proves (4). When $b\ge1$ use this same argument immediately at $Y=x$ with $l=\lfloor x/2\rfloor$, which gives $o(1)$ directly, including for an exact ratio.

Now use SC §3 with one angular list, including the common varying phase. In the case $0<b<1$ the angular indices in (3) after the replacement divided by $\sqrt Y$ tend to
$$
                Z_1/\sqrt\Delta,\qquad (a+Z_2)/\sqrt\Delta.
$$
Thus the common-survivor probability is the meeting probability of two Brownian motions running independently from positions $0,a$ without merging to time $1-\Delta$, then coalescing for duration $\Delta$. This follows by Brownian scaling, and bounded convergence applies under the normal integral. Let $\Delta\downarrow b$ to remove (4). The case $b\ge1$ starts the coalescence at time zero, directly by SC §3. All remaining colors have independent natural laws.

For clarity the motion difference up to contact has variance rate $1/(2d^3)$. For any $0<r<1$ the probability of a zero in $[r,1]$ for standard Brownian motion from $z=\sqrt{2d^3}a$ is
$$
       \int_{\mathbb R} p_r(y-z)\,
                  \operatorname{erfc}\left(\frac{|y|}{\sqrt{2(1-r)}}\right)\,dy,
$$
where $p_r$ is the centered Gaussian density of variance $r$. Its derivative in $r$ is $-e^{-z^2/(2r)}/(\pi\sqrt{r(1-r)})$ by the heat equation on the two half lines and integration by parts. Indeed the derivative jump of the second factor in $y$ at zero is $-2\sqrt{2/(\pi(1-r))}$, multiplied by $p_r(-z)/2$. The integral tends to zero at $r=1$. Substituting $r=(1-b)_+$ by continuity yields (2), including the endpoint expression by reflection.

The proof also allows replacing $t_X n$ in (2) by $t_X n+B_X$ for real $B_X$ with $|B_X|\le X^{(1-b)_++o(1)}$. In (3) use $\log_2(t_X w+B_X/X)$ instead of $\log_2 t_X+\log_2 w$. The torus coupling uses only slopes and all marginal bounds persist. At the final comparison split also by the bounded number of octave pieces. The displacement is affine with the same slope contribution as before and an additional term $O(2^Y|B_X|/X)$ per piece. Counting pieces with fixed integer part as in (4), the same estimate holds with $|\delta_X|$ replaced by $|\delta_X|+|B_X|/X$.

## 4. All fixed ratios

Take $t>0$ outside $\mathcal S=\{2^u3^v:u,v\in\mathbb Z\}$. Define
$$
   L(t)=\limsup_{|v|\to\infty}
         \frac{-\log_2\min_{u\in\mathbb Z}|t-2^u3^v|}{v^2}
                    \in[0,\infty].
$$
The set of subsequential limits of $C_X(t)$ is exactly
$$
              [0,\ v_f\,m(L(t))],\qquad
  m(L)=\max_{0\le b\le1}
             \int_{1-b}^{1}
           \frac{\exp(-d^3 b/(Ls))}{\pi\sqrt{s(1-s)}}\,ds ,         \tag{5}
$$
where $m(0)=0$ and $m(+\infty)=1$. For $t\in\mathcal S$ the ordinary limit is $v_f$.

Indeed a nonzero subsequential limit for $t\notin\mathcal S$ requires (1) on a further subsequence with $|v|\to\infty$. If $L(t)<\infty$, (1) forces $b\le L(t)a^2$ and in particular rules out $L(t)=0$. Since $F$ decreases in $|a|$ and $F(a,b)=F(a,1)$ for $b\ge1$, this gives the upper bound. Positivity follows for every nonzero such limit by (2). Conversely for $L(t)>0$ choose approximants realizing the limit superior. For any fixed $0<b\le1$ take
$$
                      x=-b^{-1}\log_2|t-2^u3^v|
$$
up to bounded rounding. These give $a^2=b/L(t)$, after a choice of sign subsequence. This realizes all the positive values in (5) by continuity in $b$. The zero endpoint is also a subsequential limit, by compactness or by the same formula when $v_f=0$.

In particular, the entire closed interval in (5) depends only on one approximation exponent. The function $m$ is continuous and strictly increasing between its extreme values. Strictness follows by keeping a maximizing positive $b$ at the smaller positive $L$ and increasing $L$. Continuity at zero follows by splitting $b$ at any small fixed cutoff, using the arcsine mass below it and exponential decay above it.

## 5. Joint angular Fourier law

Assume $v_f>0$. Choose a nonzero integer $J$ with probability proportional to $|\widehat g_x(J)|^2$, where the coefficients are ordinary Fourier coefficients on the unit circle. Write $\langle z\rangle$ for the centered representative modulo one and put
$$
              H_x=\frac{\log_2 |J|}{x},\qquad
                    Q_x=\sqrt x\,\langle\alpha J\rangle .
$$
Then
$$
      \big(H_x,Q_x,(J\log_2 p\bmod 1)_{p\in\mathcal P}\big)
        \ \Longrightarrow\
        \left(1-S,\sqrt{\frac{d^3}{2\pi^2 S}}\,G,(U_p)_{p\in\mathcal P}\right)
                                                                   \tag{6}
$$
for any fixed finite set $\mathcal P$ of primes larger than three. Here $S$ has the arcsine law on $[0,1]$, $G$ is standard normal, and the $U_p$ are uniform on the circle, all independent before the indicated transformations. Thus the size of a sampled angular frequency determines the variance of its near-resonance with $\log_2 3$.

Indeed $\int g_x\to h$ and the variance tends to $v_f$ by partial summation. Write $e(u)=\exp(2\pi i u)$. By Parseval,
$$
            \mathbb E e(J\theta)=
   \frac{\int_0^1 g_x(s)g_x(s+\theta)\,ds-(\int g_x)^2}
                      {\operatorname{Var}(g_x)} .
$$
For arbitrary $\theta=\theta_X$, the integral equals the corresponding dilation product with $t_X=2^{\{\theta\}}$ and log-uniform weight on the original octave, up to $o(1)$ by §2's marginal comparisons. In particular $\langle\alpha J\rangle\to0$ in probability by RP (4).

Fix $0<b<1$, $w\ne0$, $a\in\mathbb R$ and integer coefficients $r_p$. Set
$$
        \theta=\lfloor a\sqrt x\rfloor\alpha +w X^{-b}
                             +\sum_p r_p\log_2 p .
$$
If the coefficients are all zero, $t_X$ satisfies (1) using $v=\lfloor a\sqrt x\rfloor$ and $u=-\lfloor\theta\rfloor$, even on a wrap. If some coefficient is nonzero, R (1) excludes nonvanishing covariance. Indeed before introducing $w X^{-b}$, and using the same $u$, the resulting rational dilation has numerator and denominator $2^{O(\sqrt x)}$ and differs from every member of $\mathcal S$ by unique factorization. Candidate approximants of bounded size in R also have heights $2^{O(\sqrt x)}$, and rational separation dominates the perturbation. The log-uniform weight is allowed here since the proof of R works on any fixed interior interval and hence under continuous weights.

Using $\langle\alpha J\rangle\to0$ in probability to remove the integer rounding, this gives
$$
 \lim\mathbb E\left[
     e\left(aQ_x+\sum_p r_p J\log_2 p\right)e(wX^{-b}J)\right]
        =\mathbf1_{\{r=0\}}F(a,b).                                  \tag{7}
$$
At $w=0$ the same calculation yields $\mathbf1_{\{r=0\}}F(a,1)$.

Integrate (7) in $w$ against the standard Gaussian law, replacing its last factor by $\exp(-2\pi^2 J^2 X^{-2b})$. This lies between zero and one and uniformly approximates $\mathbf1_{\{H_x\le b\}}$ outside any fixed neighborhood of $b$. With $a=0,r=0$, sandwiching the sharp test with this smooth test at $b\pm\epsilon$ gives $\Pr(H_x\le b)\to F(0,b)$ by continuity. Hence the replacement by the sharp test costs $o(1)$ also at general $a,r$. The right side of (7) is precisely the resulting expectation for the law in (6), since the Gaussian with variance $d^3/(2\pi^2 S)$ gives the factor $\exp(-d^3 a^2/S)$. Tightness of $Q_x$ follows from the characteristic function limit at $w=0,r=0$, continuous at $a=0$. The sharp cutoffs and character tests now give (6) by uniqueness.
