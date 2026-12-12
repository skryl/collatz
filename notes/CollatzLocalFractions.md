# Collatz basin variance at every fixed power scale

## Statement and status

Let $T$ be the shortcut map and let $f$ be a $\{0,1\}$-valued function on the positive integers satisfying $f=f\circ T$. Suppose that $f$ and $1-f$ both have positive lower natural means. Let $h=h_X$ be any number in $[0,1]$, for example the sample mean of the moving averages. For every **fixed** $0<\lambda<1$ put $D=\lfloor X^\lambda\rfloor$. Then
$$
 \liminf_{X\to\infty}\frac1X\sum_{X\le n<2X}
 \left(\frac1D\sum_{j=0}^{D-1}f(n+j)-h\right)^2>0.                     \tag{1}
$$

The variance deduction itself uses the elementary quantitative progression estimate, [Theorem 2 of the progression estimates](CollatzProgressions.md). Its application to Collatz uses recent density results. The lower bound may depend on $\lambda$ and the two lower means, uniformly in the choice of center. The proof does not guarantee all-zero windows at power widths. In particular, the inequality is compatible with there being at least one successful start in every such window. Taking the sample mean as center forces proportions on both sides of it separated from it by positive constants on families of positive proportion, by first moments and boundedness. For the basin of $1$, both positive lower density assertions in case of a counterexample follow from [Mazur, Corollary 1.2 and the positive-density theorem](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf). Hence vanishing variance at any single fixed power width on any unbounded sequence would prove Collatz. Equivalent formulations use concentration in probability about the sample mean or an $o(1)$ triangularly weighted mean of centered pair correlations at displacements $<D$. If one wishes to center at the natural density, its existence is supplied by [Leen's minimum law](https://doi.org/10.5281/zenodo.23268759) or [the elementary density argument, Theorem 1](CollatzDensityClocks.md).

## Pair estimates and log coordinates

Write $\alpha=\log_2 3$, $d=1-\alpha/2>0$, and on $0\le s<1$ set
$$
 g_x(s)=f(\lfloor 2^{x+s}\rfloor),\qquad u_x=g_x-h
$$
with periodic extension. Real $x$ is permitted. The center $h$ is held constant through comparisons between scales for a given $X$.

We use [Leen's pair estimates, Section 2](https://doi.org/10.5281/zenodo.23268751), also proved in [the fair pair bounds, equations (3)–(4)](CollatzFairPairProof.md). Two affine starts $n,3^j n+b$ have different labels on a proportion at most
$$
 C(1+j+\sqrt{|b|/3^j})/\sqrt t
$$
of any complete period of $2^t$ possible $n$, since off the exceptional residues the two starts merge. At $j=0$ the bound improves to $C\sqrt{(1+\log(1+|b|))/t}$. The latter also applies on any odd-stride progression of length $L$ with boundary loss $O(2^t/L)$ as long as both starts are positive. All such applications can use $t=\lfloor \frac12\log_2 L\rfloor$.

For $|v|\le x/2$ integer and real $x$ large,
$$
 \|g_{x+v}-g_x\|_1\ll (1+|v|)/\sqrt x.                                \tag{2}
$$
For $v<0$, apply the positive-shift argument at $x+v\ge x/2$. It does not require an upper bound on the positive shift. For $v\ge0$ proceed as follows. Conditional on $n=\lfloor 2^{x+s}\rfloor$ the higher integer has the form $2^v n+r$ with $0\le r<2^v$. Its $v$-th iterate is $3^j n+b$, $j\le v$, $0\le b<2\cdot3^j$ by the parity affine formula. Each cell of $(n,r)$ has $s$-length $O(2^{-x-v})$. The first pair estimate at $t=\lfloor x/2\rfloor$ summed over $r$ proves (2). Likewise
$$
 \|g_x(\cdot+\alpha)-g_x\|_1\ll x^{-1/2}.                                \tag{3}
$$
Before reducing $s+\alpha$ modulo one, the new argument of $f$ is $3n+b$ with $0\le b\le2$, so the same pair estimate applies. The reduction costs (2) with $v=1,2$. In particular for any real $z$ with $|z|\le x/3$,
$$
 \|g_{x+z}(\cdot)-g_x(\cdot+z)\|_1\ll (1+|z|)/\sqrt x.                 \tag{4}
$$
Here split according to $\lfloor s+z\rfloor$ and apply (2) on each of the at most two pieces.

For some $m_0>0$ depending only on the two lower means, $\|u_x\|_2^2\ge m_0$ eventually, uniformly in the center. Indeed both labels occupy a fraction at least $\rho_0>0$ of the prefix through $2^{x+1}$ for large $x$. Fix $J$ with $2^{-J}<\rho_0/2$ and discard the prefix through $2^{x+1-J}$. In the remaining $J$ dyadic bands each label occupies ordinary length at least $(\rho_0/2)2^{x+1}-O(1)$ in total. Passing to $s$ coordinates and summing the band integrals thus gives a positive lower bound there. By (2) for these finitely many shifts the mean of $g_x$ is bounded away from zero and one. Its variance bounds $\|u_x\|_2^2$ below, proving the claim.

With $\nu_j=j\alpha-\operatorname{round}(j\alpha)$, (3) implies for each fixed large $A$ that
$$
 \sum_{|\nu_j|>A/\sqrt x}|\widehat u_x(j)|^2\ll 1/A.                    \tag{5}
$$
Indeed telescope (3) for translations by $m\alpha$ and average the squared $L^2$ difference, bounded by the $L^1$ difference, over $1\le m\le \lceil 2\sqrt x/A\rceil$. The geometric sum bounds the mean of $|e^{2\pi i m\nu_j}-1|^2$ below by a positive constant on the stated range. This use of the rotation estimate is related to [supplement C96 of rStation paper 265](https://rstation.ai/problems/collatz/papers/265/v1).

There is also a spatial cutoff. For any fixed $0<\eta<1/4$,
$$
 \limsup_{x\to\infty}\sum_{|j|>2^{(1-\eta)x}}|\widehat u_x(j)|^2
 \ll \sqrt\eta.                                                       \tag{6}
$$
Average the squared translation difference over uniform $0\le t\le w=2^{-(1-\eta)x}$. The wraparound has measure $O(w)$. For each $s$ the new integer lies within $C2^{\eta x}$ of the old one, and each displacement occupies a fraction $O(2^{-\eta x})$ of the $t$ interval, by change of variables. Summing in the order displacement, initial integer, the improved pair estimate bounds the average by $O(\sqrt\eta)+o(1)$. The multiplier on $|j|>1/w$ is again bounded below.

## Averaging over an exact binary block

For $0<\gamma<1$ fixed, uniformly as $x\to\infty$ over integers $1\le k\le\gamma x/200$ and real or complex tests with $|G|\le1$, $\operatorname{Lip}(G)\le2^{x-\gamma x}$, we have
$$
 \int G u_x
 =\mathbb E_{p\sim\mathrm{Bin}(k,1/2)}\int G u_{x-k+\alpha p}+o(1).       \tag{7}
$$
The integrals run over the unit circle. We give the argument, since a pointwise comparison for each residue of a binary block would be insufficient.

Put $Q=2^{x-k}$ and substitute $z=2^{x-k+s}$. Split $Q\le z<2Q$ into complete unit intervals $[q,q+1)$, discarding two end pieces. Freezing the weight $G(\log_2(z/Q))/(z\log 2)$ at $q$ costs $O((1+\operatorname{Lip}G)/Q)=o(1)$ in total variation, including the endpoints. On a full cell $r=\lfloor 2^k(z-q)\rfloor$ runs uniformly through the $2^k$ residues. Its parity word runs uniformly through the binary words of length $k$. If there are $p$ ones, invariance gives the label of
$$
 T^k(2^k q+r)=3^p q+b_r,\qquad b_r=T^k(r),\quad 0\le b_r<2\cdot 3^p.
$$
Use $T(0)=0$ just for this affine identity. Write $b_r=b+e3^p$ with $0\le b<3^p$ and $e=0,1$. Shifting the sum in $q$ by $e$ removes $e$ at another cost $O((1+\operatorname{Lip}G)/Q)$. This avoids any assumption that the intercept is less than $3^p$.

Partition the $q$ interval into complete runs of $L=\lfloor2^{\gamma x/2}\rfloor$ consecutive integers and an incomplete remainder. Discard the latter and freeze the weight in each run, at total cost $O((1+\operatorname{Lip}G)L/Q)=o(1)$. Fix a parity word with $p$ ones. On each run starting at $q_0$ the label average on the progression $3^p q+b$ differs by $O_\gamma(x^{-1/4}\log x)$ from its average on the full interval of length $3^p L$ starting at $3^p q_0+b$, by [Theorem 2 of the progression estimates](CollatzProgressions.md). Indeed $p\le k\le0.02\log_2 L$ for large $x$. Moving the left endpoint to $3^p q_0$ costs at most $1/L$. The resulting average is precisely the unweighted average of $f(\lfloor 3^p z\rfloor)$ on $[q_0,q_0+L)$. Unfreeze the weights and average the parity word, which has binomial odd count. This proves (7), also for $u$ after subtracting the constant. There is no error proportional to the number of binary words since this is a probability average.

## Comparing the binomial scales

Fix $k/x$ bounded away from zero and at most $\gamma/200$ and write $y=x-d k-x^{3/5}$. We will use (7) with a fixed exponential margin in the test Lipschitz bound. There is a probability average of circle rotations $P$ such that
$$
 \int G u_x=\int G P u_y+o(1),\qquad
 \inf_{|\nu_j|\le A/\sqrt y}|\widehat P(j)|\ge c_A>0                  \tag{8}
$$
for every fixed $A$ and all sufficiently large $x$. The number $c_A$ can be very small.

For a binomial $p$ as in (7), put $x_p=x-k+\alpha p$. On the event $|p-k/2|\le x^{11/20}$, whose probability tends to one, apply (7) again at $x_p$ for $k'_p=\lfloor(x_p-y)/d\rfloor\asymp x^{3/5}$ steps. The test still meets the hypothesis of (7) at $x_p$ with $\gamma/2$ in place of $\gamma$, since $x_p\ge x-k$ and $k'_p=o(x)$. Conditional on $p$, take $p'\sim\mathrm{Bin}(k'_p,1/2)$. Uniformly off another event of vanishing probability, $|p'-k'_p/2|\le x^{2/5}$. The final log scale is $y+z$ with
$$
 z=x-y-k-k'_p+\alpha(p+p')=O(x^{2/5}).
$$
By (4) its profile differs in $L^1$ by $o(1)$ from $u_y(\cdot+x-y+\alpha(p+p'))$. Define $P$ as this averaged rotation, taking any rotation on the negligible discarded events. Its multiplier on $j$ is, up to $o(1)$ uniformly in $j$,
$$
 e^{2\pi i j(x-y)}\mathbb E e^{2\pi i \nu_j(p+p')}.
$$
For $|\nu_j|\le A/\sqrt y$, replace $p+p'$ by
$$
 p+\frac{x-k+\alpha p-y}{2d}=\frac{x-k-y}{2d}+\frac{p}{d}
$$
with error $o_A(1)$ in the exponential. The multiplier therefore has modulus $|\cos(\pi\nu_j/d)|^k+o_A(1)$, bounded below as asserted. Keeping the extra rotations from the second comparison is important because on the first descent alone the log scales fluctuate by order $\sqrt x$.

## Iteration

Suppose (1) fails along a sequence with $x=\log_2 X$. Set $b=1-\lambda$. Then the low Fourier energy
$$
 \sum_{|j|\le2^{a x}} |\widehat u_x(j)|^2=o(1)                         \tag{9}
$$
for every fixed $a<b$. Indeed, pairing $u_x$ against any bounded Lipschitz test of height one and Lipschitz bound $C2^{a x}$ gives $o(1)$ uniformly. Substitute $z=2^{x+s}$, then replace each $f(n)$ by its forward average at cost $O((1+2^{a x})D/X)=o(1)$ by translating the weights and trimming endpoints. Apply Cauchy–Schwarz using the assumed vanishing variance. Test with the Fejér smoothing of $u_x$ of degree $\lceil 2\cdot2^{a x}\rceil$, bounded by one and of the required Lipschitz size by Bernstein's inequality, to obtain (9).

We propagate (9), keeping the original $x$ in its cutoff. Suppose it holds at a scale $v=c x+o(x)$, replacing $u_x$ by $u_v$, with $b<c\le1$. Take $k=\lfloor(v-bx)/500\rfloor$ and $y=v-dk-v^{3/5}$. For each $a<b$ choose $a<a'<b$ positive. Test (8) at $v$ with the Fejér smoothing of $P u_y$ of degree $H=\lceil2^{a'x}\rceil$. For example take $\gamma=(c-b)/(2c)$ in (7) and (8). Then $k/v\to(c-b)/(500c)<\gamma/200$ and $v-\gamma v=(c+b)x/2+o(x)$. By (9) at $v$ and Parseval, the left side is $o(1)$. The right side gives
$$
 \sum_{|j|\le H}(1-|j|/(H+1))|\widehat P(j)|^2|\widehat u_y(j)|^2=o(1).
$$
On $|j|\le2^{a x}$ the first weight is at least $1/2$. Restricting to $|\nu_j|\le A/\sqrt y$ and using (8) gives $o_A(1)$ there. The complementary energy is $O(1/A)$ by (5). Sending $A\to\infty$ proves (9) at $y$ for every $a<b$.

The new coefficient is $c'=b+(1-d/500)(c-b)$. Starting at $c=1$, finitely many such steps give $c$ arbitrarily close to $b$ from above. Choose $\eta>0$ small enough for the right side of (6) to be below $m_0/2$, then stop once $(1-\eta)c<b$. Take $(1-\eta)c<a<b$. At this scale (9) and (6) contradict $\|u_v\|_2^2\ge m_0$. This proves (1).

## Literature scope checked

- [rStation paper 265 v1](https://rstation.ai/problems/collatz/papers/265/v1), [supplement C96](https://rstation.ai/api/v1/papers/collatz_265/versions/1/supplement), gives the rotation bound and the shrinkage estimate $O(Q/\sqrt k+1/(Q\ell))$ for every continued-fraction denominator $Q$. The advertised unconditional scale is $X/(\log X)^{1/10}$. The stronger Diophantine input [Chudnovsky, Theorem 11.1](https://arxiv.org/abs/2610.28079) gives exponents below $1/4$ in this specific estimate. These are convergence proportions in much longer intervals. They do not assert (1) or yield a witness at a power width.
- [Leen, *Polynomial Collatz passage descent*, source lines 82–84](https://github.com/dleen/math/blob/8be017e2f3cf6a65f536cf472253862e21b55521/preprints/10-polynomial-collatz-passage-descent/paper.tex#L82-L84) gives uniform descent from short intervals on odd progressions to an intermediate height such as $(X/H)\log^K X$. This is not a visit to the fixed target 1. [Leen, preprint 24, lines 647–713](https://github.com/dleen/math/blob/8be017e2f3cf6a65f536cf472253862e21b55521/preprints/24-collatz-fibre-equidistribution-primes/paper.tex#L647-L713) gives true visits in prescribed residue classes, a different geometry.
- [Petojevic and Tamura, Theorem 12.40](https://arxiv.org/html/2611.39424v1#S12.SS11) is cumulative arithmetic-progression uniformity. [Salone JJ, v3](https://doi.org/10.5281/zenodo.24952774) concerns Mersenne-trunk witnesses, and [Bura Chuhadar, v2](https://doi.org/10.5281/zenodo.24915806) concerns interval contraction. These conclusions alone do not supply short-window convergence.
- An alternative proof of (7) uses [El Jaouhari, Theorem A](https://doi.org/10.5281/zenodo.24143728) and [Tao, Proposition 1.14](https://arxiv.org/abs/1909.03562). The elementary proof above uses a shorter time step and avoids either result. A proof of the uniformity that would settle Collatz must address frequencies up to $X^{1-\lambda}$, including the small divisors in (5). No such upper estimate is supplied here.

## Quantitative form and nearly linear widths

There is a useful stronger version using the error in [Theorem 2 of the progression estimates](CollatzProgressions.md). With $x=\log_2 X$, $b=\log_2(X/D)>0$ and $1\le D<X$, write $V_X(D)$ for the left side inside the liminf in (1). For all sufficiently large $X$ there are positive constants depending only on the two lower means such that
$$
     \sqrt{V_X(D)}\ge c_{m_0}\exp(-C_{m_0} x/b)-C_{m_0} x^{-1/11}.               \tag{10}
$$
In particular, when $x/b=o(\log x)$ the standard deviation about the sample mean is at least $(\log X)^{-o(1)}$, even for some widths $X^{1-o(1)}$. One can use this argument as a replacement for the preceding iteration proof.

It suffices to prove (10) for $b\ge x/\log x$, since the right side is nonpositive otherwise after increasing $C_{m_0}$. Choose $\eta\in(0,1/4)$ small and $A$ large so that the two tails (5) and (6) together cost less than $m_0/2$ eventually. Starting at $v=x$, while $v>b/(1-\eta/2)$ take
$$
 k=\lfloor(v-b)/500\rfloor,\quad v_{\rm next}=v-dk-v^{3/5}.
$$
Here $v-b\ge\eta v/2$ on each active step, so $k\asymp_{m_0} v$, $v_{\rm next}>b$ eventually and $v_{\rm next}\le (1-c'_{m_0})v$. There are $O_{m_0}(1+\log\log x)$ steps. Denote the final scale by $y$ with $b\le y\le b/(1-\eta/2)$, and the product of the rotation averages by $P_*$ (the identity when there were no steps).

All steps in (7)–(8) apply to tests bounded by one with Lipschitz bound $C H$, $H=\lceil2^{(1-\eta/4)b}\rceil$. Indeed take $\gamma=(v-b)/(2v)\ge\eta/4$ on each active step. Averages of translated tests preserve both bounds. The error in (7) is $O_{m_0}(v^{-1/4}\log v)$ by the quantitative progression estimate. Both discarded binomial tails in (8) are exponentially small in a fixed positive power of $v$ by Hoeffding. Replacing the final profile by its rotation costs $O(v^{-1/10})$ by (4). Consequently, moving rotations to the adjoint test at the next step,
$$
     \int G u_x=\int G P_*u_y+O_{m_0}(x^{-1/10+o(1)}).
$$
Here and below the $o(1)$ in the exponent absorbs fixed powers of $\log x$, since $v\ge x/\log x$.

For $|\nu_j|\le A/\sqrt y$ the modulus of each multiplier differs from $|\cos(\pi\nu_j/d)|^k$ by at most $O_{m_0}(v^{2/5}/\sqrt y)$ plus exponentially small tails, using the same replacement in (8). The product therefore has modulus at least
$$
       \exp(-C_{m_0} x/b)-O_{m_0}(x^{-1/10+o(1)}),
$$
by telescoping the errors between factors bounded by one, $\log\cos u\ge-Cu^2$ near zero, and $\sum k\le x/d$. This argument uses the bound with the *final* $y$ at every step.

Take $G$ to be the degree-$H$ Fejér smoothing of $P_* u_y$. It has the required bounds. On $|j|\le2^{(1-\eta)y}$ the Fejér weights exceed $1/2$ eventually since $(1-\eta)y\le(1-\eta/2)b$. The energy there with $|\nu_j|\le A/\sqrt y$ is at least $m_0/3$ for $u_y$. Hence
$$
  \int G u_x\ge c_{m_0}\exp(-C_{m_0} x/b)-O_{m_0}(x^{-1/10+o(1)}).
$$
Constants were adjusted after squaring the modulus. The upper bound $C\sqrt{V_X(D)}+O(H D/X+1/X)$ follows just as for (9). Since $HD/X\ll2^{-\eta b/4}$, this proves (10). No rate for convergence to the natural mean was needed.

## Upper variance from the rotation theorem

This section and the next use the following conclusion of the [rotation theorem](CollatzRotation.md), for each fixed $A\ge1$ with an absolute implied constant:
$$
 \limsup_{x\to\infty}\sup_{J\ge A\sqrt x}
    \left\|R_J g_x-\int g_x\right\|_2^2\ll 1/A,
 \qquad R_Jg(s)=J^{-1}\sum_{i=0}^{J-1}g(s+i\alpha).                    \tag{R}
$$
Here $J$ is integral. In this section assume $f$ has natural mean $h$, and center at $h$. Then for every fixed $0<\theta\le1/8$,
$$
  \limsup_{X\to\infty}V_X(\lfloor X^{1-\theta}\rfloor)
                           \ll \sqrt\theta                              \tag{11}
$$
with an absolute constant. Consequently $V_X(D)\to0$ for **every** width $D=X^{1-o(1)}$ with $D\le X$. Together with (1), when $0<h<1$ this characterizes the widths of asymptotically vanishing variance. Both conclusions concern the local proportion of visitors.

Here is the proof. Fix $\theta$ and set $x=\log_2 X$. Starting at $v=x$, while $v>3\theta x$ perform the two descents of (8) with $k=\lfloor v/2000\rfloor$ and replace $v$ by $v-dk-v^{3/5}$. The final $y$ lies in $[2\theta x,3\theta x]$. There are boundedly many steps for fixed $\theta$, and $\sum k\gg x$ with an absolute constant since $3\theta\le3/8$. For tests bounded by one of Lipschitz constant at most $2^{(3/2)\theta x}$, (7)–(8) apply throughout, for instance with $\gamma=1/3$. Moving rotations onto the test at each step therefore gives
$$
          \int G u_x=\int G P_* u_y+o_\theta(1),                       \tag{12}
$$
where $P_*$ is the product of the rotation averages. On $|\nu_j|\le B/\sqrt y$ for any fixed $B$, the multiplier formula in (8) yields
$$
        |\widehat P_*(j)|\le \exp(-c x\nu_j^2)+o_{\theta,B}(1),
$$
using $|\cos(\pi\nu_j/d)|^{\sum k}$ and a fixed $c>0$. The complementary energy is $O(1/B)$ by (5). The mean of $u_y$ tends to zero by partial summation.

For each fixed integer $l\ge0$, take $J=\lfloor\sqrt x/(8(l+1))\rfloor$. On $|\nu_j|\le(l+1)/\sqrt x$ the multiplier of $R_J$ has modulus at least $1/2$, since the arguments of its summands are between $-\pi/4$ and $\pi/4$. As $y\le3\theta x$, we have $J\ge A\sqrt y$ eventually for $A=1/(16(l+1)\sqrt{3\theta})$. Use (R) if $A\ge1$, and the trivial energy bound otherwise. This proves
$$
 \limsup_{x\to\infty}\sum_{0<|\nu_j|\le(l+1)/\sqrt x}
                   |\widehat u_y(j)|^2\ll(l+1)\sqrt\theta .
$$
Split into bands $l\le\sqrt x|\nu_j|<l+1$. Multiply by $\exp(-2cl^2)$ and sum, noting that for fixed $B,\theta$ the restricted range has only finitely many bands. Sending $B\to\infty$ gives
$$
                   \limsup_{x\to\infty}\|P_*u_y\|_2^2\ll\sqrt\theta.     \tag{13}
$$

For completeness, the transfer of (13) to the discrete averages preserves the squared-norm bound. Let $D=\lfloor X^{1-\theta}\rfloor$ and put $a_n=D^{-1}\sum_{i<D}(f(n+i)-h)$ on $[X,2X)$, zero elsewhere, with all indices $i$ starting at zero. Set
$$
 b_m=D^{-1}\sum_{i<D}a_{m-i},\qquad
 B(t)=\text{linear interpolation of the values }b_m\text{ at the integers}.
$$
We have $|B|\le1$, $\operatorname{Lip}B\le2/D$, and $\sum_m b_m^2\le\sum_n a_n^2=XV_X(D)$ by Jensen. Expanding one factor in $\sum a_n^2$ and trimming endpoints costs $O(D/X)$. Replacing $b_m$ by its linear interpolation on each unit cell costs $O(1/D)$. Thus
$$
 V_X(D)=\int_0^1 u_x(s)G(s)\,ds+O(D/X+1/D),\qquad
 G(s)=(\log 2)2^s B(X2^s).
$$
The $L^2$ norm of $G$ is $O(\sqrt{V_X(D)})$ by convexity on the interpolation cells and change of variables. Its absolute value is bounded by two, and its interval Lipschitz constant is $O(X/D)$. Multiply by a cutoff that equals one outside endpoint strips of width $D/X$, vanishes at both endpoints, and is linear on the strips. This does not increase the norm, changes the integral by $O(D/X)$, and gives a periodic test with Lipschitz constant $O(X/D)$. After division by two it meets (12). By Cauchy–Schwarz,
$$
 V_X(D)\le C\sqrt{V_X(D)}\,\|P_*u_y\|_2+o_\theta(1),
$$
which proves (11).

For any larger $D\le X$, divide its window into length-$D_0$ segments with $D_0=\lfloor X^{1-\theta}\rfloor$ and a remainder shorter than $D_0$. Jensen bounds the variance by the average of the variances on these segments, with error $O(D_0/D)$. To handle translated anchors through $3X$, use (11) also on $[2X,4X)$ at the *same* $D_0$. Its proof applies unchanged when the width is within a fixed factor of $X^{1-\theta}$, since only the Lipschitz margin and $D/X\to0$ were used. Hence for $D=X^{1-o(1)}$, the limsup is $O(\sqrt\theta)$ for every fixed $\theta$, proving the claim. Conversely, along any subsequence with $1\le D\le X^{1-\theta}$ the lower bound (10) applies. In particular for an invariant indicator with nontrivial density, the transition between positive variance and vanishing variance is at $\log D/\log X\to1$.

## A sharp cumulative loss criterion at late shortcut deadlines

Use exactly the shortcut clock in [Lean Assurance Lab, rStation paper 275 v1](https://rstation.ai/problems/collatz/papers/275/v1). For positive $n$ let $\tau(n)$ be the first shortcut time to 1, including time zero, and $\infty$ on failure. With $I_k=(2^k,2^{k+1}]\cap\mathbb N$ and $D_k=5k$, put
$$
 U_k=\Pr_{t\in I_k}\{\tau(t)\le D_k,\ \tau(3t-1)>D_{k+1}-1\},\qquad
 S_K=\sum_{1\le k<K}U_k .
$$
The probability is uniform on this finite octave. Checking the event requires only iteration up to the deadlines. On the rotation estimate (R), the [fixed-target density and clock results](CollatzDensityClocks.md), and the elementary pair and progression estimates, we obtain the dichotomy
$$
 \begin{array}{ll}
 \text{Collatz true:}&U_k=o(k^{-1/2}),\quad S_K=o(\sqrt K),\\
 \text{Collatz false:}&U_k\asymp_h k^{-1/2},\quad S_K\asymp\sqrt K .
 \end{array}                                                         \tag{14}
$$
Thus either $\liminf S_K/\sqrt K=0$ or $\liminf \sqrt k\,U_k=0$ is equivalent to Collatz. This improves the conditional $\Omega(\log^* K)$ lower bound of paper 275 at the late deadline. That paper proves $\Theta(\sqrt K)$ for deadlines within $O(\sqrt k)$ of the central clock regardless of the conjecture. The distinction is essential. The central rate **in shortcut time per binary digit** is $\kappa=1/d=4.81884\ldots$, strictly below 5. The ordinary-time rate is different and is not used here.

### A short comparison across levels

For $f=\mathbf1_{\{\tau<\infty\}}$ and fixed $A>0$, uniformly for $0\le j\le A\sqrt k$ integer, define $\Delta_j=\operatorname{round}(2dj)$. Then
$$
       \|g_{k+\Delta_j}(s)-g_k(s+j\alpha)\|_{L^1(ds)}
                            =O_A(k^{-1/4}).                           \tag{15}
$$
Set $z=2^{k+\Delta_j+s}$ and split $\lfloor z\rfloor=2^{2j}q+r$ with $0\le r<2^{2j}$. For fixed $r$ the first $2j$ steps send this to $3^p q+b_r$, with $p$ the odd count and $0\le b_r<2\cdot3^p$. If the fractional part of $z$ is $\xi$, then
$$
 \lfloor3^j2^{-2j}z\rfloor=3^j q+c_{r,\xi},\qquad 0\le c_{r,\xi}<3^j .
$$
After ordering by exponent, the normalized offset of this pair is $O(3^{\min(p,j)})$, which need not be bounded. First replace $3^p q+b_r$ and $3^j q+c_{r,\xi}$ by $3^p q$ and $3^j q$, respectively. The two translation errors are $O(\sqrt{(1+j)/k})$ in averaged absolute discrepancy by the improved pair estimate on odd-stride progressions in $q$. Then compare the latter two states by the affine pair estimate at initial gap $|p-j|$ and zero offset, at cost $O((1+|p-j|)/\sqrt k)$. The length in $q$ is $2^{k+\Delta_j-2j}+O(1)$, so $\lfloor k/2\rfloor$ bits suffice with exponentially small period errors. Integrate over $\xi$, noting $ds=dz/(z\log 2)$, and use that under uniform $r$ the odd count $p$ has binomial law $(2j,1/2)$, so $\mathbb E|p-j|\le\sqrt{j/2}$. These comparisons yield the claimed order with $g_{k+\Delta_j-2dj}(s)$ in place of the rotated $g_k$. Finally $|\Delta_j-2dj|\le1/2$ and $\Delta_j-2dj\equiv j\alpha\pmod1$, so (4) proves (15).

### Many losses if a counterexample exists

Let $h$ be the natural density of the basin of 1. A counterexample gives $0<h<1$ by Mazur and existence of the density by Leen. Take $J=\lceil A\sqrt k\rceil$ in (R), with $A$ a sufficiently large fixed constant depending on $h$. Using (15),
$$
 \frac1J\sum_{j<J}\int_0^1 g_k(s)(1-g_{k+\Delta_j}(s))\,ds
 = \int_0^1 g_k(s)(1-R_Jg_k(s))\,ds+o_A(1).
$$
The liminf of the right side is at least $h(1-h)-C/\sqrt A$ by Cauchy–Schwarz and partial summation. Choose $A$ so this is positive. Passing to $u=2^s\in(1,2]$ with uniform length preserves a positive lower bound since $du/ds\ge\log 2$. Replacing floors by ceilings in the two original labels costs $O(k^{-1/2})$ by the adjacent pair estimate. Replacing eventual convergence by certification before $D_i=5i$ at level $i$ costs $o(1)$ by the [fixed-target Gaussian law in Leen, *Brownian motion in Collatz orbits*, v2, Corollary 1.3, “Every target”](https://doi.org/10.5281/zenodo.23269488), since $5>\kappa$. Thus with
$$
       B_i(u)=\mathbf1_{\{\tau(\lceil 2^i u\rceil)\le D_i\}}
$$
there is for each large $k$ some $1\le\Delta\le C_h\sqrt k$ such that
$$
                \Pr(B_k=1, B_{k+\Delta}=0)\ge c_h>0.                  \tag{16}
$$

Each level-$i$ cell has even and odd children $2t$ and $2t-1$ of equal measure. If the parent is certified the even child is certified, and the odd child fails certification precisely on the defining event for $U_i$, since $T(2t-1)=3t-1$. A union bound along the levels from $k$ to $k+\Delta$ therefore gives
$$
              \tfrac12\sum_{k\le i<k+\Delta}U_i\ge c_h.
$$
Consequently every sufficiently late level interval $[k,k+\lceil C_h\sqrt k\rceil)$ contributes a fixed positive amount to $S$. Partitioning $[K/2,K)$ into intervals of length $\lceil C_h\sqrt K\rceil$ and ignoring a remainder gives $S_K\gg_h\sqrt K$.

### Upper estimate and the converse

A loss requires different first-hit clocks for $2t-1$ and $2t$, because $\tau(2t)=1+\tau(t)\le D_{k+1}$. Put $N=\lfloor0.01k\rfloor$. A balanced merger by $N$ gives identical first-hit clocks since both paths remain above 1 up to that time. Thus the loss is contained in the event $E$ of failure to merge by $N$. This depends only on the low $N$ bits of $n=2t-1$ and has probability $O(k^{-1/2})$ by the adjacent pair bound, restricting to odd inputs at cost at most a factor two. This proves the general upper estimate.

Under universal convergence the conditional probability of $\tau(n)>5(k+1)$ is $o(1)$ **uniformly on every one of these prefixes**. Indeed $n$ runs over the odd members of $I_{k+1}$. For a fixed odd residue modulo $2^N$ with initial odd count $p$, its images at time $N$ form a progression of length $L=2^{k+1-N}$ and stride $3^p$. Its initial point is $Y+O(3^p)$ for $Y=3^p L$. Since $p\le N\le0.02\log_2 L$, the [elementary progression estimate](CollatzProgressions.md) for first-hit clocks applies with error $o(1)$ in total variation. Its consecutive comparison interval can be shifted to $[Y,2Y)$ at cost $O(1/L)$. For the full octave and $h=1$, the fixed-target clock law gives tightness about $\kappa\log_2Y$ on scale $\sqrt{\log Y}$. Uniformly even at $p=N$,
$$
 N+\kappa\log_2Y=N+\kappa(k+1-N+\alpha p)
 \le\kappa(k+1)+(1+\kappa(\alpha-1))N
 <4.86(k+1).
$$
Hence the claimed conditional lateness bound follows. Multiplying by $\Pr(E)=O(k^{-1/2})$ yields $U_k=o(k^{-1/2})$. Summation finishes (14).

### Other late deadlines

The same dichotomy holds for any integer sequence with $D_{k+1}\ge D_k+1$ eventually and $(D_k-\kappa k)/\sqrt k\to+\infty$. Only the last uniform-slack step changes. For fixed $B>0$ and prefixes with $|p-N/2|\le B\sqrt k$,
$$
           N+\kappa\log_2 Y=\kappa(k+1)+\kappa\alpha(p-N/2)
$$
gives uniform $o_B(1)$ lateness under universal convergence. On the remaining prefixes use
$$
 \Pr(E,\ |p-N/2|>B\sqrt k)\ll k^{-1/2}e^{-c B^2},\qquad B\ge1.       \tag{17}
$$
For this estimate first sample the full octave and afterward restrict to odd inputs at cost two. Put $n_i=\lfloor N/2^i\rfloor$ and split the $N$ parity bits into consecutive ranges $(n_{i+1},n_i]$ for $n_i\ge1$. Allocate thresholds $(1-2^{-1/4})B\sqrt k\,2^{-i/4}$, whose sum is at most $B\sqrt k$. If the total deviates beyond its threshold, at least one range does so. Event $E$ implies nonmerger through $n_{i+1}$, of probability $O((1+n_{i+1})^{-1/2})\ll 2^{i/2}/\sqrt k$. Given the prefix to that time the next single-path bits in the range are fair. Their deviation probability is $O(\exp(-c B^2 2^{i/2}))$ by Hoeffding. Sum over $i$ to prove (17). Taking $k\to\infty$ and then $B\to\infty$ gives the converse in (14) for all such deadlines. The criterion by itself does not prove the required small-loss bound for the actual Collatz map.

### A pointwise lower bound on every late level

In fact, if the conjecture fails, then for every sufficiently large $k$,
$$
                         U_k\asymp_h k^{-1/2}.                         \tag{18}
$$
This holds for all late deadlines just specified.

Put $d_m(j)=\int_0^1g_m(s)(1-g_m(s+j\alpha))\,ds$. This is half the $L^1$ distance between the two indicators, by preservation of length. Thus $d_m$ is subadditive in $j$ and $d_m(r)\ll r/\sqrt m$ by (3). By (R) and $0<h<1$, choose $A$ large fixed. For every large $m$ there is $J_0\le A\sqrt m$ with $d_m(J_0)\ge c_h>0$. Write $J_0=uj+r$ for any fixed $j\ge1$, $0\le r<j$. Then $d_m(r)=o(1)$ and $u\le A\sqrt m/j$, whence
$$
                    d_m(j)\ge c'_h j/\sqrt m
$$
eventually, with $c'_h$ independent of $j$. The proof of (15) gives the more precise absolute bound $C\sqrt{1+j}/\sqrt m$ for each fixed $j$ at level $m$.

Fix a large integer $j$ and write $m=k-j+1$. Restrict the parent to $t=2^{j-1}N$ with $N\in I_m$. Along these parents
$$
                   f(t)=f(N),\qquad f(3t-1)=f(3^jN-1).
$$
Indeed the second orbit has $j-1$ consecutive odd inputs, since $T(2z-1)=3z-1$. To compare the labels put $N=\lfloor2^{m+s}\rfloor$, $0\le s<1$. Then $\lfloor2^{m+j\alpha+s}\rfloor=3^jN+e$, $0\le e<3^j$, and each $(N,e)$ cell has length $O(2^{-m}3^{-j})$. At fixed $e$ compare $3^jN-1$ with $3^jN+e$ by the equal-count pair bound on this odd-stride progression, at time $\lfloor m/2\rfloor$. Summing over $e$ gives
$$
          \|f(3^jN-1)-g_{m+j\alpha}(s)\|_{L^1(ds)}
                         \ll\sqrt{1+j}/\sqrt m .
$$
Put $b=\lfloor j\alpha\rfloor$. Choose $\ell\ge0$ with $\Delta_\ell=b$, possible since $0<2d<1$ and $\Delta_\ell=\operatorname{round}(2d\ell)$. Thus $\ell=O(j)$. By (4) with the fractional shift $j\alpha-b$, and then (15) at the fixed index $\ell$, the last profile agrees with $g_m(s+(j+\ell)\alpha)$ in $L^1$ up to $O(\sqrt{1+j}/\sqrt m)$, with an absolute constant. Consequently the angular measure of $f(N)=1$, $f(3^jN-1)=0$ is at least
$$
       \frac{c'_h(j+\ell)-C\sqrt{1+j}}{\sqrt m}
$$
eventually. Fix $j$ large enough depending on $h$ to make the numerator positive. Converting to uniform $N\in I_m$ loses a bounded factor and endpoint mass $O(2^{-m})$. These parents form a fixed fraction $2^{1-j}$ of the level, so
$$
                \Pr_{t\in I_k}(f(t)=1,\ f(3t-1)=0)\gg_h k^{-1/2}.     \tag{19}
$$

To pass to certification it suffices to discard the finite but late parents on the event (19). Mismatched fates require nonfusion of $t,3t-1$ by $\lfloor0.01k\rfloor$ steps, an event of probability $O(k^{-1/2})$ determined by the corresponding parent prefix. For each prefix the probability of $D_k<\tau(t)<\infty$ is $o(1)$ at $D_k=5k$ by the same clock transfer as above at level $k$. The fixed-target clock law gives this upper tail of finite clocks for every $h$, without universal convergence. For any of the other late deadlines use (17) with this affine pair in place of the adjacent pair. Its only needed input is the corresponding $O((1+n_{i+1})^{-1/2})$ nonfusion bound, and the remaining argument is identical. Hence finite but late parents cost $o(k^{-1/2})$ on (19). The second start there fails permanently, proving (18).

## Exact distribution at a fixed power width using the critical profile

This section additionally assumes the finite-dimensional result of [the critical rotation profile, Sections 1–5](CollatzRotationProfile.md), including its bounded piecewise Lipschitz density extension from Section 7. It does not require the full-grid tightness result in Section 6 there. In particular, the following statements are conditional on those rotation results. Let $f$ have natural mean $h$. For an integer $D$ define
$$
     F_D(n)=D^{-1}\sum_{i=0}^{D-1}f(n+i).
$$
Suppose $\log D/\log X\to\lambda\in(0,1)$, and sample $n$ uniformly among the integers in $[X,2X)$. Then $F_D(n)$ converges in law to a random variable $P_{\lambda,h}$ on $[0,1]$. For every positive integer $m$,
$$
             \mathbb E P_{\lambda,h}^m=\mathbb E h^{K_m}.              \tag{19a}
$$
To define $K_m$, start $m$ independent standard Brownian motions from the origin. Let them run independently for time $\lambda$. Starting at that time, merge paths when they meet and keep them together thereafter. Count distinct positions at time one. With $V_X(D)$ centered at the natural mean $h$ (equivalently, at the sample mean for this limit), this gives
$$
       \lim_{X\to\infty} V_X(D)
          = h(1-h)\frac2\pi\arcsin\sqrt{1-\lambda}.                    \tag{20}
$$
When $0<h<1$, neither endpoint is an atom. For $\zeta\downarrow0$,
$$
 \Pr(P_{\lambda,h}\le\zeta),\quad \Pr(P_{\lambda,h}\ge1-\zeta)
       =\exp\!\left[-\Theta_{\lambda,h}
                          \left(\sqrt{\log(1/\zeta)}\right)\right].      \tag{21}
$$
In (21) the two probabilities can have different constants. The bounds also hold with strict inequalities. The order of limits in these tail assertions is $X\to\infty$ first and $\zeta\to0$ second. In particular for any $\varepsilon_X\downarrow0$ almost every such window has its fraction between $\varepsilon_X$ and $1-\varepsilon_X$, when $0<h<1$. No such conclusion with a fixed small positive $\varepsilon$ can hold, by the lower tail bound.

### Identifying the transported average

Write $x=\log_2 X$, $b=1-\lambda$. Fix small $0<\eta<\min(b/10,\lambda/4)$. As in (8), descend from $v=x$ with
$$
 k=\lfloor(v-bx)/500\rfloor,\qquad v'=v-dk-v^{3/5},
$$
for a fixed number of steps until the limiting scale ratio first falls at or below $b+\eta$. This gives $y/x\to c_\eta\in[b+\eta/2,b+\eta]$, since each limiting excess over $b$ is multiplied by $1-d/500$. The test bound $O(X/D)=2^{bx+o(x)}$ has a fixed exponential margin throughout, by taking $\gamma=(v-bx)/(2v)$ on each step. Hence for every periodic test with $|G|\le1$ and $\operatorname{Lip}G\le C X/D$,
$$
 \int Gg_x=\int G P_*g_y+o_{\lambda,\eta,C}(1),                     \tag{22}
$$
uniformly. The probability average $P_*$ is a translation by $x-y+\alpha J$, where $J$ is the sum of the random indices from the successive steps, sampled independently between steps. By the binomial computation in (8), with probability tending to one,
$$
  J=\frac{x-y}{2d}+\frac1d\sum_l(p_l-k_l/2)+o(\sqrt x).
$$
Here $k_l$ are the first descent lengths and $p_l$ are independent binomials of parameters $(k_l,1/2)$. Indeed each summand $p+p'$ differs from $(v-v')/(2d)+(p-k/2)/d$ by $O(x^{2/5})$ off a negligible event. Since $d\sum k_l=x-y+o(x)$, the central limit theorem gives
$$
      \frac{J-(x-y)/(2d)}{\sqrt x}
           \ \Rightarrow\ \mathcal N\left(0,\frac{1-c_\eta}{4d^3}\right).   \tag{23}
$$

We claim that, with $t$ uniform on $[X,2X)$ and $s=\log_2(t/X)$,
$$
   \mathbb E_t|F_D(\lfloor t\rfloor)-(P_*g_y)(s)|
              \ll \sqrt{\eta/b}+o_{\lambda,\eta}(1).                  \tag{24}
$$
To see this, let $H(u)=(P_*g_y)(\log_2(u/X))$. Replace $F_D(\lfloor t\rfloor)$ by the integral average of $f(\lfloor u\rfloor)$ over $t\le u<t+D$ at cost $O(1/D)$. One can replace $f$ in that average by $H$ with $L^1(dt/X)$ error $o(1)$. Indeed, test the difference by an arbitrary measurable $|\phi(t)|\le1$ extended by zero off the octave. The adjoint averaging operator gives the weight $D^{-1}\int_{u-D}^u\phi(t)\,dt$ of Lipschitz constant at most $2/D$. After trimming outside the octave, converting to $s$ coordinates, and cutting off the two endpoint strips as in the proof of (11), this is exactly an admissible test in (22) up to an absolute factor. Taking the supremum over $\phi$ proves the assertion.

Finally replace the integral average of $H$ by $H(t)$. For independent uniform $r\in[0,D]$, the joint density of $s$ and the positive displacement $\log_2(1+r/t)$ is bounded by $C X/D$ on the strip of displacements between 0 and $C D/X$. This remains true after translating $s$ on the circle by any angle. Average over the rotations in $P_*$ and use precisely the displacement argument proving (6) at scale $y$, with width $C D/X$. The largest integer displacement is $O(1+2^yD/X)$ and the wraparound has probability $O(D/X)$. The improved pair bound therefore gives cost
$$
   O\left(\sqrt{\frac{1+\log_2(1+2^yD/X)}{y}}+\frac{D}{X}\right)+o(1)
              \ll\sqrt{\eta/b}+o_{\lambda,\eta}(1).
$$
This proves (24).

### Computing the moments

For fixed $m$, expand the $m$th power of $(P_*g_y)(s)$ using $m$ independent copies $J_i$ of $J$. Remove the common integer $\lfloor(x-y)/(2d)\rfloor$ from all indices and translate the angular density $(\log 2)2^s$ by the corresponding common angle including $x-y$. The weighted version of the critical profile applies uniformly on compact sets of the scaled indices, even for these translated densities. This uniformity follows by subsequence compactness and continuity of the finite coalescing Brownian law, including coinciding starting points. By (23), after division by $\sqrt y$ the indices converge jointly to independent centered normals of variance $(1-c_\eta)/(4d^3 c_\eta)$. Restrict to a compact box, use the profile limit there and discard the tails by tightness. The resulting moment is $\mathbb E h^K$ where the sampled normal starting points subsequently evolve as coalescing Brownian motions of variance rate $1/(4d^3)$ for unit time. Multiplying all positions by $\sqrt{4d^3 c_\eta}$ gives the same survivor count as standard motions run independently to time $1-c_\eta$ and then coalesced until time 1. Let $\eta\downarrow0$, using (24), $|p^m-q^m|\le m|p-q|$ on $[0,1]$, and continuity of the finite Brownian law. This proves convergence of every moment to (19a). Compactness of probability measures on $[0,1]$ gives existence of a limiting law, and polynomial approximation gives uniqueness. Replacing real $t$ by the uniform integer observation costs only $O(1/X)$ in total variation.

For $m=2$ the two motions at time $\lambda$ have separation distributed as $\sqrt{2\lambda}|Z|$ for standard normal $Z$. By reflection the probability they meet by time 1 is
$$
  \mathbb E\,\operatorname{erfc}\!\left(\sqrt{\frac{\lambda}{2(1-\lambda)}}|Z|\right)
    =\Pr\!\left\{|Z'|\ge\sqrt{\frac{\lambda}{1-\lambda}}|Z|\right\}
    =\frac2\pi\arcsin\sqrt{1-\lambda},
$$
where $Z'$ is an independent standard normal and the last identity is the uniform angular distribution in the plane. The first moment is $h$. The second is $h^2+h(1-h)\Pr(\mathrm{meet})$. This proves (20).

### Endpoint probabilities

We prove that for $0<t<1$ fixed,
$$
      \mathbb E t^{K_m}=\exp[-\Theta_{\lambda,t}(\sqrt{\log m})].        \tag{25}
$$
Conditional on the sorted normal positions at time $\lambda$, the mean number of survivors is one plus the sum of the probabilities that adjacent pairs remain distinct. Each such probability is bounded by $C_\lambda$ times its initial spacing, by reflection and consistency under restriction to a pair. The expected range of $m$ independent $\mathcal N(0,\lambda)$ variables is $O_\lambda(\sqrt{\log(m+1)})$ by the Gaussian union bound. Thus Jensen's inequality gives the lower bound in (25).

For the upper bound choose a large fixed spacing $L>1$. Inside $[-\sqrt{\lambda\log m},\sqrt{\lambda\log m}]$ take $r\asymp_{\lambda,L}\sqrt{\log m}$ disjoint unit intervals separated by gaps at least $L$. Each has Gaussian mass at least $c_\lambda m^{-1/2}$, so outside probability $r\exp(-c_\lambda\sqrt m)$ each contains a sampled position. Keep one particle per interval, using only the initial positions for selection. The survivor count of the full system is at least that of this subsystem, which has the ordinary coalescing law by consistency.

Run these $r$ particles with independent Brownian drivers, always retaining one driver at a meeting. Write $B_i$ for the maximum absolute displacement of the $i$th independent driver through time $1-\lambda$, continuing all unused drivers independently. If $K'$ survivors remain, then
$$
                       (r-K')L\le2\sum_{i=1}^r B_i .
$$
Indeed record an edge between the two active drivers at each merger. Their initial positions are separated by at most the sum of their two maximum displacements. In each terminal tree follow the simple path from the leftmost to the rightmost initial point. Summing the edge bounds counts any vertex at most twice, and the span is at least the number of edges of the tree times $L$ by separation. Sum over the trees. The $B_i$ are independent with a finite exponential moment by reflection. Taking $L$ large, the chance of $K'<r/2$ is $O(e^{-c r})$ by the exponential Markov inequality. This proves the upper bound in (25).

Apply (25) at $t=h$ and $t=1-h$, the latter by replacing $f$ by $1-f$. For either $P=P_{\lambda,h}$ or $P=1-P_{\lambda,h}$ use
$$
  (1-\zeta)^m\Pr(P\ge1-\zeta)\le \mathbb E P^m
                 \le \Pr(P>1-\zeta)+e^{-m\zeta}.
$$
Choose $m=\lfloor1/\zeta\rfloor$ in the first inequality and $m=\lceil\zeta^{-2}\rceil$ in the second. This proves (21), including the absence of endpoint atoms. The stated diagonal conclusion for $\varepsilon_X$ follows by first using a fixed closed endpoint interval and then shrinking it.

### Exact logarithmic constants

One can sharpen (21) and (25) without an external theorem on Brownian gap probabilities. For $0<t<1$ let $q_t(L)$ be the limit of $\mathbb E t^K$ for standard coalescing Brownian motions run one unit of time, started on finer and finer grids of $[0,L]$. Then
$$
 \chi(t)=\lim_{L\to\infty}-L^{-1}\log q_t(L)
                 =\inf_{L>0}-L^{-1}\log q_t(L)\in(0,\infty).          \tag{26}
$$
The normalizations of the [critical profile](CollatzRotationProfile.md) give $\Psi_h(B)=q_{1-h}(2d^{3/2}B)$ for $0<h<1$. The exact exponent is
$$
 \lim_{m\to\infty}\frac{-\log\mathbb E t^{K_m}}{\sqrt{\log m}}
                 =2\sqrt{\frac{2\lambda}{1-\lambda}}\,\chi(t).        \tag{27}
$$
The upper endpoint probability $\Pr(P_{\lambda,h}\ge1-\zeta)$ has the same limit after replacing $m$ in the denominator by $1/\zeta$ and taking $t=h$. The lower endpoint probability $\Pr(P_{\lambda,h}\le\zeta)$ has this limit with $t=1-h$. The same holds with strict inequalities.

Here are details. On a finite ordered grid containing the endpoints with spacings $s_i$, the expected survivor count at time one is
$$
       1+\sum_i \operatorname{erf}(s_i/2).
$$
This follows from order and pairwise consistency. Refining the grid can only increase the count under a consistent coupling. If the original maximal spacing is at most $\delta\le1$, then by Taylor's formula the expected increase under any refinement is at most $C\sum_i s_i^3\le C L\delta^2$. Thus the change of the moment is at most $C L\delta^2$ as well. Comparing two grids by their union proves existence and independence of the grid limit, which is also the infimum over finite subsets of $[0,L]$. Jensen gives $q_t(L)\ge t^{1+L/\sqrt\pi}$. The separated-particle argument for (25), now with a deterministic grid of sufficiently large fixed spacing, gives $q_t(L)\le C_t e^{-c_t L}$.

For any two finite groups of initial positions the joint moment is at least the product of their separate moments, at every fixed positive time. Prove this by induction on the total particle count, allowing an empty group with moment one. Compare the joint system with two independent systems, one per group. Until the first meeting of any two particles, including across groups, all motions can be run with identical independent drivers in the two experiments. If there is no meeting before the horizon, their moments agree on that event. At a meeting within a group both experiments remove one particle, and the induction hypothesis gives the comparison at the remaining time by the strong Markov property. At a cross-group meeting, the joint system removes one particle. Remove that copy also when computing an upper bound for the product of the independent systems' future moments, since deleting one initial particle cannot decrease the moment by consistency and $t<1$. Induction again gives the comparison. Coincident initial points can be handled by the same deletion at time zero. Applying this to adjacent intervals and refining grids gives
$$
                           q_t(a+b)\ge q_t(a)q_t(b).
$$
Consequently $-\log q_t$ is subadditive and bounded on compact intervals. Writing $L$ as an integer multiple of any fixed length plus a bounded remainder proves (26), including positivity and finiteness by the preceding bounds.

Rescale the normal positions at time $\lambda$ by $1/\sqrt{1-\lambda}$, so the remaining coalescing motions run for one unit of standard time. Write $\sigma^2=\lambda/(1-\lambda)$ and $R=\sigma\sqrt{2\log m}$. For any fixed $0<\varepsilon<1/2$ all positions lie in $[-(1+\varepsilon)R,(1+\varepsilon)R]$ with probability $1-o(1)$ by the union bound. On this event the moment given the positions is at least $q_t(2(1+\varepsilon)R)$. In the interval $[-(1-\varepsilon)R,(1-\varepsilon)R]$ the normal density is bounded below by $c_\lambda m^{-(1-\varepsilon)^2}$. Partition that interval into lengths between $m^{-\varepsilon/2}$ and $2m^{-\varepsilon/2}$. Every such cell contains a position except with probability $O_\lambda(R m^{\varepsilon/2}\exp(-c_\lambda m^{\varepsilon}))$, by a union bound. Select one particle per cell. Their moment bounds the full moment above. Their mesh is at most $4m^{-\varepsilon/2}$, and adding the two endpoints changes the moment by at most $C m^{-\varepsilon/2}$ by the extra adjacent-pair bound. Refinements now cost $O(R m^{-\varepsilon})$. Therefore
$$
 (1-o(1))q_t(2(1+\varepsilon)R)
   \le \mathbb E t^{K_m}
   \le q_t(2(1-\varepsilon)R)+O_{\lambda,\varepsilon}(m^{-\varepsilon/2}).
$$
The polynomial error is negligible compared with the Jensen lower bound. Apply (26), then send $\varepsilon\downarrow0$, obtaining (27). For the exact tail constants in the moment inequalities following (25), take $m=\lfloor1/\zeta\rfloor$ for the upper bound and $m=\lceil \zeta^{-1}\log(1/\zeta)\rceil$ for the lower bound. Both have $\log m\sim\log(1/\zeta)$ and the respective errors are negligible on the scale in (27).

### Evaluating the Brownian constant

With two classical Brownian inputs there is an explicit expression for (26). For $0<t<1$, put $z=4t(1-t)$. Then
$$
         \chi(t)=\frac{\operatorname{Li}_{3/2}(z)}{4\sqrt\pi}
                    +\mathbf1_{\{t<1/2\}}\sqrt{-\log z},\qquad
         \operatorname{Li}_{3/2}(z)=\sum_{n\ge1}\frac{z^n}{n^{3/2}}.     \tag{28}
$$

To identify the count in (26), take a coalescing Brownian system of standard variance rate from the maximal entrance law on the whole line. Let $N(0,L)$ count its positions in $(0,L)$ at time one. The Brownian-web duality in [Tribe and Zaboronski, Sections 2.2–2.3, especially the argument for (6) and the maximal entrance law (8)](https://arxiv.org/abs/1009.4565v4) couples the forward system from a dense countable set with backward coalescing Brownian motions from the points of a partition of $[0,L]$ at time one. A partition cell is empty of forward particles at time one exactly when its two backward paths have coalesced by time zero. Indeed the open interval between the backward endpoints at time zero is empty of the dense starting set exactly when it is empty. This holds simultaneously on any fixed finite grid, with rational grids sufficient first. Thus the number of distinct backward survivors minus one equals the number of occupied open cells. The forward system at time one is simple and locally finite with no particles at any prescribed grid point almost surely. Sending the mesh to zero gives
$$
                      q_t(L)=t\,\mathbb E\,t^{N(0,L)} .
$$
Irrational endpoints follow by continuity, since extending an interval by $a>0$ changes the grid moment by at most the probability $\operatorname{erf}(a/2)$ that the two new extremities of that extension are distinct, and the expected number of forward particles in an interval of length $a$ is $a/\sqrt\pi$.

Independently retain each forward particle with probability $p=1-t$. The expectation on the right is the probability the retained process has no point in $(0,L)$. Theorem 2 of [Tribe and Zaboronski](https://arxiv.org/abs/1009.4565v4) gives the Pfaffian point process kernel of the original system. Each $n$-point correlation picks up the factor $p^n$, so the empty-interval probability is $\operatorname{Pf}_{[0,L]}(J-pK)$ in [FitzGerald, Tribe and Zaboronski, Section 3.2 and Corollary 7, equation (32)](https://arxiv.org/abs/2107.14504v2). The time parameter in that corollary is one, with the Gaussian density $(4\pi)^{-1/2}e^{-u^2/4}$. Substitution of $p=1-t$ gives (28), since the leading multiplicative factor $t$ in $q_t$ does not affect the rate. These Brownian inputs are not needed for the existence of the rate or for (27).

### Continuity and positivity of the limiting law

For $0<\lambda,h<1$ the limiting law in (19a) is absolutely continuous, with a density bounded below by a positive constant on every compact subinterval of $(0,1)$ in the almost-everywhere sense. Thus its support is $[0,1]$, and probability limits for fixed fractions in (21) do not depend on endpoint conventions.

Use the same stationary forward point process on the full line at time one. It is unbounded in both directions almost surely. Indeed the probability that an interval of length $L$ is empty is $\operatorname{erfc}(L/2)$ by the two-path duality, which tends to zero, and one can use countably many integer endpoints. Independently color its complementary intervals by independent Bernoulli labels of mean $h$. Denote this stationary random indicator on the line by $C(u)$, assigning arbitrary values at the points themselves. For $\sigma^2=\lambda/(1-\lambda)$ let $\varphi_\sigma$ be the centered Gaussian density of this variance and set
$$
                   Z(z)=\int_{\mathbb R} C(u)\varphi_\sigma(u-z)\,du .
$$
Then $Z(0)$ has the law of $P_{\lambda,h}$. In fact, to evaluate its $m$th moment sample $m$ independent normal points of variance $\sigma^2$. By duality the number of different complementary intervals containing these points has the law of their number of distinct backward survivors after one unit of time. After Brownian rescaling this is $K_m$ of (19a). Conditional on the positions and the partition, the color product has expectation $h^{K_m}$ with this survivor count. This proves the identification by compact moment determinacy.

Almost surely the coloring contains arbitrarily long intervals wholly of each color, up to the boundary points of the partition. For a fixed integer $R>0$, consider successive disjoint blocks of length $2R$ on the positive half line. Their numbers of points have the same finite-valued distribution. Almost surely infinitely many blocks have at most some finite random number $M$ of points. Otherwise the counts would tend to infinity, an event of probability at most $\Pr(N(0,2R)>m)$ for every $m$ by Fatou's lemma. Select an infinite subsequence among these blocks with at least one point separating consecutive selected blocks, using only the point process. They depend on disjoint sets of colors, and conditional on the point process each has probability at least $\min(h,1-h)^{M+1}$ of either specified constant color. Conditional independence proves the claim, first at fixed $R$ and then simultaneously for all positive integer $R$.

The Gaussian integral defines a real-analytic function of $z$, by dominated differentiation on compact subsets of the complex plane. Its infimum and supremum on the positive half line are zero and one by evaluating it at the centers of these long intervals. Its derivative therefore has isolated zeros. On each bounded interval of $z$, the preimage of a Lebesgue-null set has measure zero by local inversion away from these zeros. Stationarity allows $Z(0)$ to be replaced in law by $Z(U)$ for an independent uniform $U$ on $[0,1]$, proving absolute continuity.

For $0<a<b<1$ there is some finite integer $N$ with positive probability $p$ that $Z([0,N])$ contains $[a,b]$, by the infimum and supremum just proved. Since $Z$ is Lipschitz with deterministic bound $L_\sigma=\|\varphi'_\sigma\|_1$, every Borel subset $E$ of $[a,b]$ has a preimage in $[0,N]$ of length at least $|E|/L_\sigma$ on that event. Averaging and using stationarity gives $\Pr(Z(0)\in E)\ge p|E|/(N L_\sigma)$, as asserted.
