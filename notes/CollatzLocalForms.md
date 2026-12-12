# Local linear patterns and almost every common difference

Write $T(n)=n/2$ for even $n$ and $(3n+1)/2$ for odd $n$. Let $f_i$ be any fixed bounded labels satisfying $f_i\circ T=f_i$. Use
$$
    \mu_H(f;a)=\frac1H\sum_{0\le j<H} f(a+j),\qquad
    \mathcal S=\{2^u3^v:u,v\in\mathbb Z\}.
$$
We show that the local mean is enough to predict the frequencies of every fixed nonresonant linear system in almost all short intervals. In particular, for almost every choice of a common difference on the short scale, arithmetic progressions have the frequencies predicted by independent samples **given the local means**. These means may fluctuate by a fixed positive amount even on intervals of polynomial length.

## 1. Statement

Let $X,H$ be positive integers tending to infinity with $H=o(X)$. Let $\mathbf n$ be uniform on $HB\cap\mathbb Z^r$ for a fixed bounded Jordan measurable set $B$ of positive volume. Take fixed nonzero integer linear forms $A_1,\ldots,A_m$ with
$$
                   A_i\ne s A_j\qquad(s\in\mathcal S,\ i\ne j).
$$
Let the integer anchors $a_1,\ldots,a_m$ have any joint distribution on $[cX,CX]^m$ for fixed $0<c<C$, independent of $\mathbf n$, satisfying
$$
              \sup_t\Pr(a_i\in[t,t+H))\ll H/X.                    \tag{1}
$$
In particular they may coincide, or may be chosen from a regular partition into cells of length $H$. For offsets $|b_i|\ll H$, allowed to depend on the anchors, put $V_i=a_i+b_i+A_i(\mathbf n)$. We take $b_i$ integral.

**Theorem.** With the average in $\mathbf n$ taken at fixed anchors,
$$
      \mathbb E_{\mathbf a}
       \left|\mathbb E_{\mathbf n}\prod_i f_i(V_i)
                       -\prod_i\mu_H(f_i;a_i)\right|\longrightarrow0.       \tag{2}
$$
For finite-valued labels this gives convergence in mean total variation to the product of their empirical cell laws. The exclusion of $\mathcal S$ matters. Two equal forms with the same binary label and the same anchor and offset give the label squared, which is the label itself.

We use [Smooth curves](CollatzCurves.md), SC, its references RP and LF, and the [fair pair bounds](CollatzFairPairProof.md). In contrast with the macroscopic linear forms law, the angles of the inputs may all approach the same value. The slopes separating the tests are those in the short variables.

## 2. A local comparison

Write $x=\log_2 X$, $\alpha=\log_2 3$, $d=1-\alpha/2$. Normalize $|f_i|\le1$. Pass to a subsequence on which $b=\lim\log_2(X/H)/x$ exists in $[0,1]$. For now take $b<1$, fix $b<\Delta<1$, and write
$$
 Y=x-\lfloor(1-\Delta)x\rfloor,\qquad
 \beta_*=\{\alpha\lfloor(x-Y)/(2d)\rfloor\}.
$$
For $z>0$ put
$$
 P_i(z)=\mathbb E_U g_{Y,i}\left(\log_2(z/X)+\beta_*
                          +\alpha\lfloor\sqrt x U\rfloor\right),
 \quad g_{Y,i}(t)=f_i(\lfloor2^{Y+\{t\}}\rfloor),
$$
where $U$ is centered normal of variance $(1-\Delta)/(4d^3)$ and braces mean fractional part.

We first record precisely the affine specialization of the local comparison in SC §1. Take fixed nonzero integers $\lambda_i$ with $\lambda_i/\lambda_j\notin\mathcal S$ for $i\ne j$. For $t$ uniform real on $[0,L]$ with $L\asymp H$, and integers $z_i\asymp X$,
$$
 \mathbb E_t\prod_i f_i(z_i+\lambda_i\lfloor t\rfloor)
           =\mathbb E_t\prod_i P_i(z_i+\lambda_i t)+o(1),          \tag{3}
$$
uniformly in the $z_i,L$ at fixed comparability constants. This is the projection estimate before the final conditional independence step. We justify the uniformity because no exceptional cells can be discarded in applying (3).

Use $w=t/X$ and $\phi_i(w)=z_i/X+\lambda_i w$. Replacing the left arguments by $\lfloor X\phi_i(w)\rfloor$ has vanishing cost by bounded shifts, the real marginal density $O(1/H)$ on intervals of length $O(H)$ and the fair pair estimate using $\lfloor\frac12\log_2 H\rfloor$ low bits. The bounded octave changes of LF §1 work with exactly this interval length. The derivative ratios are fixed rationals, each negative or separated from all $2^u3^v$ with $|v|\le K\sqrt x$ by at least $\exp(-O_K(\sqrt x))$. Indeed a close approximation requires $|u|=O_K(\sqrt x)$, so clearing denominators gives this bound. Thus the good derivative condition in SC §1.1 holds everywhere.

For clarity the proof of SC §1.2 needs no torus approximation here. At height $y\ge Y$ use $u=2^{y+\beta}w$ for the current common phase $\beta$. On pieces of constant delays the inputs before flooring have the form
$$
 3^{j_i}2^{-p_i}\left(2^{y+\beta} z_i/X+\lambda_i(u+z)\right)
$$
for a common real shift $z$. Use $e_i=v_2(|\lambda_i|)$, the odd rows $2^{-e_i}\lambda_i$ and delays $p_i-e_i$ after the common addition of [Resonance](CollatzResonance.md) §2. The one-copy and two-copy arguments there apply on full intervals of length $2^{\lfloor\sigma x\rfloor}$ with integer endpoints for any fixed $0<\sigma<(\Delta-b)/10$, choosing the descent fraction $\theta<d\sigma/10$. Indeed the shifts have bounded nonzero derivatives, the low bits are fair through the needed horizon, and the proportional-row argument in [Affine tests](CollatzAffineTests.md) §3 allows arbitrary intercepts. The whole range in $u$ has length comparable to $D_y=2^yH/X$, with $\log_2 D_y\ge(\Delta-b+o(1))x$, so the pieces lose negligible length in total. At $b=0$ this still holds because the approximation of the curves by their tangents is exact.

In the marginal passage of SC §1.2, the real inputs have density $O(1/D_y)$ on boundedly many intervals of length $O(D_y)$. The prefix through $\lfloor\theta y/d\rfloor+O(y^{3/5})$ leaves $\lfloor(\Delta-b)x/4\rfloor$ further fair bits with exponentially small boundary loss. For $v=\lfloor\theta y\rfloor$ the shifted lower-label restoration costs $O((1+2^{-v}D_y)2^{v-(\log y)^2}/D_y)=o(1)$ per fixed box of centered counts. The rounding, phase and variance argument of SC §1.3 with $\theta=1-\Delta^{1/s}$ for sufficiently large fixed $s$ gives (3). All constants used here are uniform as claimed.

## 3. Averaging along one direction

Choose $\mathbf v\in\mathbb Z^r$ such that all $\lambda_i=A_i(\mathbf v)$ are nonzero and their pairwise ratios avoid $\mathcal S$. For each nonproportional pair $A_i,A_j$, take a distinct prime $p>3$ preserving rank two and prescribe $A_i(\mathbf v)=0$, $A_j(\mathbf v)=1$ modulo $p$. Apply the Chinese remainder theorem, then take a point of this lattice coset avoiding the finitely many zero hyperplanes. The ratio for this pair has positive $p$-adic valuation. Proportional pairs already meet the requirement.

Take an independent real $t$ uniform on $[0,L]$ with $L=\lfloor\eta H\rfloor$ for fixed small $\eta>0$. Replacing $\mathbf n$ by $\mathbf n+\mathbf v\lfloor t\rfloor$ in the moment costs at most $o(1)+\omega_B(\eta)$, with $\omega_B(\eta)\to0$ as $\eta\downarrow0$. Indeed the symmetric difference lies in an $O_{\mathbf v}(\eta)$ neighborhood of the scaled boundary in coordinates divided by $H$, whose relative point count has this bound by covering lattice points with cubes.

Apply (3) at each fixed $\mathbf n,\mathbf a$. The new expression after averaging is
$$
                  \mathbb E_{\mathbf n,t}\prod_i P_i(V_i+\lambda_i t).
$$
The same comparison with a single slope one and $L=H$ shows
$$
                  \mu_H(f_i;a_i)=\mathbb E_{t'}P_i(a_i+t')+o(1)
$$
uniformly, for $t'$ independent uniform real on $[0,H]$.

For $0<b<1$, compare each of these two projected factors before averaging, using the same normal variable at both arguments. Under the law including the anchors, $a_i+t'$ has density $O(1/X)$ by (1). Its angle modulo one therefore has bounded density, also after any fixed rotation. The second argument $V_i+\lambda_i t$ is within $O(H)$ of the first and has conditional density $O_\eta(1/H)$ given the anchors, $\mathbf n$ and $t'$. A wrap costs $O(H/X)$. Off this event the first integer at height $Y$ has marginal atom bound $O(2^{-Y})$, and the signed integer difference lies within $O(D_Y)$ with conditional atom bound $O_\eta(1/D_Y)$. Summing the equal-slope pair bound through $\lfloor Y/2\rfloor$ low bits, first at fixed difference and then over differences as in SC (5), gives
$$
 \mathbb E\left|P_i(V_i+\lambda_i t)-P_i(a_i+t')\right|
           \ll_\eta\sqrt{\frac{1+\log D_Y}{Y}}+O(H/X).           \tag{4}
$$
The implied constant is independent of $\Delta$. Telescope the product, using a separate $t'$ per index. Let $X\to\infty$, then $\Delta\downarrow b$, then $\eta\downarrow0$. This proves (2) in this case.

If $b=0$, each argument in (4) has marginal density $O_\eta(1/X)$ by (1) and the conditional density bounds. As in SC §2, for $\Delta\le1/2$ insert $\lfloor\varepsilon\sqrt x\rfloor$ consecutive rotations in each projection at cost $O(\varepsilon)$ by normal translation. RP (3) and the bounded angular densities give convergence of each projected factor in mean absolute error to its natural mean in the successive limits $X\to\infty$, $\Delta\downarrow0$, $\varepsilon\downarrow0$. Letting $\eta\downarrow0$ proves (2).

Finally if $b=1$, take an independent uniform integer $j_i$ in $[0,H)$ per index. The integer $a_i+j_i$ has atom bound $O(1/X)$ by (1). The conditional law of $V_i$ given $\mathbf a,j_i$ has atom bound $O(1/H)$ by one nonzero coefficient and the size of the lattice sample. The signed difference is $O(H)$. Summing the equal-slope pair estimate as above, now at the original height, gives mean absolute label difference $O(\sqrt{(1+\log H)/x})=o(1)$. This completes (2).

## 4. Almost every common difference

Let $j_i$ be distinct fixed integers. Let $M$ be uniform on $[X,2X)\cap\mathbb Z$, $D$ independently uniform on $[D_0,D_0+H)\cap\mathbb Z$, where $D_0$ is any integer such that all $M+j_iD_0$ lie between $cX$ and $CX$. Then
$$
 \mathbb E_{M,D}
 \left|\frac1H\sum_{0\le n<H}\prod_i f_i(M+n+j_iD)
            -\prod_i\mu_H(f_i;M+j_iD_0)\right|^2\to0.             \tag{5}
$$
The convergence is uniform in $D_0$ at fixed $c,C$.

Indeed take anchors $M+j_iD_0$ and average over $n,d=D-D_0$. All the forms $n+j_i d$ are pairwise nonproportional. For the absolute square of the first term take also $n'$ independent, using the additional forms $n'+j_i d$ with conjugate labels and the same anchors. All $2m$ forms are still pairwise nonproportional. Apply (2) to the two moments and expand the square.

By Jensen and the $O(H/X)$ endpoint error on replacing $M+n$ by $M$ in the global average, (5) implies
$$
  \mathbb E_D\left|\mathbb E_M\prod_i f_i(M+j_iD)
       -\mathbb E_M\prod_i\mu_H(f_i;M+j_iD_0)\right|^2\to0.       \tag{6}
$$
In particular take $D_0=0$ and $H=\lfloor X^\lambda\rfloor$, $0<\lambda<1$. For a single binary label of natural mean $h$, test a binary pattern with $s$ ones and $t$ zeros by using the label and its complement. By [Local fractions](CollatzLocalFractions.md) (19a), the deterministic comparison term in (6) tends to
$$
                     \mathbb E P_{\lambda,h}^{\,s}
                                  (1-P_{\lambda,h})^{t}.
$$
For $0<h<1$ the mixing variable is strictly between zero and one almost surely by (21) there. Consequently given any $\varepsilon_X\downarrow0$, for a proportion tending to one of pairs $(M,D)$ every pattern is realized by at least $\varepsilon_X H$ of the starts $M+n$ in (5). This follows by testing against a fixed small closed neighborhood of zero and then shrinking it. The same conclusions apply for $D\in[H,2H)$ by using $D_0=0$ in the anchors and $d/H\in[1,2)$ in the box in (2).

## 5. Local uniformity

Let $a$ satisfy (1) and put $F_a(n)=f(a+n)-\mu_H(f;a)$. Then for every fixed $k\ge1$
$$
          \mathbb E_a\|F_a\|_{U^k[0,H)}^{2^k}\to0 .
$$
Use the normalization of LF §5 by the number of cubes with all vertices in the interval. Apply (2) on the cube polytope $0\le t_0+\omega\cdot\mathbf t<1$ for $\omega\in\{0,1\}^k$. Its forms are pairwise nonproportional. Expand the centered product into sublists, conjugating as usual. Replacing each raw moment by the product of the relevant local means costs $o(1)$ in mean and leaves zero. Consequently the mean over $a$ of the supremum of the absolute correlation of $F_a$ with any polynomial phase of degree below $k$ tends to zero, by the cyclic extension argument of LF §5.

Likewise
$$
   \mathbb E_a\sup_{\substack{g\ {\rm multiplicative}\\ |g|\le1}}
         \left|\frac1H\sum_{1\le n<H} F_a(n)g(n)\right|\to0.
$$
Use the Kátai argument of LF §5 on the offset variable. For any fixed finite set of primes exceeding three, (2) applied to $pn,qn$ on $0<n<H/\max(p,q)$ and the singleton terms gives vanishing mean absolute error in each off-diagonal centered sum divided by $H$, since $p/q\notin\mathcal S$ for distinct primes there. Thus even with the multipliers chosen separately at each anchor, the squared bound after Cauchy–Schwarz has expectation at most $L+o(1)$ for $|F_a|\le1$, where $L$ is the sum of the prime reciprocals. The remaining divisor-count errors are uniform in $a$. Normalize by a fixed bound on $|F_a|$, then send $L$ to infinity.
