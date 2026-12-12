# An arcsine law for synchronous Collatz meetings

## 1. From short separations to independent starts

Use the shortcut map $T$ on positive integers. A component consists of the starts whose forward orbits meet, with any time difference allowed. Write $h_C$ for its natural density. Write $p_C$ for its least cycle length if it is periodic, and $p_C=\infty$ otherwise. The densities exist, are positive and sum to one by [the density theorem](CollatzDensityClocks.md), positive visitor densities and [uniform passage](CollatzUniformPassage.md). For example all but upper density $O(B^{-.050044})$ visit $[1,B]$, which meets only finitely many components.

Put
$$
 S=\sum_{p_C<\infty}\frac{h_C^2}{p_C},\qquad
 R_\ell=\sum_{p_C\mid\ell}h_C\quad(\ell\in\mathbb Z),
 \qquad c(\beta)=\frac2\pi\arccos\sqrt{\beta}.
$$
Here $\infty$ divides only zero, so $R_0=1$. Take $n$ uniform on $[1,X]$, with $X$ integral, and independently let $u,v$ be uniform integers in $[0,D)$. The two starts are $n+u,n+v$. For lag $\ell\ge0$ call a pair a match if $T^m(n+u)=T^{m+\ell}(n+v)$ for some $m\ge0$. For negative lags interchange the two starts. Let $P_{X,D}(\ell)$ be the probability of a match.

**Theorem.** Suppose $1\le D\le X$ and $\log D/\log X\to\beta\in[0,1]$. Then uniformly in all integer lags,
$$
 P_{X,D}(\ell)=c(\beta)R_\ell+(1-c(\beta))S+o(1).                  \tag{1}
$$
The same conclusion holds on an anchor octave $[X,2X)$. It holds if we require a match by any common deadline $m=m_X$ with
$$
        (m-(\log_2 X)/d)/\sqrt{\log_2 X}\longrightarrow+\infty,
        \qquad \rho=\log_2 3,\qquad d=1-\rho/2.                      \tag{2}
$$
Here the earlier of the two observation times is $m$. In particular $m=\lceil5\log_2 X\rceil$ suffices.

For comparison, the corresponding limiting match probability for independent starts uniform through $X$ is $S$, independent of lag. At zero lag write $Q_{X,D}=1-P_{X,D}(0)$. Thus
$$
 Q_{X,D}\longrightarrow(1-S)\frac2\pi\arcsin\sqrt\beta .
$$
Let $h$ denote the density of the component of 1. It has period two. Every other periodic component has period at least three, since the only positive period-one or period-two points of $T$ are 1 and 2, both of period two, by checking the four parity strings of length two. Hence
$$
       \frac{(1-h)(1+5h)}6\le\tfrac12-S\le\frac{(1-h)(1+h)}2.        \tag{3}
$$
For every fixed positive $\beta$,
$$
  \liminf_{X\to\infty} Q_{X,D}\le \pi^{-1}\arcsin\sqrt\beta
        \quad\Longleftrightarrow\quad h=1.
$$
For example, at $D=\lfloor\sqrt X\rfloor$ the limiting disagreement is at least $1/4$, with equality precisely under universal convergence. At this width the excess over $1/4$ gives a quantitative upper bound on $1-h$ by (3). No upper estimate reaching $1/4$ is proved here.

The previous [local fraction law, (19a)–(20)](CollatzLocalFractions.md) treats invariant binary labels. Synchronous classes differ from such labels, since one common step transports all the time phases and some components have infinitely many phases. We give the extension to simultaneous phase transport. It uses the [rotation average](CollatzRotation.md), the [critical rotation profile](CollatzRotationProfile.md) and the [window reduction](CollatzParityWindows.md). The needed extensions to their estimates are given below.

## 2. The phase and its rotation

For a periodic component choose one reference cycle point $z_C$ and let $a(n)$ be the first visit time to it modulo $p_C$. For a nonperiodic one choose any reference point $z_C$ and let $a(n)=i-j$ when $T^i n=T^j z_C$. This difference is unique by nonrepetition. Always $a(Tn)=a(n)-1$ in the appropriate group. Define
$$
 L(n)=e_{C,a(n)}
$$
in the real Hilbert space with this countable orthonormal basis. Write $Ue_{C,a}=e_{C,a+1}$. Then $L(n)=U^k L(T^k n)$ for $k\ge0$. A match of two starts $n_1,n_2$ at lag $\ell$ has indicator
$$
                       \langle U^\ell L(n_1),L(n_2)\rangle .
$$
Indeed on a nonperiodic path equality of the adjusted differences is necessary and sufficient for reaching the same reference state at the adjusted times, and on a cycle the condition is the congruence.

Put $G_x(s)=L(\lfloor2^{x+s}\rfloor)$ for $0\le s<1$. On the Hilbert space of square integrable vector functions of $s$ define the isometries
$$
         W_b G(s)=U^{\lfloor s+b\rfloor}G(\{s+b\}),
              \qquad V=W_\rho.
$$
They form a group since integer parts add with carries. In particular $V^j G_x$ is the phase of the $j$th rotation with exactly the elapsed stagger $\lfloor s+\rho j\rfloor$.

The $V$-fixed vectors are constant functions of $s$ whose value is $U$-fixed. To see this extend $G$ to the line by $G(s+1)=UG(s)$. It is $\rho$-periodic if $VG=G$. On each periodic component it has the integer period $p_C$ as well, so is constant by irrationality, and the constant must be $U$-fixed. On each nonperiodic component a single coordinate of the extension belongs to $L^2(\mathbb R)$ since consecutive unit intervals use distinct coordinates of the original function. Periodicity forces that coordinate to vanish.

Write $\Pi$ for this orthogonal projection. Then
$$
    \Pi G_x\longrightarrow b_*=
       \sum_{p_C<\infty}\frac{h_C}{p_C}\sum_{a\bmod p_C}e_{C,a},
       \qquad \|b_*\|^2=S.                                          \tag{4}
$$
Indeed the coefficient is the component's angular mass divided by $p_C$. Angular masses converge to natural densities by partial summation. Their tails are uniformly small in the limit by $\sum h_C=1$.

For long rotations we will use the estimate
$$
 \left\|J^{-1}\sum_{j=0}^{J-1}V^j G_x-b_*\right\|_2=o(1)
                      \qquad (x\to\infty,\ J/\sqrt x\to\infty).       \tag{5}
$$
Here and throughout, the norm inside the angular integral is the Hilbert norm.

### Proof of (5)

Use [the rotation argument, §§2–5](CollatzRotation.md), with the following changes. We detail the role of the phase to distinguish ordinary scalar averages from (5). Denote the average of $V^j$ by $B_J$. For the small angle smoothing $A$ use the average of $W_t$ over $0\le t\le w$. This commutes with $V$ and $\Pi$ and preserves the projected part. With the notation $r=x/1000$, $w=2^{r-x}$, $k=\lfloor r/100\rfloor$, $p\sim\mathrm{Bin}(k,1/2)$, the comparison (3) of that note becomes
$$
           \|A G_x-\mathbb E_p U^k A G_{x-k+\rho p}\|_1
                          \ll r^{-1/4}\log r.                         \tag{6}
$$
The wrap interval costs $O(w)$. Off it the initial $k$ steps insert $U^k$, independent of the count. For the progression comparison one may use [uniform passage, (5)–(6)](CollatzUniformPassage.md) with a fixed small enough proportion of $r$ for $k$ if needed. Indeed the extra steps $N$ insert the same $U^N$ on both sides. More explicitly take $k=\lfloor r/(100(d_0+1))\rfloor$, $N=d_0k$, with $\sum_{j<k}D_N(j)\ll k^{-3}$ as in that note. This smaller $k$ works throughout. Trim each residue row to complete $2^N$ blocks of consecutive indices, with exponentially small error. A row $b+3^p i$ with an arbitrary initial index $i_0$ is handled by moving $i_0$ to a multiple of $2^N$ at the same cost. The translated version of the exact row identity simply shifts all the quotient indices by $i_0/2^N$. Compare to the ordinary interval of matching length and location as there. The vector norm of the difference is bounded by testing against unit vectors, since the scalar row bound is uniform in tests. This proves (6) with the smaller $k$.

Jensen and commutation of the constant operator $U^k$ with $V,\Pi$ give the analogue of (4) there for $\|(1-\Pi)B_J A G_x\|_2^2$. For the smoothing loss set
$$
             C_j=\langle G_x,(1-A^*A)V^jG_x\rangle.
$$
We claim the identical bound $|C_j|\ll x^{-1/400}+\exp(-c j^2/x)$ on $1\le j\le2x^{.55}$. In §§4–5 of the cited proof use the vector coefficients
$$
             B_l(u)=U^{s_l}L(\lfloor3^l2^{-s_l}u\rfloor),
              \qquad s_l=\lceil v+\rho l\rceil .
$$
At the first crossing this agrees with the actual phase except on the same fair pair error, since the first $s_l$ steps have been restored. To pass from $l$ to $l+1$, spend $s_{l+1}-s_l$ steps on the first representative before the balanced pair comparison. Both now have equal elapsed time $s_{l+1}$, so merging preserves the corrected phase exactly. The mask approximation (6) there holds with the same $L^1$ error. On angular pieces where the wraps are constant, $V^j$ inserts the fixed power $U^{\lfloor s+\rho j\rfloor}$ in the second vector. The smoothing crosses a wrap only on a set of length $O(w)$ and one may split the pieces at their wrap endpoints before the short averaging shifts. Thus the scalar coefficient product multiplying each four-path mask integral there is replaced by
$$
        \langle B_{b_i}(u),U^{\lfloor s+\rho j\rfloor}B_{b_l}(\beta u)\rangle
$$
of absolute value at most one. All other steps of the correlation estimate concern the same scalar masks, including the four-path estimate. This proves the claim. Here $\beta$ inside this display is the rotation slope used in the cited proof.

Thus if $E(x,J)=\|(1-\Pi)B_J G_x\|_2^2$, the descent inequality (2) of that proof gives
$$
 E(x,J)\ll R^{-1/400}+\sqrt x/J+\sup_{R/2\le y\le R}E(y,J)
                    \quad(x\ge2R,\ J\ge\sqrt x).
$$
The smaller fixed $k/r$ merely changes the fixed geometric factor in the descent. The triangular correlation sum and splitting of longer rotation ranges use unitarity of $V$. For fixed $R$ the family $G_y$, $R/2\le y\le R$, is compact in $L^2$ by bounded convergence away from finitely many jump points at each limit of $y$. The mean ergodic theorem gives $B_J\to\Pi$ strongly, hence uniformly on this compact set. Now take $J/\sqrt x\to\infty$ and then $R\to\infty$. This and (4) prove (5).

## 3. Two phases at critical rotation separation

For any uniformly bounded, piecewise uniformly Lipschitz angular probability density $w$ with boundedly many pieces, write
$$
 F_x(j_1,j_2;\ell,w)=\int_0^1 w(s)
                  \langle U^\ell V^{j_1}G_x(s), V^{j_2}G_x(s)\rangle\,ds.
$$
These conditions include translations of the density $(\log2)2^s$. For $j_i/\sqrt x\to a_i$ we claim
$$
 F_x(j_1,j_2;\ell,w)
     =S+(R_\ell-S)\operatorname{erfc}(d^{3/2}|a_1-a_2|)+o(1)         \tag{7}
$$
uniformly in $\ell$ and such densities with fixed bounds.

We use [the critical rotation proof, §§2–5](CollatzRotationProfile.md). Its inputs on the angular starts, signs, two copies and counts are unchanged. The following identifies the phase version of every label comparison. Adding an integer $J$ to both indices only translates the angular density, since $V^J$ uses the same unitary on both sides of the inner product. At each index write
$$
 U_{x,j}=2^{x+\{s+\rho j\}},\quad z_{x,j}=\lfloor U_{x,j}\rfloor,\quad
 p_j=\lfloor s+\rho j\rfloor .
$$
Thus the phase is $U^{p_j}L(z_{x,j})$. Adjacent phases agree outside angular mass $O(x^{-1/2})$ by spending $p_{j+1}-p_j$ steps at the first input and applying the fair pair estimate, as in the adjacent-index comparison of the cited proof. In detail, the first input times three divided by $2^{p_{j+1}-p_j}$ gives the second up to bounded error. Fix the first input's residue through $p_{j+1}-p_j$ steps and its real fractional part. The two resulting states have odd strides $3^b,3$ and the normalized integer offset is bounded by an absolute constant, with $0\le b\le2$. Thus the pair estimate applies to the common remaining binary source. The finitely many wrap pieces cost at most a bounded density factor. The same argument applies in the presence of any extra common unitary.

For the move from $x$ to $y=x-v$ where $v=\lfloor\theta x\rfloor$, $\theta=1/100$, follow a single input through its first crossing of $t-\rho q(t)\ge v$, with $q=q(t)$. Write
$$
          t_l=\lceil v+\rho l\rceil,\qquad
          w_l=\lfloor 3^l2^{-t_l}U_{x,j}\rfloor .
$$
The crossing comparisons in §4 of the critical rotation proof give equality of
$$
 U^{p_j} L(z_{x,j}),\quad
 U^{p_j+t_l}L(w_l),\quad
 U^v V^{j+l}G_y(s)
$$
simultaneously for $q\le l\le q+\lceil\Delta\sqrt x+3x^{.45}\rceil$, except with probability $O(\Delta)+o(1)$. Indeed $w_q$ is compared with the state after $t_q$ steps, and each next comparison spends $t_{l+1}-t_l$ steps on $w_l$. Both elapsed totals coincide before each pair merger. For the last expression, $e=p_j+t_l-v-p_{j+l}\in\{0,1\}$. If $e=0$ the lower-octave input is $w_l$ itself. If $e=1$ it is $2w_l$ or $2w_l+1$. One step there produces $w_l$ or $3w_l+2$. In the latter case use the same bounded-gap pair estimate on the odd-stride progression for $w_l$. All estimates use the stopped prefix and run the full indicated range of comparisons before any selection by a count box. The common factor $U^v$ cancels in the inner product.

Consequently the binning and two-copy argument proving (5) in that note applies to $F_x$ as written. In the frozen lower product the two factors are now vectors, and their inner product with the additional unitary $U^\ell$ has absolute value at most one. The angular wrap positions of the lower factors contribute only boundedly many extra subdivisions for each fixed bin. Thus the same conditional concentration (6) of the count boxes gives the one-step approximation. The common rotation subtracted from both indices may translate $w$, without changing its bounds. Iterating as in (8) there, at each fixed $m$ the answer is
$$
 \mathbb E F_{x_m}\big(\lfloor\sqrt x B_1(t_m)\rfloor,
                       \lfloor\sqrt x B_2(t_m)\rfloor;\ell,w_m\big)+o(1),
$$
with $x_0=x,\ x_{i+1}=x_i-\lfloor\theta x_i\rfloor$, $t_m=1-(1-\theta)^m$, and the two coalescing Brownian motions $B_i$ starting at $a_i$ with variance rate $1/(4d^3)$. To keep the angular density a deterministic translate of $w$, restore any common index subtracted for sorting before the transition. At the end of the step subtract just the common deterministic rounding center from §4 of the cited proof. An error of one index costs $O(x_i^{-1/2})$. Equal initial positions follow by the adjacent bound. These comparisons are uniform on compact sets of scaled indices by passing to convergent subsequences as in §5 there.

For coincident positions the inner product is the indicator that the component period divides $\ell$. Apply natural density to a fixed finite list of components and bound the rest by their small total mass. This gives integral $R_\ell+o(1)$ uniformly over translations and over $\ell$. For the remaining two distinct Brownian positions, the subprobability densities at $t_m$ approach the corresponding density at time 1 in $L^1$, by the independent Gaussian paths and reflection, or the freezing argument of §5 there. Approximate the limiting density by finite sums of indicators of bounded product intervals. On each such box the two rotation averages each approach $b_*$ in $L^2$ by (5) in the successive limits $x\to\infty$, $m\to\infty$. Their lengths are of order $\sqrt x$, with ratio to $\sqrt{x_m}$ tending to infinity in these limits. Arbitrary starting indices do not affect the estimates since $V^j b_*=b_*$. Therefore the weighted integral of the inner product tends to $\langle U^\ell b_*,b_*\rangle=S$ uniformly in $\ell$. The two Brownian positions are equal at time 1 with probability $\operatorname{erfc}(d^{3/2}|a_1-a_2|)$ by reflection. This completes (7).

## 4. From independent offsets to rotations

Write $B_D(n)=D^{-1}\sum_{u<D} L(n+u)$. Conditional independence means the desired probability is the mean of $\langle U^\ell B_D(n),B_D(n)\rangle$. First take $\beta\in(0,1)$ and work on an anchor octave. Put $x=\log_2 X$, $a=\log_2D$, $r=\lfloor x^{1/4}\rfloor$, $v=a-3r$ and $K=\lceil20x\rceil$. Use the independent reduction (3) of [the late parity window theorem](CollatzParityWindows.md) on the interval $[n,n+D)$, retaining the endpoint at $K$. For independent fair bits with counts $P_j$ let
$$
    J=\min(K-r,\inf\{j:j-\rho P_j>v\}),\qquad Q=P_J .
$$
Then, uniformly in $n$,
$$
 B_D(n)=
    \mathbb E\left[U^J L(\lfloor3^Q2^{-J}(n+Z)\rfloor)\right]+o(1) \tag{8}
$$
in Hilbert norm, where $Z$ is independent uniform on $[0,D)$. Indeed $L(n+u)=U^K L(T^K(n+u))$, and on the reduced side $K-J$ steps are undone by the same identity. The real sample always yields a positive integer at this stage on the octave for large $X$. No prefix is retained as an observed quantity of the original starts.

The cap $K-r$ has probability $o(1)$ of being needed, since $20d>1$. Except for that tail,
$$
             J=\lfloor v+\rho Q\rfloor+1,
 \qquad\frac{Q-v/(2d)}{\sqrt x}
                \ \Rightarrow\ \mathcal N(0,\beta/(4d^3)).            \tag{9}
$$
The strict crossing overshoots by at most one. The centered count martingale and its maximal inequality put $J=v/d+O_{\Pr}(\sqrt x)$. Replacing its centered count by that at $\lfloor v/d\rfloor$ costs $o_{\Pr}(\sqrt x)$ by the same inequality on a bounded multiple of $\sqrt x$ steps. Since $Q-v/(2d)=(P_J-J/2)/d+O(1)$, (9) follows.

Write the anchor as $n=\lfloor u_0\rfloor$, $u_0=2^{x+s}$ with $s$ of density $(\log 2)2^s$ on $[0,1)$. This gives the uniform integer octave. Let $v_0=\lfloor v\rfloor$, $y=x-v_0$. On (9),
$$
        e=J-v_0-\lfloor s+\rho Q\rfloor\in\{0,1,2\}.
$$
The corrected phase inside (8) may be replaced by $U^{v_0}V^QG_y(s)$ with mean norm error $o(1)$. Indeed the latter has exponent $J-e$ and its input is $\lfloor 2^e3^Q2^{-J}u_0\rfloor$. The former equals $U^{J-e}$ times the label of $2^e\lfloor3^Q2^{-J}(n+Z)\rfloor$. These inputs differ by $O(2^{3r})$. For rigor, fix $J,Q,Z$ and bound over the three candidate $e$ values without conditioning on their angular pieces. For each $e$ the difference has only boundedly many possibilities, since it differs from $2^e3^Q2^{-J}Z$ by a bounded quantity. The reference $\lfloor 2^e3^Q2^{-J}u_0\rfloor$ has atom sizes $O(2^{-y})$ in an interval of length $O(2^y)$. For each possible offset the zero-gap fair pair bound over $\lfloor y/2\rfloor$ bits therefore gives mismatch probability $O(\sqrt{r/y})=o(1)$. This proves the replacement.

Use independent $Q_1,Q_2$ in the inner product and remove the common deterministic index $\lfloor v/(2d)\rfloor$, translating the angular density. Then $y/x\to1-\beta$, so (7) and (9) give limiting mixture weight
$$
 \mathbb E\operatorname{erfc}
           \left(\sqrt{\frac{\beta}{2(1-\beta)}}\,|G|\right)
   =\Pr\!\left(|G'|\ge\sqrt{\frac{\beta}{1-\beta}}|G|\right)
   =\frac2\pi\arccos\sqrt\beta
$$
for independent standard normals $G,G'$. This proves (1) on octaves. Dyadic subdivision and dropping an arbitrarily small bottom proportion gives it on prefixes.

## 5. End cases, independent starts and deadlines

If $\beta=0$, a direct average of the fair pair bound (4) over offsets gives match of the two unshifted phases with probability $1-O(\sqrt{(1+\log D)/\log X})$. Then natural densities give the asserted answer $R_\ell+o(1)$ uniformly in the lag.

For $0<\gamma<1$ write $D'=\lfloor X^\gamma\rfloor$. On $[1,3X]$, the zero-lag calculation already proved yields
$$
    \lim_{X\to\infty} \mathbb E\|B_{D'}(n)-b_*\|^2
                                  =c(\gamma)(1-S).                  \tag{10}
$$
Indeed $\langle L(n),b_*\rangle$ is the invariant component weight $h_C/p_C$ on periodic components and zero otherwise, so its limiting mean is $S$. When $\beta=1$, partition $[0,D)$ into blocks of length $D'$ with a negligible remainder. By convexity, averaging the squared norm for $B_D-b_*$ on either anchor range is bounded by three times the average in (10) up to $o(1)$, since each block's anchors lie in $[1,3X]$. Let $\gamma\uparrow1$. Thus $B_D\to b_*$ in mean square, proving (1) at $\beta=1$. Likewise the mean of $L$ through $X$ differs from the mean of $B_{D'}$ there by $O(D'/X)$. By (10) its norm distance to $b_*$ tends to zero. This proves the independent-start assertion.

Finally take any finite list of components accounting for all but an arbitrarily small density. In each choose a common target visited by all members of that component up to some fixed large bound $B$. Such a target exists by finite intersection of forward tails, and can be on the cycle in the periodic case. All members of each listed component except for upper density $O(B^{-.050044})$ then visit their target. By the fixed-target clock theorem, under (2) all these visits except a set of density $o(1)$ have occurred by the deadline. The same errors apply up to a bounded factor to either shifted marginal, since each has atoms at most $1/X$ through $3X$. In a periodic component matching phases give equal endpoints at the specified times once both have entered the cycle. In a nonperiodic component, once both have visited the same target, their relative positions on its nonrepeating path are fixed, so if they ever match at the prescribed lag, they already match at the deadline. These deductions are uniform in the lag. Increasing $B$ and the finite list proves the deadline version.

## 6. Recovering the full missing density by two further steps

There is a linear identity sharper than (3). Fix the deadline $m$ as in (2) and form the local empirical endpoint distribution
$$
 \pi_{n,m}(y)=\frac1D\#\{0\le u<D:T^m(n+u)=y\}.
$$
For every nonnegative integer $l$, uniformly even when it varies with $X$,
$$
 \frac12\,\mathbb E_n\sum_y(\pi_{n,m+l}(y)-\pi_{n,m}(y))^2
                      = c(\beta)(1-R_l)+o(1).                     \tag{11}
$$
Indeed the two squares give zero-lag probabilities at their respective deadlines, and the mixed product is the lag-$l$ probability. Their independent contributions $S$ cancel in (1). Equivalently one may take zero lag minus lag $l$ at deadline $m$ alone, with the same limit. The symmetric version in (11) is always nonnegative at finite $X$.

In particular $R_2=h$. Thus for every $\beta<1$ this mean squared difference after two further steps tends to zero if and only if every positive integer reaches 1. More precisely,
$$
                1-h=\frac{1}{2c(\beta)}
                    \lim_{X\to\infty}\mathbb E_n
                    \|\pi_{n,m+2}-\pi_{n,m}\|_2^2.                 \tag{12}
$$
At the square-root width $c(1/2)=1/2$, so **the unscaled limit equals the missing density**. At $l=\operatorname{lcm}(1,\ldots,j_X)$ with any $j_X\to\infty$, $1-R_l$ tends to the natural mass of the nonperiodic components, by dominated convergence. Thus the same finite statistic with this lag isolates escape, and subtracting it from the two-step version isolates all other periodic components. The power-width restriction matters. When $\beta=1$ all these differences vanish regardless of the component structure.

## 7. The first meeting before the critical clock

Assume $0<\beta<1$ for the rest of the note. Let $M$ be the first synchronous (lag-zero) meeting time, infinite if the pair never meets. For $0\le t<1$,
$$
      \Pr\{M\le t x/d\}\longrightarrow
          \begin{cases}
            0,&0\le t\le\beta,\\
            \dfrac2\pi\arccos\sqrt{\beta/t},&\beta<t<1 .
          \end{cases}                                               \tag{13}
$$
Here $x=\log_2 X$. In particular the limit below the critical clock is independent of all basin densities.

We justify carefully the finite-time use of the angular argument. First take $\beta<t<1$ on an anchor octave, $K=\lfloor tx/d\rfloor$. The endpoint reduction (8) holds with the original starts observed after exactly $K$ steps, by the same window theorem. Thus for each offset one may use the reduced endpoint after $K-J$ further steps with independent fair reduction data. The cap $K-r$ is negligible by $t>\beta$. In the comparison after (9), the paired initial states can be required to fuse within any sufficiently small fixed positive multiple of $x$ steps. Indeed decrease $\lfloor y/2\rfloor$ in that argument to the smaller of this length and $\lfloor y/2\rfloor$. Thus in place of the original endpoints one may use
$$
               T^{K-v_0-p_{Q_i}(s)} z_{y,Q_i},
               \qquad y=x-v_0 .
$$
After removing a common index $q_0=\lfloor v/(2d)\rfloor$, each has elapsed time of the form
$$
             K-v_0-p_{q_0}(s)-p_{Q_i-q_0}(\{s+\rho q_0\}).
$$
The common deadline before subtracting the last term is $(t x-v)/d+O(1)$, since $1+\rho/(2d)=1/d$.

In the angular calculation use the bounded test that the two staggered endpoints have met at a specified common deadline $H$, so that their actual elapsed times are $H-p_j(s)$ at index $j$. We need the descent only while the remaining deadline exceeds a fixed positive multiple of $x$. For a descent reducing the rank by $v'$ with planned common cost $v'/d$, assume this slack **after** paying that cost. Then the same proof as §3 applies, decrementing $H$ by $v'/d+O(1)$ per descent. Here are the details.

* On a fixed bounded box of rescaled indices and counts all crossing and rounding times differ from the planned cost by $O(\sqrt x)+o(x)$. The comparisons after a crossing or between adjacent rotations are now made using only $c_0 x$ extra bits for sufficiently small fixed $c_0>0$. This is less than the reserved slack and than the available binary precision in the cited comparisons. Their errors remain $O_{c_0}(\Delta)+o(1)$ after summing adjacent comparisons. Once the states agree, they agree at every subsequent common time.
* In the box-averaging argument the endpoint test at fixed lower indices is still constant between the lower floor boundaries and the angular wraps, since it is an arbitrary deterministic function of the two lower integers and their two staggered times. Hence the same empirical mask estimate applies. Rounding nearby indices at the lower rank uses the same adjacent bound with the reserved slack.
* Subtracting a deterministic common index $J'$ nearest to $v'/(2d)$ adds $v'+\lfloor s+\rho J'\rfloor=v'/d+O(1)$ to the common cost. The two possible deadlines can always be sandwiched by fixed rounded deadlines differing by a bounded number of steps, since equal-time meeting is monotone. Temporary shifts for sorting and their inverse shifts cancel, as in §3.

Fix $0<\epsilon<t-\beta$, sufficiently small in terms of $1-t$. Perform a fixed finite number of descents until removing a total rank $(t-\beta-\epsilon)x+o(x)$ from the rank $y$. This can be done with one common ratio $\theta\le1/100$ per descent, choosing the number of steps and $\theta$ such that $(1-\theta)^m=(1-t+\epsilon)/(1-\beta)$. The one-step argument of [the rotation profile](CollatzRotationProfile.md), §§2–4, works at every fixed $0<\theta\le1/100$ by taking $v'=\lfloor\theta x_{\rm cur}\rfloor$, horizon $v'/d+O(1)$, and shift size $2^{v'-(\log x_{\rm cur})^2}$. The horizon remains below half the rank, while $v'$ and the horizon stay proportional to it, as required by the block and bracket estimates. Choose all comparison slacks smaller than $\epsilon x/(10d)$.

By (9), Brownian scaling and the transition of §3, at this lower rank the two indices are modeled by
$$
                  j_i=\lfloor \sigma_0\sqrt x\, B_i(t-\epsilon)\rfloor,
                  \qquad \sigma_0=1/(2d^{3/2}),
$$
where standard Brownian motions $B_1,B_2$ start at zero and move independently to time $\beta$, then coalesce upon meeting. The lower angle has a bounded translated density. The approximation for the endpoint test follows directly by the finite-step iterations above. For precision in replacing (9) by its Gaussian law one can couple its scaled pair of indices with the limit pair with discrepancy $o_{\Pr}(1)$, independent of the angular sample. A change of $o(\sqrt x)$ in an index costs $o(1)$ by the adjacent estimate with the reserved slack, and the same applies to every intermediate rounding. Thus there is no appeal to continuity of a test at exact equality of endpoints.

The remaining common deadline is $H=(\epsilon+o(1))x/d$. Equal lower indices give equal endpoints. Distinct lower indices give unequal endpoints with probability tending to one in the successive limits $x\to\infty$, $\epsilon\downarrow0$, apart from Brownian pairs that are themselves arbitrarily close. Indeed under the bounded angular density, each lower integer has bounded density relative to its octave. Its early count satisfies, uniformly for $0\le k\le 2\epsilon x/d$,
$$
             Q_k-k/2=O_{\Pr}(\sqrt{\epsilon x}),
$$
by the binary maximal inequality since $2\epsilon/d<1-t$. The starting integers have sizes $2^{(1-t+\epsilon+o(1))x}$ up to bounded factors in a common octave. They stay exponentially large throughout, so the cumulative log correction is $o(1)$. After $H-p_{j_i}$ steps the difference of their log-base-two heights is
$$
       d\rho(j_1-j_2)+O_{\Pr}(\sqrt{\epsilon x})+O(1).
$$
For distinct Brownian particles with separation exceeding $\epsilon^{1/4}$ the probability that the error overwhelms the leading difference tends to zero. The mass of distinct particles with separation $\le\epsilon^{1/4}$ tends to zero by domination by the two independent Gaussian positions before any merger. Thus (13) follows by reflection at time $t$ as in §4. The case $t\le\beta$ follows by monotonicity and letting $t\downarrow\beta$ from above. The prefix version follows by dyadic subdivision, since bounded changes in $x$ do not affect the limits.

## 8. The central transition, including moving lags

Use the standard Brownian pair of §7 and put $W_i=B_i(1)$. Define
$$
 D_\beta(a,b)=\Pr(W_1\ne W_2,\ W_1\le a,\ W_2\le b),
 \qquad C_\beta(a)=\Pr(W_1=W_2\le a).
$$
Thus $C_\beta(+\infty)=c(\beta)$, $C_\beta(0)=c(\beta)/2$ by reflection symmetry, and $D_\beta(+\infty,+\infty)=1-c(\beta)$.

Take any sequence of deadlines $m$ and lags $\ell\ge0$ with
$$
   \frac{m-x/d}{\rho\sigma_0\sqrt x}\to\lambda\in\mathbb R,
       \qquad
   \frac{m+\ell-x/d}{\rho\sigma_0\sqrt x}\to\lambda'\in[\lambda,+\infty].
$$
Then for the starts $n_1=n+u,n_2=n+v$,
$$
 \Pr(T^m n_1=T^{m+\ell}n_2)
      =S D_\beta(\lambda,\lambda')
         +R_\ell C_\beta(\lambda)
         +{\bf1}_{\ell=0}\,[c(\beta)-C_\beta(\lambda)]+o(1).          \tag{14}
$$
For fixed $\ell>0$ this implies
$$
     \tfrac12\,\mathbb E_n\|\pi_{n,m+\ell}-\pi_{n,m}\|_2^2
                    \to c(\beta)-R_\ell C_\beta(\lambda).
$$
In particular at $D=\lfloor\sqrt X\rfloor$, $m=\lfloor x/d\rfloor$ and lag two the unscaled mean square tends to $1-h/2$.

### Marked arrival law

Fix a finite list of periodic components. Mark a start by its listed component, its phase and the first entrance time $E$ into the cycle. Use a cemetery mark for every unlisted component. Record the phase data only through the difference when the two listed components agree. Record exact equality of entrance times for such a pair, in addition to the centered coordinates $(E-x/d)/(\rho\sigma_0\sqrt x)$. These data converge jointly to the following rule.

* Assign independent marks to the distinct values among $W_1,W_2$, using each phase of each listed $C$ with probability $h_C/p_C$, and the remaining probability for the cemetery.
* The centered coordinates of the listed starts are $W_i$. Exact entrance times agree for a common listed component exactly on $W_1=W_2$ in the limit.

Here is a proof detailing the additional observations needed in §§3–4. At index $j$ use the corrected time $p_j(s)+E(z_{x,j})$, and correct the phase by $U^{p_j(s)}$. Every comparison through the first crossing, adjacent-index changes, or rounding using the extra step between octaves preserves this time as well as the corrected phase. Indeed these comparisons arrange a meeting at equal corrected time before either start can enter one of the finitely many fixed cycles. They use fewer than half the current rank in steps from states of size $2^{x_{\rm cur}+o(x_{\rm cur})}$, and $Tn\ge n/2$. Thus equalities of corrected times are preserved exactly. In the frozen-bin argument the additional tests are bounded functions of the same lower integers and elapsed times, constant before their respective floor or wrap boundaries. When removing the deterministic common index from a descent of rank $v'$, both times lose the same $v'/d+O(1)$ steps, with no effect on the exact equality flag, and the phases are shifted together. The change after centering by the new rank is $O(1)$ before dividing by $\rho\sigma_0\sqrt x$. Hence for bounded Lipschitz tests of the centered coordinates it is negligible at each of a fixed number of descents. This is also the exact clock comparison of [the window profile, §2](CollatzWindowProfile.md), here applied to finitely many fixed cycles.

For the initial change from offsets to rotations, use the proof of (3) in [the late parity window theorem](CollatzParityWindows.md), §1, with $K=\lceil20x\rceil$. At the $i$th comparison before the stop, set $y_i=a-i+\rho P_i\ge3r$. The ordinary real sample has lower endpoint at least $2^{y_i}X/D$ on an anchor octave. The one-bit comparison couples the states after $1+L$ steps with $L\le y_i/3$. Both compared segments stay exponentially high in $y_i$, also on the side starting after the one scaled step. Hence entrance times can be read from the coupled state with the elapsed time restored, at exactly the same error cost. The telescoping comparison therefore preserves all requested marks, now adding $J$ to the entrance time at the reduced input. The paired replacement following (9) preserves this corrected time too, as it spends only $O(1)$ initial steps and at most $y/2$ further steps at the lower rank $y$. Removing the common index loses $v/d+O(1)$ steps as in §7. This proves the marked reduction on octaves. Prefixes follow by dyadic subdivision.

Consequently, after a fixed number $k$ of angular descents at ratio $\theta=1/100$, the centered time at each listed position is modeled by
$$
 \frac{p_{j_i}(s)}{\rho\sigma_0\sqrt x}
      +\frac{E(z_{x_k,j_i})-x_k/d}{\rho\sigma_0\sqrt x},
 \qquad j_i=\big\lfloor\sigma_0\sqrt x\, B_i(1-b_k)\big\rfloor,
 \quad b_k=(1-\beta)(1-\theta)^k,\quad x_k/x\to b_k .
$$
Here $x_k$ starts from $y$ before the angular descents, and $s$ has a bounded translated density. The second term is $O_{\Pr}(\sqrt{b_k})$ uniformly in the successive limits, by the fixed-target clock theorem on the lower octave. Indeed the first entrance differs from the first visit to a prescribed cycle point by at most the fixed period. The estimate holds uniformly in the indices by the bounded angular density. The first term differs from $B_i(1-b_k)$ by $O(1/\sqrt x)$.

Equal indices at this last stage have exactly equal corrected times and equal corrected phases if listed. Their component probabilities are $h_C+o(1)$ uniformly by natural density. At distinct Brownian positions, the limiting subprobability law has a joint density. Thus the chance of an exact time tie there tends to zero, by the preceding error estimate and then letting $k\to\infty$. To see independence of the other marks on this part, approximate the limiting density by rectangles as in §3, also approximating the continuous tests of the centered times by constants there. The finite coordinates of each rotation average converge to $h_C/p_C$ by (5), and the cemetery probability follows by subtraction. The products therefore give independent marks. These arguments keep precisely the common-shift-invariant phase observations claimed above. This proves the marked law.

### Proof of (14)

For each fixed periodic component $C$ the eventual lagged contribution equals
$$
     {\bf1}_{p_C\mid\ell}\,h_C\,c(\beta)
          +(1-c(\beta))\,h_C^2/p_C+o(1)
$$
by the phase congruence and the marked law. This remains true for varying lags by splitting into the finitely many residues modulo $p_C$. For $\ell>0$ the sum over periodic components already accounts for (1), after taking larger finite lists. Hence matches in nonperiodic components have negligible probability for these lags.

If both adjusted observations are on a common cycle, their equality is equivalent to the phase congruence. By the marked law the probability of this event summed over all cycles is
$$
    S D_\beta(\lambda,\lambda')+ R_\ell C_\beta(\lambda)+o(1)
$$
for $\ell>0$. Thresholds are continuity points since each $W_i$ has a Gaussian marginal. If equality holds before entrance into a common cycle, necessarily $E(n_2)-E(n_1)=\ell$. For $\ell>0$ this has vanishing probability on every fixed periodic component. Indeed the branch with exact equality of entrance times is excluded, and off this branch the limiting standardized difference has a density. This also treats $\lambda'=+\infty$ by tightness. Unlisted periodic components cost at most the omitted densities in the limit. This proves (14) for the positive lags.

At lag zero, (13) supplies a lower bound tending to $c(\beta)$ as $t\uparrow1$. The additional contribution from pairs on a cycle with unequal entrance times and equal phases by the deadline is $S D_\beta(\lambda,\lambda)+o(1)$. These events are disjoint from the early meeting up to a negligible probability. Indeed a synchronous meeting before cycle entrance implies equal entrance times, and the probability of entrance by $tx/d$ is negligible on a fixed list when $t<1$. For the matching upper bound start with the eventual probability $c(\beta)+(1-c(\beta))S+o(1)$ from (1). Subtract all pairs with common cycle, equal phases, unequal entrance times and at least one entrance after the deadline. By the marked law their probability tends to $S(1-c(\beta)-D_\beta(\lambda,\lambda))$, and none can meet by the deadline. This proves (14) also for lag zero.

## 9. First intersections with two deadlines

Return to $1\le D\le X$. Write $F_0=T$ and let $F_1$ be the ordinary Collatz map, which sends an odd $u$ to $3u+1$. Both maps have the same components, since their odd states agree. Set
$$
   v_b=\frac{1+b/2}d,\qquad s_b=(\rho+b)\sigma_0,\qquad J_*=\sum_C h_C^2 .
$$
For $b,b'\in\{0,1\}$ and deadlines $k,l$, let $I$ be the event
$$
          F_b^i(n_1)=F_{b'}^j(n_2)
                  \qquad\text{for some }0\le i\le k,\ 0\le j\le l .
$$
The times need not be equal. Put
$$
 r_*=\min\left(x,\frac{k}{v_b},\frac l{v_{b'}}\right),
 \quad \lambda_1=\frac{k-v_b x}{s_b\sqrt x},
 \quad \lambda_2=\frac{l-v_{b'}x}{s_{b'}\sqrt x},\qquad
 \beta_X=\frac{\log_2D}{x}.
$$
Extend $c(u)=0$ for $u\ge1$. For the function $D_\beta$ of §8 put $D_0=0$ and $D_1(a,b)=\Phi(a)\Phi(b)$, with $\Phi$ the standard normal distribution function.

**Theorem.** Uniformly as $X,\min(k,l)\to\infty$,
$$
      \Pr(I)= c\!\left(\frac{\log_2D}{r_*}\right)
           +J_* D_{\beta_X}(\lambda_1,\lambda_2)+o(1).             \tag{15}
$$
In particular at logarithmic exponent 1 the two starts sharing an anchor have the same leading intersection law as two independent samples. When $D\to\infty$ is subpolynomial in $X$, the transition instead occurs entirely on the scale $\log D$. The median first intersection for equal shortcut deadlines is then asymptotic to $2(\log_2 D)/d$.

First assume $\beta_X\to\beta\in(0,1)$. Take subsequences on which both thresholds and $r_*/x$ have limits. The Brownian expression is continuous under such limits, including at $\beta=0,1$. Indeed one can couple on the same two independent Brownian paths, merging at their first meeting after $\beta$. Almost surely the paths are separated at any fixed $\beta>0$, so the merging time and the resulting positions are unchanged under small perturbations of $\beta$ in that coupling. The endpoint facts follow from the collision probability $c(\beta)$, and the threshold boundaries have zero marginal mass.

### First landing and both clocks

Fix $B\ge4$. For each start let $Z$ be the first state in $[1,B]$ reached by the shortcut map, with a cemetery mark on avoidance. Write $E$ for the first entrance time and $P$ for the number of odd departures through that time, excluding the endpoint. Under $F_b$ the same first state is reached at time $E+bP$, since the intermediate state inserted after an odd departure above $B$ exceeds $B$.

Each landing site $z$ has a natural probability $a_z(B)$ by the [density theorem](CollatzDensityClocks.md) for labels invariant above $B$. From [the first landing bound (1)](CollatzDeadline.md) by sending its time parameter to infinity, and then taking a singleton for its exceptional landing set, we have
$$
 \delta_B=1-\sum_{z\le B}a_z(B)\to0,\qquad
 \eta_B=\max_{z\le B}a_z(B)\to0.                                   \tag{16}
$$
Write $J_B=\sum_C(\sum_{z\in C,\ z\le B}a_z(B))^2$. Then $|J_B-J_*|\le2\delta_B$, since the inner sums are at most $h_C$.

The marked law of §8 holds with these landing labels in place of cycle marks. Assign independent $Z$ marks to the distinct values among $W_1,W_2$, with probabilities $a_z(B)$ and cemetery probability $\delta_B$. On each finite mark the two centered clocks
$$
         \frac{E+bP-v_bx}{s_b\sqrt x},\qquad b=0,1,
$$
both tend jointly to the corresponding $W_i$. The indicator of **exact** equality of the two finite triples $(Z,E,P)$ converges jointly to the indicator that $W_1=W_2$ with finite mark.

All comparisons of §8 now occur before any visit to $[1,B]$. In the one-bit comparison also retain the total count on the segment through the coupling, as in (3) of the parity window proof. Restore the fair count $Q$ in (8), and at an angular index $j$ restore $j$ in addition to the elapsed time $p_j(s)$. The odd-stride fair pair mergers are balanced. At adjacent indices the difference $b_0-1$ of the two initial charges after alignment, with $b_0$ the count spent on the first input, is exactly the difference of the exponents of the odd strides. The same identity holds in the step from $w_l$ to $w_{l+1}$ in §3, and in the extra step between octaves the extra count is zero or one in agreement with the new stride. Thus $j+P$ is preserved with the common restoration of the subtracted deterministic index. This is precisely the charge bookkeeping of [the window profile, §2](CollatzWindowProfile.md). In the initial comparison following (9) the zero-gap pair uses only initial doublings, which add no odd charge. A common deterministic index change shifts both charges by the same integer. These comparisons therefore preserve the triple equality flag.

For the long-rotation averages of the finitely many landing labels use (5) with scalar values and $U=1$. In its proof take the lower cutoff $R$ larger than a fixed multiple of $1+\log_2 B$. All comparisons of the labels in that proof are then above $B$. The initial steps and the extra transfer steps in (6) have combined length less than $x/100$, and the first-crossing and adjacent comparisons in the smoothing estimate can use a small fixed fraction of the current rank for pair mergers. The projected part is just the angular mean of the label. This proves the independent marking of distinct positions.

Finally each finite mark $Z=z$ makes $E$ and $E+P$ first visits to $z$ in the respective maps. The [fixed-target clock theorem](CollatzDensityClocks.md) therefore suffices for tightness at the lower rank in §8, by summing over $z\le B$. The cost removed under a rank change of $v'$ is $v_bv'+O(1)$ in clock $b$, and the residual index contributes $p_j(s)+bj=(\rho+b)j+O(1)$. Thus the same $W_i$ is the limit for both centered clocks. This proves the marked version. In particular the probability that both land at the same site with unequal clock pairs has upper limit at most $\sum_z a_z(B)^2\le\eta_B$.

### Deterministic comparison

Use only pairs with two finite landings, losing probability at most $2\delta_B+o(1)$. The following assertions have constants depending on $B$ only.

* From any two landing sites in the same component there is a common future point within bounded additional times in the chosen maps. Choose a common odd point for each pair and take a finite maximum.
* If a meeting occurs at or after at least one of the two landings, both landing times in the chosen maps are within their respective deadlines plus a bounded allowance. For the other path before its landing, the shared point lies on the ordinary forward orbit of some $z\le B$. Since it subsequently enters $[1,B]$, the remaining time to that set is bounded. Indeed on each of those finitely many ordinary paths either there is a last visit or the path is eventually periodic with recurring visits. Starting from any point of the path with a future visit gives a uniform bound in either case. Shortcut motion reaches the same landing no later.
* If the meeting occurs before both landings, the two landing sites coincide. One can observe the meeting in shortcut time, adding at most one step at each side if necessary. Indeed an ordinary intermediate point $3u+1$ is even, and its half is a shortcut state on both paths. This adjustment reaches at most the landing itself. If the triples $(Z,E,P)$ agree, the two paths at this shortcut meeting have equal shortcut time and equal cumulative odd count. Subtract the identical suffix from the meeting state to the common first landing.

Call an equal-time shortcut meeting with equal counts **balanced**. It persists at all later shortcut times. By (16) the third case above forces a balanced meeting apart from a probability costing at most $\eta_B+o(1)$ for pairs with finite landings.

### Proof at interior widths

Write $q_i(u)$ for the count on path $i$ through $u$ shortcut steps. For each fixed $0<t<1$,
$$
                 q_i(\lfloor t x/d\rfloor)=t x/(2d)+o_{\Pr}(x)
$$
by the count marginal of [the parity window theorem](CollatzParityWindows.md), (1), with a short observed word, since each start has bounded density relative to the prefix through $3X$. Thus observing the state after $tx/d$ shortcut steps costs $v_b t x+o_{\Pr}(x)$ in map $F_b$. Also for fixed $B$ either path enters $[1,B]$ by this many shortcut steps only with probability $o(1)$ by the fixed-target clock theorem. As a result (13) still holds for a **balanced** meeting by $tx/d$. Indeed unequal charges at an early synchronous meeting force unequal entrance triples at a common site or avoidance. The discrepancy costs at most $2\delta_B+\eta_B+o(1)$, then send $B\to\infty$.

Suppose $r_*/x\to t_0<1$. The meeting cannot be at or after at least one landing except on the small avoidance event or with probability $o(1)$, by the bounded allowance and the clock law for the shorter deadline in normalized units. A balanced meeting at shortcut time $\lfloor t x/d\rfloor$ for $0<t<t_0$ meets both deadlines with probability loss $o(1)$. Conversely if $t_0<t<1$, a meeting before both landings implies a balanced meeting by this shortcut time, apart from a loss at most $2\delta_B+\eta_B+o(1)$. Indeed any later balanced meeting could not furnish the given intersection by the shorter deadline, by monotonicity of $u+b q_i(u)$ and the preceding concentration, even allowing the extra step. Thus squeezing from (13) proves (15), including at $t_0=0$ by the upper comparison alone.

Suppose now $r_*/x\to1$. Separate finite landings with identical triples from those with distinct triples. The former cost at most $c(\beta)+o(1)$. For the latter, the probability of an intersection is between
$$
 J_B D_\beta(\lambda_1,\lambda_2)+o(1)
   \quad\text{and}\quad
 J_B D_\beta(\lambda_1,\lambda_2)+\eta_B+o(1).
$$
Indeed requiring both arrivals early enough for the bounded extra wait in a common component gives the lower estimate. For the upper estimate allow the corresponding bounded overruns. They have negligible cost by continuity of the Gaussian marginals. A meeting before both landings off the triple diagonal accounts for at most $\eta_B+o(1)$. To recover $c(\beta)$ also as a lower bound for the diagonal part, take a balanced meeting at any fixed $0<t<1$ before the central time. With the exception of probability $2\delta_B+o(1)$, both paths land later, with identical triples, and the meeting fits both deadlines. Take $t\uparrow1$ and $B\to\infty$. This proves (15) at the interior widths.

### Endpoint widths

If $\beta_X\to1$, the two finite landings and their respective centered times have the independent limit, and the probability of a common finite site has upper limit $\le\eta_B$. To verify independence, for any fixed site and one of the centered time thresholds let $f_X$ be its indicator (with or without the time condition). Its prefix mean through any fixed positive multiple of $X$ tends to the same $p$ by the single-mark version of the law, applied to widths $X^\gamma$ for fixed $0<\gamma<1$. Here replacing an unshifted sample by its independent offset costs only $O(X^{\gamma-1})$. The variance of the averages of $f_X$ over these shorter windows with anchors through $3X$ is at most $c(\gamma)+o(1)$ by the two-mark version. In fact on the distinct-position branch one integrates the same bounded products as for two independent Brownian motions except for removing the merged part, whose mass is $c(\gamma)$. For the single indicator tested twice the removed part is nonnegative. By averaging shorter windows as in (10) and taking $\gamma\uparrow1$, the given width-$D$ averages converge to $p$ in mean square. This proves the independent limit by conditioning on the anchor. Now apply the bounded-allowance comparison to these arrivals. The only extra cases beyond common-component arrivals cost at most $2\delta_B+\eta_B+o(1)$. The same proof works for independent uniform starts through $X$, with no shorter-window step.

If $\beta_X\to0$ and $\liminf r_*/x>0$, a direct short fair pair comparison gives a balanced meeting well within both deadlines with probability tending to one. Otherwise take $R=r_*=o(x)$ on a subsequence, with $R\to\infty$. Write $a=\log_2 D=o(x)$ and assume $a/R\to\gamma\in[0,\infty]$. We claim that the probability of a balanced meeting within $\lfloor uR/d\rfloor$ shortcut steps tends to $c(\gamma/u)$ for any fixed $.8<u<1.2$, with $c(\infty)=0$.

For $\gamma=0$ this follows from the fair pair estimate. For $0<\gamma<\infty$, use a synthetic anchor octave of integer rank $x'=\lceil20(a+R)\rceil$. For each fixed offset pair the balanced test through $K=\lfloor uR/d\rfloor$ is periodic modulo $2^K$, since lifting changes the endpoints by the same amount when the counts agree. Thus the change in its mean from either original anchor sample is $O(2^K/X)$. On the synthetic octave, equality of endpoints at $K$ already forces equality of counts. Indeed unequal coefficients in the affine formula would give $n\le 2\cdot 3^K(D+1)$ after clearing denominators, whereas $n\ge2^{x'}$. Hence (13) on that octave proves the claim with the ratio of width rank to elapsed rank tending to $\gamma/u$. If $\gamma=\infty$, take $x'=\lceil20a\rceil$ instead and increase $K$ to $\lfloor a/(2d)\rfloor$. The same proof gives an upper limit zero by (13).

The first-landing triples coincide with probability at least $1-2\delta_B-o(1)$ for the original pair since the fair pair estimate gives a balanced meeting within $\lfloor x/4\rfloor$ shortcut steps before either landing except with probability $o(1)$. For $K=\lfloor uR/d\rfloor$ each path now has $q_i(K)=K/2+o_{\Pr}(R)$ by the ordinary binary period. At least one deadline is sublinear in $x$, so on finite landings only meetings before both need to be considered as above. The comparison with balanced meetings for $u<1$ and $u>1$ therefore squeezes the desired probability to $c(\gamma)$ as $B\to\infty$ and $u\to1$. Since $D_{\beta_X}$ is uniformly bounded by $1-c(\beta_X)$, (15) follows.

## 10. Finite lists and the two absolute phases

Here is a strengthening useful for general histogram statistics. Sample any fixed number of offsets independently in the same window, still with $0<\beta<1$. Use a corresponding finite list of standard Brownian motions run independently up to $\beta$ and then coalescing on meeting. Write $W_i$ for their time-one positions. Fix a finite list of cyclic components. In each choose an odd reference point on its cycle. On a listed component retain for each map the **absolute** phase, namely the first visit time to the reference point modulo that map's period. Also retain the two centered arrival times to the reference point with the constants in §9. On other components retain just the cemetery mark.

These data have the following joint limit. Independently at each distinct $W_i$, draw a listed component with its natural probability, otherwise the cemetery. On a listed component the two absolute phases are independent uniform residues in their respective periods. Both centered times take the value $W_i$. The exact equality partition of the pairs of unscaled times on a common listed component is given in the limit by equality of the $W_i$. One may use first entrance to the two cycles in place of the two reference visit times, keeping the reference phases as stated. The landing law with triples $(Z,E,P)$ of §9 likewise holds for any fixed number of samples.

For the proof write the two phases as $(a_0,a_1)$ in a product of two finite cyclic groups. In the basis of phases let $U_0$ add $(1,1)$ and $U_1$ add $(0,1)$, fixing the cemetery coordinate. Then
$$
              L(n)=U_0^k U_1^{q(k)}L(T^k n)
$$
for the resulting vector label, where $q(k)$ counts odd departures in $k$ steps. This holds even on a cycle by the choice of an odd target. In (5) use
$$
 W_bG(s)=U_0^{\lfloor s+b\rfloor}G(\{s+b\}),
                    \qquad V=U_1 W_\rho .
$$
Every fixed vector is fixed by $W_{r\rho}$ for a common order $r$ of $U_1$. Its extension to the line also has the integer period given by an order of $U_0$, so it is constant by irrationality. It is fixed by both $U_0,U_1$ and hence assigns equal weights to all phase pairs of a given component.

The proof of (5) is unchanged with the following substitutions. The smoothing comparison (6) uses $U_0^k U_1^p$ inside the expectation. The row comparison preserves the extra count through its transfer steps by retaining that count as in the parity window proof. The unitaries for each $p$ commute with both the rotation and its fixed-space projection, as needed for Jensen. The crossing masks use $U_0^{s_l} U_1^l$ in the coefficients and $V^j$ inserts the corresponding two factors. The comparisons are valid by the balanced charge accounting of §9. This proves the long-rotation estimate with the uniform phase pairs.

Use the finite-list iteration of [the rotation profile, §§3–5](CollatzRotationProfile.md) as in §3. The bound on each pair error and on each bin-averaging error is unchanged for a fixed finite list. The endpoint test in a fixed bin is an arbitrary bounded function of the lower states and the restored costs, and the additional angular wraps have boundedly many boundaries. As in §8 all clock comparisons occur before reaching the finite cycles. Keep the common shift of the phases explicitly at each descent. A rank decrease $v'$ with common index $J'$ removed gives a common factor
$$
            U_0^{v'+p_{J'}(s)}U_1^{J'}
$$
before translating the angle, including at the initial reduction with $v'=v_0$. At each fixed number of descents all common factors together depend only on the angle through a bounded number of pieces. Temporary index shifts used in sorting are restored, so these factors do not depend on the Brownian positions. Thus the same binning argument works including the absolute phases.

At the last rank split by the equality partition of the Brownian particles. On each part, the distinct positions have a joint subprobability density. Indeed coalescence can be constructed by retaining one of the original independent paths at each collision, so the law is bounded by a finite sum of Gaussian laws of surviving sublists. These densities converge in $L^1$ as the Brownian time tends to one. For instance, first stop testing the partition slightly before one and run the surviving paths independently from there. The discarded probability tends to zero by continuity of the pair meeting distributions at time one, and for each fixed earlier stopping time the Gaussian convolutions converge in $L^1$. Approximate each terminal subdensity by rectangles in the distinct positions, including when there is only one position. Apply the vector rotation estimate to **one factor per distinct position**, with coincident indices repeating its mark. Each rectangle average converges in the successive limits to the constant product of the projected laws, first in the angular integral by boundedness and $L^2$ convergence of the individual averages. The common factors above merely permute the coordinates and fix the projected laws. This proves the absolute marking assertion. The two arrival times have the centered limits by §9 and preserve exact ties on each survivor. For first entrances, the difference from the reference visit is bounded and determined by the finite terminal segment after entrance. The same exact comparisons preserve the first entrance times themselves, since the mergers precede entrance. This proves all claims.
