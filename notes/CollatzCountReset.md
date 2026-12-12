# A conditional count law for arbitrary translated starts

We use [Rotation profile](CollatzRotationProfile.md), RP, and the [fair pair bound](CollatzFairPairProof.md), FP. The shortcut map $T$ sends even integers to their halves and odd integers $n$ to $(3n+1)/2$. Finite parity words depend only on the corresponding low binary digits. We may therefore work on signed integers or on a Haar uniform binary integer, meaning an infinite list of independent fair bits. Put $\alpha=\log_2 3$, $d=1-\alpha/2$.

## 1. Statement

Suppose $x\to\infty$, $v/x\to\tau>0$, $T_*=\lfloor v/d\rfloor$ and $L\asymp 2^{v-(\log x)^2}$. Choose $U$ uniformly on any real interval of length at least $2^{T_*+cx}$ for fixed $c>0$. Independently take one uniform real $z$ on $[0,L]$. For a fixed number $m$ of sites let
$$
  X_i=\left\lfloor 3^{j_i}2^{-p_i}(U+z+D_i)\right\rfloor ,
  \qquad 1\le i\le m ,
$$
where $D_i$ are arbitrary deterministic real shifts, $j_i,p_i$ are nonnegative integers with $j_i=O(\sqrt x)$ and $p_i=\alpha j_i+O(1)$. Write $q_i(t)$ for the number of odd inputs through $t$ steps from $X_i$, and
$$
          Y_i=\frac{j_i}{\sqrt x}
                   +\frac{q_i(T_*)-T_*/2}{d\sqrt x}.
$$

**Empirical count law.** For any bounded Lipschitz function $\theta$ on $\mathbb R^m$,
$$
      \mathbb E_U\big|\mathbb E_z\theta(Y)
                              -\mathbb E_{U,z}\theta(Y)\big|^2\to0.    \tag{1}
$$
The same holds for indicators of rectangles. All these conclusions are uniform under the stated bounds with fixed constants, including for tests with uniform supremum and Lipschitz bounds and for varying rectangles. In particular the averaging over $z$ removes the dependence on $U$ even if the joint law of $Y$ changes with the deterministic translations.

**Heat comparison.** For any $[0,1]$-valued smooth $\psi$ with bounded derivatives through order four,
$$
       \mathbb E_{U,z}\prod_i\psi(Y_i)
        \ \ge\ \prod_i\mathbb E\,\psi(j_i/\sqrt x+Z)-o(1),
         \qquad Z\sim N\big(0,\tau/(4d^3)\big).                       \tag{2}
$$
The two sides agree up to $o(1)$ when $m=1$. The comparison extends to any $[0,1]$-valued step function with finitely many jumps. The same test is required at every site.

At a small charge gap two sites may stay together for a long time, in a manner depending on $D_i-D_j$. We do not classify these intervals. To prove (1) we approximate conditional terminal expectations by deterministic functions of just the present charges and time, with a uniform spatial Lipschitz bound. Then orthogonality of the count martingales **between copies** passes to these conditional expectations. Section 5 proves (2) separately.

## 2. Estimates at a common date

### 2.1. Expected gaps

Consider a pair starting from $W,3^kW+a$ at odd charges $0,k$, with $W$ a Haar uniform binary integer, $k\ge0$, $a\in\mathbb Z$. Let $G_t$ be the absolute difference of the two charges after $t$ more steps. Both estimates below hold uniformly in $t$.
$$
 \begin{array}{ll}
   \mathbb E G_t\ll 1, & k=1,\quad |a|\le 3,\\
   \mathbb E G_t\ll \sqrt{1+\log(1+|a|)}, & k=0 .
 \end{array}                                                         \tag{3}
$$
Indeed in FP §§1–2 the gap has zero drift away from zero. At zero its drift is at most one before absorption and zero thereafter. Thus its expectation is at most $k$ plus the expected number of nonabsorbed visits to zero, giving the bound $k+C(1+\sqrt{|a|/3^k})$ by FP (2). This proves the first assertion. For the second, after $b=\lceil C'(1+\log(1+|a|))\rceil$ steps the square-root moment of the normalized offset is bounded for sufficiently large $C'$, by the contraction in FP §3. The expected gap through this time is at most $\sqrt b$ by the squared-gap estimate there. Restart the preceding bound at $b$ if $t>b$ to prove (3).

### 2.2. Common dates

Use either one copy or two from independent $z,z'$ at a common $U$. Discard incomplete periods at the interval ends, including partial unit cells, so $\lfloor U\rfloor$ is uniform over consecutive integers in a multiple of $2^{T_*+p_*}$, where $p_*=\max_i p_i$. This changes the sampling law by $o(1)$ in total variation and does not use the shifts. Reveal the auxiliary shifts $z,z'$ and the fractional part of $U$, then the low bits of $\lfloor U\rfloor$ one at a time.

As in RP §2, at common date $t\ge p_*$ the charge and normalized position are
$$
       K_i(t)=j_i+q_i(t-p_i),\qquad
       B_i(t)=\frac{K_i(t)-t/2}{d\sqrt x}.
$$
The state is affine on the unrevealed bits with odd multiplier $3^{K_i(t)}$, so the next parity sign $S_i(t)$ is conditionally fair and the normalized position is a martingale with increments $S_i(t)/(2d\sqrt x)$. Products of any two such signs at the same date are predictable. In one copy the additional $D_i$ do not affect this argument and with two copies it holds in their joint filtration. Each individual trajectory has fair independent parity up to its full horizon. Thus
$$
      B_i(p_*)=j_i/\sqrt x+o_{L^2}(1),\qquad
      B_i(T_*)=Y_i+o_{L^2}(1),                                     \tag{4}
$$
since the two time mismatches use only $O(\sqrt x)$ centered increments and $j_i-p_i/2=dj_i+O(1)$.

For $p_*\le t\le T_*$ let $M_t$ be the conditional expectation of $\theta(B(T_*))$ in this filtration. Write $M_t'$ for the same construction on the second copy. Either is a martingale even in the joint filtration. We use $B,B'$ for the vectors in the two copies.

## 3. Conditional expectations as functions of charges

### 3.1. The deterministic functions

For integer $t\in[p_*,T_*]$, let $K=(K_i)$ be any nonnegative integer vector and let $w_i=(K_i-t/2)/(d\sqrt x)$. Define $F_x(t,w)$ by starting a system at charges $K_i$ and states
$$
             3^{K_i}V+\lfloor3^{K_i}2^{-t}D_i\rfloor ,              \tag{5}
$$

using one common Haar uniform binary integer $V$. Run $T_*-t$ steps, subtract $T_*/2$ from each resulting charge and divide by $d\sqrt x$. Apply $\theta$ and take the expectation. The translations in (5) are deterministic. The auxiliary shift and the sampled fractional part are absent.

At fixed $t$, raising one $K_i$ by one changes the corresponding state from $W$ to $3W+a$ where $a\in\{0,1,2\}$. The marginal $W$ is Haar uniform. By (3) the expected change in the final charge in absolute value is $O(1)$ under this coupling. Telescoping one coordinate at a time proves
$$
            |F_x(t,w)-F_x(t,\widetilde w)|
                             \le C\|w-\widetilde w\|_1 .             \tag{6}
$$
The constant here depends just on the Lipschitz bound on $\theta$ and absolute constants. Extend to all real vectors by any extension preserving this bound and the uniform bound, for example the infimum of the values plus the right side, clipped to the original range bounds.

### 3.2. Removing the revealed digits

With probability $1-o(1)$, simultaneously in $t$,
$$
                  M_t=F_x(t,B(t))+o(1).                            \tag{7}
$$
The deterministic error estimates on this event are uniform and apply also to the second copy.

To prove this, write $R=\{U\}+(\lfloor U\rfloor\bmod 2^t)+z$, so $U+z=R+2^t V$ where the remaining binary digits of $V$ are fair through the needed horizon. Given the prefix through date $t$, the current state has the form
$$
    3^{K_i(t)}V+3^{K_i(t)}2^{-t}(R+D_i)+E_i.
$$
Except on an event of probability $o(1)$, at every date $|E_i|\le Cx^{10}$ and $\max_{i,j}|K_i-K_j|\le C\sqrt x\log x$.

Indeed the error is the affine intercept plus the original rounding error times the slope. The slope after $a$ steps has square-root moment $\chi^a$ with $\chi=(1/\sqrt2+\sqrt{3/2})/2<1$. The nonnegative intercept has bounded square-root moment by the same contraction and bounded additive term. Now use a union bound and the maximal inequality for centered binomial counts. The estimates used at any particular $t$ are prefix-measurable, without conditioning on later good behavior.

Put $k=\min_i K_i(t)$, and translate $V$ in (5) by the integer
$$
                  3^{-k}\lfloor3^k2^{-t}R\rfloor
$$
in the binary sense, using the inverse of the odd unit $3^k$ modulo all needed powers of two. This preserves its law on those residues. The resulting state in coordinate $i$ differs from the actual state by an ordinary integer of absolute value at most
$$
                   Cx^{10}+1+3^{K_i(t)-k}.
$$
Thus the second estimate of (3) gives a conditional expected total absolute charge discrepancy $O_m(\sqrt{1+\sqrt x\log x})=o(\sqrt x)$. The Lipschitz bound on the terminal test proves (7). In particular no distributional approximation for the **joint** future counts was needed.

### 3.3. Time regularity

For $t\le t'$ in the date range and any fixed compact set of vectors $w$,
$$
 |F_x(t,w)-F_x(t',w)|
        \le C\sqrt{(t'-t)/x}+o(1)                                   \tag{8}
$$
for admissible lattice states $w_i=(K_i-t/2)/(d\sqrt x)$ at time $t$. To see this, start from (5) and expose $t'-t$ low digits of $V$. At date $t'$ the charge vector is $K'$ and the normalized vector $w'$ has $\mathbb E\|w'-w\|_1\ll_m\sqrt{(t'-t)/x}$.

In the state expansion used for (7) the common term now uses $R=2^t(V\bmod 2^{t'-t})$ with denominator $2^{t'}$. The same slope and intercept bounds apply to the steps from (5), and the initial differences of charges are $O(\sqrt x)$. Repeating the translation and (3) gives
$$
               F_x(t,w)=\mathbb E F_x(t',w')+o(1).
$$
Apply (6) to prove (8). All error estimates are uniform for the indicated compact set.

Set $t_0=\lceil x^{3/4}\rceil$. At every $t\ge t_0$, each point of any fixed compact set lies within $O_m(x^{-1/2})$ of an admissible lattice point for large $x$. Hence (8) applies throughout the compact set by (6). In the time parameter $s=t/x$, linearly interpolate $F_x$ from $t_0$ to $T_*$, extending by constants at both ends onto a fixed interval $[0,S]$ with $S>\tau/d$. Along a subsequence the functions converge locally uniformly to a continuous $F(s,w)$, bounded and Lipschitz in $w$ uniformly in $s$. Indeed (6) and (8) give the required asymptotic equicontinuity, and the time and space meshes shrink. In the subsequent argument we only use this approximation from date $t_0$ onward.

## 4. The two copies

### 4.1. Orthogonal count martingales

The cross-copy signs satisfy, for every $i,j$,
$$
   \max_{t_0\le b\le T_*}\left|\sum_{t_0\le t<b}
                           S_i(t) S_j'(t)\right|=o_{\Pr}(x).         \tag{9}
$$

This is RP §2.2. The shifts $D_i,D_j$ change neither its atom bounds nor its crossing argument. Namely at fixed $U$ the two initial integers are independent, each with atoms $O(1/L)$ on an interval of $O(L)$ integers. At a specified first crossing date of depth $a\le\log_2 L-\lfloor x^{3/4}\rfloor-1$, any prescribed next word of length $\lfloor x^{3/4}\rfloor$ therefore has probability, including the crossing, at most $O(x2^{-\lfloor x^{3/4}\rfloor})$. The consecutive-block calculation of RP with crossings displaced by $O(\sqrt x\log x)$ and delays $O(\sqrt x)$ gives (9).

Interpolate the two copies $B,B'$ as for $F_x$ on $[0,S]$, freezing before $t_0$ and after $T_*$. Along further subsequences let $j_i/\sqrt x\to a_i$. Both initial vectors converge in $L^2$ to $a$ by the same estimate as (4). The processes are jointly tight with continuous limits by the single-coordinate functional central limit theorem. By (6)–(8), the interpolated martingales $M,M'$ converge jointly along any such convergent subsequence to
$$
                     F(s,B_s),\qquad F(s,B_s'),
$$
where $B,B'$ now denote the limiting vectors. Indeed the approximations hold at every mesh point with a simultaneous error vanishing in probability. The limit processes here and the count coordinates are martingales in the joint natural filtration. This follows by passing the martingale identities against bounded continuous tests of finitely many past evaluations, rounding dates down to mesh points first. The coordinates have uniformly bounded fourth moments and $M,M'$ are bounded, giving uniform integrability.

Each limiting count coordinate has bracket $\min(s,\tau/d)/(4d^2)$ by the same argument on the discrete squares minus their deterministic brackets. Each cross product $B_i B_j'$ is a martingale by (9), since the discrete cross bracket subtracted there is bounded and tends to zero in probability. Thus all cross-copy brackets vanish. Within either copy the matrix bracket is absolutely continuous with bounded predictable density by positive semidefiniteness of bracket increments and the diagonal bound. For example take left difference quotients, setting the density to zero where they fail to converge.

### 4.2. Orthogonality for the terminal tests

We use the usual continuous martingale tools listed in [Sources](../SOURCES.md). We give the argument for the limiting martingales $M_s=F(s,B_s)$ and $M_s'=F(s,B_s')$, since $F$ need not have continuous derivatives. On an extension of the space write
$$
                  dB_s=A_s\,dW_s,\qquad dB'_s=A'_s\,dW'_s
$$
where $A,A'$ are bounded predictable matrices and $(W,W')$ is a jointly standard Brownian motion in the enlarged filtration. This follows by taking the block diagonal square root $C=\operatorname{diag}(A,A')$ of the bracket density. If that root is singular, integrate its Moore–Penrose inverse $C^+$ against the combined vector and add the integral of $I-C^+C$ against an independent standard Brownian motion. The first integral exists because its bracket density is the range projection, and the sum has identity bracket density. Lévy's characterization gives the required Brownian motion, and multiplying back recovers the count martingale increments by zero bracket of the discrepancy.

Let $\Delta_\delta$ denote a forward increment of duration $\delta$. Approximate each $\Delta_\delta M_s$ by
$$
  F(s+\delta,B_s+A_s\Delta_\delta W_s)-F(s,B_s)
$$
and likewise for the second copy. For the first approximation the mean squared error integrated over $0\le s\le S-\delta$ is bounded by

$$
  C_1\int_0^{S-\delta}\int_s^{s+\delta}
                   \mathbb E\|A_u-A_s\|_{\rm HS}^2\,du\,ds=o(\delta)
$$
by the spatial Lipschitz estimate, Itô isometry and $L^2$ continuity of time translation. Conditional on the history at $s$ the two approximations are independent. Subtract their respective conditional means. This preserves zero conditional product expectation and can only improve each squared error since the true increments are conditionally centered. The true increments have integrated second moments $O(\delta)$ by martingale orthogonality and boundedness. Hence Cauchy–Schwarz gives
$$
   \frac1\delta\int_0^{S-\delta}
              \mathbb E[(\Delta_\delta M_s)(\Delta_\delta M_s')]\,ds
                                      \longrightarrow0 .
$$
But the integrand before division is $g(s+\delta)-g(s)$ with $g(s)=\mathbb E M_s M_s'$. Continuity yields $g(S)=g(0)$. Both initial values are deterministic. Thus the limiting terminal variables have zero covariance.

In the discrete experiment before taking limits the covariance of the terminal tests equals the variance over $U$ of their common conditional mean, by independence of the two shifts given $U$. The two terminal tests may use $Y$ instead by (4). This proves (1) by subsequences, as the period replacement has vanishing total variation error. Tests varying with $x$ with common bounds reduce to fixed tests by local uniform compactness and tightness. Rectangles follow by subsequences of endpoints and approximation using the continuous normal marginal limits. This argument does not identify or assume uniqueness of the within-copy joint count limit.

## 5. The sign of the heat comparison

We detail the within-copy estimate needed for (2). It does not require knowledge of the behavior on the diagonals. On dates $p_*\le t\le T_*$ use the same notation as in §2. For any pair write $K=K_j-K_i$ for their signed charge gap.

For fixed $\eta>0$ and any bounded Lipschitz function $G$ of $(t/x,B(t))$ vanishing when $|K(t)|\le\eta\sqrt x$, one has
$$
             x^{-1}\sum_{t=p_*}^{T_*-1}
                      G(t/x,B(t))S_i(t)S_j(t)=o_{\Pr}(1).           \tag{10}
$$
Uniform bounds on the Lipschitz constants suffice. We spell out the arithmetic adjustment to RP §2.1.

Fix $t\ge t_0$, order the pair with $k=K_j(t)-K_i(t)\ge\eta\sqrt x$, and let $F_i,F_j$ be the two affine intercepts after their respective $t-p_i,t-p_j$ steps. Let $H_i,H_j$ be their integer states then. As in §3.2 keep the prefix bounds on intercepts, slopes and gaps. At fixed counts,
$$
        a=H_j-3^k H_i
           =3^{K_j(t)}2^{-t}(D_j-D_i)
                   +F_j-3^k F_i+O(x^{10}).
$$
Indeed the linear terms in $U+z$ cancel. Both original floor errors have coefficients bounded by $Cx^{10}$ since $3^k$ times the slope of the first word differs from the second slope only by a bounded ratio of initial angular factors. Thus $a$ lies in an interval of length $O(x^{10}3^k)$ about an arbitrary fixed center. Prescribing $a$ restricts $F_i$ to an interval of width $O(x^{10}3^{-k})$.

Take $b=\lfloor x^{1/3}\rfloor$. The distinct intercept lattice of mesh $2^{-(t-p_i)}$ at fixed count in RP §2.1 and the fair marginal word give probability at most $x^{O(1)}3^{-k}$ for a given $a$ together with these counts and prefix bounds. Here $2^{t-p_i}\ge3^k\ge2^b$. Summing over $a$ in a prescribed residue class modulo $2^b$ costs at most $x^{O(1)}2^{-b}$ in probability. The next $b$ bits prescribe a uniform residue of $H_i$ by its odd stride. Consequently prescribing two next parity words of length $b$ costs at most $x^{O(1)}2^{-2b}$ jointly with these conditions. This holds for either ordering. Hoeffding's inequality and a union bound over counts, orders and dates show that with high probability each full block starting at such a gap has sign-product sum bounded in absolute value by $\sqrt b\log x$. Freeze the weight on consecutive blocks of length $b$, costing $O(b/\sqrt x)$ after normalization. The initial $t_0$ dates and one partial block are negligible. This proves (10), even with repeated returns to the diagonal.

At small gaps we need just
$$
    \mathbb E\sum_{t=p_*}^{T_*-1}
      {\bf1}_{\{|K(t)|\le2\eta\sqrt x,\ S_i(t)\ne S_j(t)\}}
                                   \ll \eta x+\sqrt x .             \tag{11}
$$
When the signs differ the gap moves by a conditionally fair unit step, and otherwise stays put. For every integer $r$, the conditional drift of $|K(t)-r|$ is the indicator of a move from $r$. Thus the expected number of moves from $r$ is bounded by $\mathbb E|K(T_*)-K(p_*)|\le\sqrt{T_*}$. Sum over the indicated range of $r$.

Finally let $\xi$ be standard normal, $s_*=T_*/x$ and put
$$
    H(s,w)=\mathbb E\psi(w+\sqrt{s_*-s}\,\xi/(2d)),\qquad
    G(s,w_1,\ldots,w_m)=\prod_i H(s,w_i).
$$
The backward heat equation $G_s+(8d^2)^{-1}\sum_i G_{ii}=0$ cancels the diagonal terms in a Taylor expansion on consecutive dates. Bounded derivatives through order four of $\psi$ suffice by the heat equation. Taking expectation gives
$$
 \mathbb E G(s_*,B(T_*))-\mathbb E G(p_*/x,B(p_*))
    =\frac1{4d^2x}\sum_{i<j}\sum_{t=p_*}^{T_*-1}
         \mathbb E\left[G_{ij}(t/x,B(t))S_i(t)S_j(t)\right]
          +O(x^{-1/2}).
$$
Insert a Lipschitz cutoff equal to zero for $|K|\le\eta\sqrt x$ and one for $|K|\ge2\eta\sqrt x$, a function of the rescaled gap. The cutoff terms vanish by (10) and boundedness. On the remaining support,
$$
      G_{ij}=H_w(s,B_i)H_w(s,B_j)\prod_{l\ne i,j}H(s,B_l)\ge-C\eta
$$
by the common test and $|B_i-B_j|\le2\eta/d$. Thus terms with sign product one cost $O(\eta)$ on the lower side, and (11) bounds those with sign product minus one by $O(\eta+x^{-1/2})$. Send $\eta$ to zero. Equation (4) now gives (2). Step functions follow by smoothing at the finitely many jumps and using the normal marginals. The argument is unaffected by adding a bounded common deterministic translation to all normalized positions, equivalent to translating the test.
