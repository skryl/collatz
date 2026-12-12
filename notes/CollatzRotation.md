# Finding convergent starts in almost every Collatz window

Let $C(n)=n/2$ for even $n$ and $C(n)=3n+1$ for odd $n$. Write $\tau(n)$ for the first visit to 1, with value $\infty$ if there is none. The shortcut $T_0$ halves $3n+1$ immediately on the odd branch. All logarithms without subscripts are natural.

## Result and scope

Let $M_X(D)$ be the fraction of integer anchors $1\le n\le X$ for which $\tau(n+i)=\infty$ for every $0\le i<D$. The right end may exceed $X$. We give a paper proof of the following estimate.

**Theorem 1.** For any integer widths $D=D(X)$,
$$
     \frac{\log D}{\sqrt{\log X}}\longrightarrow\infty
                  \quad\Longrightarrow\quad M_X(D)\longrightarrow0.
$$
In particular the width $D=\lfloor X^\lambda\rfloor$ works for every fixed $\lambda>0$. More quantitatively, with an absolute implied constant, for fixed $A\ge1$,
$$
     \limsup_{X\to\infty}
       M_X\!\left(\left\lfloor e^{A\sqrt{\log X}}\right\rfloor\right)
                       \ll 1/A.                                        \tag{1}
$$

At present (1) leaves a gap. The [coverage criterion](CollatzUniformCoverage.md) needs a zero upper limit along some sequence for **one fixed** $A$. The argument here lets $A$ grow. In particular the bound is consistent with a positive missed fraction at each fixed $A$, decreasing to zero as $A$ grows. We do not get the power saving required by the alternative criterion at a fixed polynomial width.

The input specific to reaching 1 is positive lower density of its basin. See [Mazur](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf) and the [Lean implementation of the endpoint theorem](https://github.com/AxiomMath/CollatzPositiveDensity/blob/c2e1f71e5ac8f54292d633cda70d23853c4e2c42/CollatzPosDens/Main/EndpointNotThreeDvd.lean). The rest of the argument uses the [fair pair estimates](CollatzFairPairProof.md), the elementary part of [the progression theorem, §6](CollatzProgressions.md), and the [lag estimate](CollatzRotationOverlap.md) and [four-path calculation](CollatzFourPaths.md) proved with this note. It requires no quantitative irrationality estimate or modular routing theorem.

## 1. The rotation estimate

Put $\alpha=\log_2 3$, $d=1-\alpha/2$, $Y=2^x$ with $x$ real. On the circle with normalized Lebesgue measure put
$$
 g_x(s)=f(\lfloor 2^{x+\{s\}}\rfloor),\qquad
 R_Jg(s)=\frac1J\sum_{j=0}^{J-1}g(s+j\alpha).
$$
Allow either of two families of labels $f$ on positive integers.

* $0\le f\le1$ with $f(T_0(n))=f(n)$ for every $n$.
* $f(n)=F(\tau(n))$, for an arbitrary function $F:\mathbb N_0\cup\{\infty\}\to[0,1]$.

Write $E(x,J)=\sup_f\|R_Jg_x-\int g_x\|_2^2$ over these labels. In a clock test $F$, addition to $\infty$ leaves it unchanged.

**Theorem 2.** For all sufficiently large $U$, uniformly for $x\ge 2U$ and integers $J\ge\sqrt{x}$,
$$
       E(x,J)\ll U^{-1/400}+\frac{\sqrt x}{J}
                  +\sup_{U/2\le y\le U}E(y,J).                         \tag{2}
$$
Consequently $E(x,J)\to0$ whenever $x\to\infty$ and $J/\sqrt x\to\infty$. For fixed $U$ the last term in (2) vanishes as $J\to\infty$. Indeed each function on this compact range has at most $2^{U+1}+2$ constant pieces with values in $[0,1]$. The discrepancy on intervals for the irrational rotation tends to zero uniformly in the starting phase. This follows from the geometric sum for each nonzero integer frequency and approximation of intervals, or from equidistribution and a fixed fine grid of endpoints. Irrationality follows from unique factorization. Take $x\to\infty$ before letting $U$ grow.

The proof compares two kinds of averaging. Smoothing over a small interval in angle makes it possible to descend to a smaller octave. To bound the error of this smoothing after the rotation average, we estimate correlations at two angles separated by $j\alpha$. Nearby shifts can remain highly correlated. At greater distances the odd counts in two closely spaced samples around each angle obey a joint normal approximation. It controls the change in correlation even though the labels at the ends of the paths are unknown.

## 2. Descending to smaller octaves

Use $r=x/1000$, $W=2^r$, $w=W/Y$, and set
$$
           Ag(s)=\frac1w\int_0^w g(s+t)\,dt.
$$
For $k=\lfloor r/100\rfloor$, $p$ binomial with $k$ fair trials and $y=x-k+\alpha p$, use the same angular width $w$ at $x$ and $y$. For invariant $f$ put $f_p=f$. For a clock test put $f_p(n)=F(k+p+\tau(n))$. With the label indicated by a second subscript when it changes,
$$
        \left\|Ag_x-\mathbb E_p Ag_{y,f_p}\right\|_1
                            \ll r^{-1/4}\log r.                          \tag{3}
$$

Except on a wraparound region of measure at most $w$, change variable to $u=2^{x+s+t}$. The weight is proportional to $1/u$, which may be replaced by the uniform probability on an interval $I$ of length $\asymp W$ at cost $O(w)$. Thus one averages $f(\lfloor u\rfloor)$ over $I$. Split the integers by their $2^k$ residues. Each class has $L=|I|/2^k+O(1)$ members, and its $k$-step shortcut image is a progression with step $3^p$, where $p$ counts odd inputs. Each word occurs once by binary lifting. The image lies in $3^p 2^{-k}I+[-3^p,2\cdot3^p]$ by the affine intercept bound. All these starting values exceed $2^k$, so the first $k$ steps cost exactly $k+p$ ordinary steps before any possible first visit.

For every class $p\le k<0.02\log_2 L$. [Theorem 2 of the progression note](CollatzProgressions.md) replaces the progression mean of $f_p$ by the consecutive mean through its full length with error $O(r^{-1/4}\log r)$. This uses its total variation version for clocks. The new interval differs from $3^p 2^{-k}I$ by $O(3^p)$ at its ends, a relative $O(1/L)$. Boundary rounding and replacing the class weights by $2^{-k}$ cost $O(2^k/W)$ in total. Reinstating logarithmic weights proves (3).

Centering and $R_J$ are commuting contractions in $L^2$. By (3), boundedness and Jensen's inequality,
$$
     \left\|R_J Ag_x-\int g_x\right\|_2^2
         \le \mathbb E_p E(x-k+\alpha p,J)+O(r^{-1/4}\log r).            \tag{4}
$$
Here the error in a squared norm is bounded by twice the $L^1$ error between the centered bounded functions. Outside a binomial tail $O(e^{-c r})$, $y$ lies between $x-2r$ and $x-c_0r$ for an absolute $c_0>0$.

## 3. The error of angular smoothing

Write $D_0=I-A^*A$, a positive semidefinite translation-invariant contraction. Put
$$
             C_j=\int g_x(s)\,D_0g_x(s+j\alpha)\,ds .
$$
For all integer lags $1\le j\le 2x^{0.55}$ we will prove
$$
             |C_j|\ll x^{-1/400}+\exp(-c j^2/x).                        \tag{5}
$$
For $j<10\sqrt r$ the trivial bound suffices. The sum of the exponential terms over positive lags is $O(\sqrt x)$.

The squared norm lost in (4) is $\langle R_Jg_x,D_0R_Jg_x\rangle$, the triangular average of $C_j$ over $|j|<J$, with $C_{-j}=C_j$. For $J\le2x^{0.55}$ use (5) directly. For larger $J$, partition the rotation indices into consecutive pieces of integer length between $\lfloor x^{0.55}\rfloor$ and $2x^{0.55}$. Convexity of the quadratic form and translation invariance reduce the upper bound to these lengths. Since $\sqrt x/x^{0.55}\le x^{-1/400}$, this gives
$$
   E(x,J)\le\sup_{x-2r\le y\le x-c_0r} E(y,J)
                  +O\left(x^{-1/400}+\frac{\sqrt x}{J}\right).
$$
There are at most an absolute constant number of steps in any dyadic range of $x$. Summing the two geometric error bounds until the parameter first falls below $U$ gives (2), since the terminal value is at least $U/2$.

## 4. Representing the labels by periodic masks

Take $v=3r$, $P=2^{\lceil20r\rceil}$ and $H=2^{3r-(\log_2r)^2}$. First allow an arbitrary parameter $1\le M\le x^{1/400}$. We will choose $M$ separately for each lag. For a positive integer $n$, let $q_s$ count odd inputs in its first $s$ shortcut steps and stop at the first $s$ with $s-\alpha q_s\ge v$. The crossing step increases the depth by one. Thus at a stop with $q=q_s$,
$$
      s=s_q=\lceil v+\alpha q\rceil,\qquad
      \lambda_q=3^q2^{-s_q}\in(2^{-v-1},2^{-v}].
$$
The intercept in $T_0^{s_q}(n)=\lambda_q n+F_{s_q}$ lies between 0 and $s_q/2$ by the record property. Except on proportion $O(M^{-2})$ of residues modulo $P$, the stop occurs by $20r$ and
$$
                         |q-v/(2d)|\le C\sqrt{x\log(2M)} .
$$
Indeed the maximal deviation of the centered count through $\lceil20r\rceil$ steps exceeds $C_1\sqrt{x\log(2M)}$ with probability $O((2M)^{-c C_1^2})$ by the exponential maximal inequality for a fair walk, as in the [lag estimate](CollatzRotationOverlap.md). On the remaining paths the depth is $ds+O(C_1\sqrt{x\log(2M)})$ throughout. Since $20d>3$ the crossing occurs, and this gives the claimed count range for sufficiently large absolute $C$.

Split the central count range into consecutive bins of size $\lfloor\sqrt{x}/M\rfloor$, the last possibly shorter. Write $b_i$ for the largest count in bin $i$. The number of bins is $K\ll M\sqrt{\log(2M)}$. The masks $m_i(u)$ indicate a stop of $\lfloor u\rfloor$ by $20r$ with count in bin $i$. They are disjoint, constant on unit cells and periodic of period $P$, extended to the real line by periodicity. Define
$$
 B_l(u)=
 \begin{cases}
 f(\lfloor\lambda_l u\rfloor)&\text{for an invariant label},\\
 F(s_l+l+\tau(\lfloor\lambda_l u\rfloor))&\text{for a clock test}.
 \end{cases}
$$
Uniformly on the range $Y/4\le u\le8Y$, with $L^1$ error measured using $du/Y$, we have
$$
             f(\lfloor u\rfloor)=\sum_{i=1}^K m_i(u) B_{b_i}(u)
                                      +O_{L^1}(M^{-1}).                 \tag{6}
$$

For the proof, condition on a stopped binary prefix of length $s=s_q$ and fix the fractional part of $u$. The state $T_0^s(\lfloor u\rfloor)$ and $\lfloor\lambda_q u\rfloor$ differ by an integer of size $O(r)$ fixed on this prefix. Both vary with step $3^q$ as the remaining integer parameter varies consecutively over $\gg Y/P$ values. Using $\lfloor x/2\rfloor$ fair bits, the [pair bound (4)](CollatzFairPairProof.md) gives a balanced merger except with probability $O(\sqrt{(\log x)/x})$, including the exponentially small error from incomplete periods. This gives $B_q(u)$ on the successful comparisons. All compared paths stay above 1 until the comparison ends, since the total binary time used is at most $20r+x/2+O(1)$ and the inputs after contraction are at least $2^{x-v-O(1)}$.

For $q\le l<b_i$, compare $B_l$ and $B_{l+1}$. Reveal additional bits through $s_{l+1}$, which is at most $(3/d+o(1))r<20r$ throughout the count range. Put $a=s_{l+1}-s_l\in\{1,2\}$. The first input $\lfloor\lambda_l u\rfloor$ varies with step $2^a3^l$ and the second with step $3^{l+1}$. Apply $a$ shortcut steps to the first, with odd count $h\le a$ fixed by the revealed bits. This state has step $3^{l+h}$ and equals $3^h 2^{-a}\lambda_l u+O(1)$. The second is $3\cdot2^{-a}\lambda_l u+O(1)$. After ordering, the state with higher exponent is $3^{|h-1|}$ times the other plus a bounded integer fixed by the prefix. The lower state has odd step. [Pair bound (3)](CollatzFairPairProof.md) gives disagreement probability $O(1/\sqrt x)$.

For clock tests the elapsed ordinary times before this last pair comparison are $s_{l+1}+l+h$ and $s_{l+1}+l+1$. Their difference equals the difference in charged odd counts. Thus the balanced merger makes the shifted first-visit times agree exactly, even in the case of infinite times. Each comparison is conditional on the actual stopped prefix and then averaged over its continuations. There is no factor for the number of possible stopped counts. Summing over at most $\sqrt x/M$ adjacent comparisons and then averaging proves (6).

For shifts of $u$ by $O(H)$ the coefficients $B_{b_i}$ may be frozen at the unshifted point at integrated cost $O(K(H2^{-v}+2^v/Y))$. One need only exclude points near boundaries of the $K$ partitions into cells of length $1/\lambda_{b_i}$. This error is smaller than every fixed inverse power of $x$.

## 5. Correlations at two angles

Fix $10\sqrt r\le j\le2x^{0.55}$. In $C_j$ put $u=2^{x+s}$ with $0\le s<1$. Split the octave into at most two intervals on which $2^{x+\{s+j\alpha\}}=\beta u$, with $\beta=3^j2^{-p}\in[1/2,2]$ and $p=\lfloor j\alpha\rfloor$ or $\lceil j\alpha\rceil$. For independent uniform $t,t'\in[0,w]$, away from a wraparound set of measure $O(w)$ the integrand against $du/(u\log 2)$ is
$$
      f(\lfloor u\rfloor)\left(f(\lfloor\beta u\rfloor)-
           \mathbb E_{t,t'}f(\lfloor\beta u 2^{t-t'}\rfloor)\right).
$$
Subdivide into pieces $I$ of length $L=Y^{1/2}$, omitting remainders of total relative size $O(L/Y)$. In the integral first average the displayed expression translated from $u$ to $u+z$, $0\le z\le H$. This changes the total by $O(H/L)$ by translating the weight and the piece boundaries. For $u_0$ the left endpoint of a piece, put
$$
                a=\beta u_0(2^{t-t'}-1),\qquad \sigma=\operatorname{law}(a).
$$
Replace $\beta(u+z)2^{t-t'}$ by $\beta(u+z)+a$. The displacement is $O(Lw)$, costing $O(Lw+1/L)$ on average by counting unit-cell boundaries for each $z,t,t'$.

Apply (6) to the three arguments and freeze the coefficients at $u$ or $\beta u$. For fixed $z,t,t'$ the modified affine maps on these pieces have bounded multiplicity, since $W=o(L)$, and derivatives bounded away from zero. Thus the integrated errors in (6) cost $O(M^{-1})$ in total. All displacements in the frozen coefficients are $O(H)$.

Expand the resulting product. Each term contains a coefficient $B_{b_i}(u)B_{b_l}(\beta u)$ bounded by one, times
$$
    Q_{i,l}(u)=\frac1H\int_0^H m_i(u+z)
      \left(m_l(\beta(u+z))-\int m_l(\beta(u+z)+a)\,d\sigma(a)\right)\,dz.
$$
The [four-path estimate (3)](CollatzFourPaths.md) proves that for an absolute $c_1>0$,
$$
      \frac1L\int_I |Q_{i,l}(u)|^2\,du
                   \ll \big(r^{-1/5}+\exp(-c_1 j^2/r)\big)^{1/4}.         \tag{7}
$$
Here the shift distribution may depend on $I$. The proof expands the square with independent translations $z,z'$. For the four masks the product of the limiting normal probabilities is unchanged by the two additive shifts, so it cancels in the difference. The difficult cross correlations come from a single source $u$ supplying binary digits to two angles. The [overlap argument](CollatzRotationOverlap.md) counts the possible intercepts of the first trajectory at fixed odd count, bounding the number of times those shared digits can force correlated signs.

Taking absolute values **after** integration in $z$, using Cauchy's inequality in $u$ and summing the pieces gives
$$
      |C_j|\ll M^{-1}
             +K^2\left(x^{-1/40}+\exp(-c_2 j^2/r)\right)
$$
for some $c_2>0$. This step requires no independence of the coefficients and masks. Take
$$
                   M=\min\left(x^{1/400},\exp(c_2j^2/(8r))\right).
$$
Both terms in parentheses are $O(M^{-8})$, and $K^2\ll M^2\log(2M)$. This proves (5), hence Theorem 2.

## 6. Lifting from a smaller octave to a witness

For the convergence indicator the proportion of ones in $[Y,2Y)$ is bounded below for large $Y$. Indeed the integers with label one in $[cY,Y)$ have cardinality $\gg Y$ for sufficiently small fixed $c>0$ by positive lower density. Double each until it lies in $[Y,2Y)$, preserving the label with bounded multiplicity. Consequently $\int g_x\ge h_0>0$ uniformly for large $x$. By Chebyshev's inequality, except on a phase set of measure $O(E(x,J))$, at least $h_0J/2$ of the rotations give a one. We can require at least one of these indices to have ones at both offsets $+3,+4$ from the rounded value. The average proportion of indices with a disagreement at either offset is $O(x^{-1/2})$ by the pair estimate and translation invariance of Lebesgue measure. Markov's inequality bounds the additional exceptional measure by $O(x^{-1/2})$.

Work on an octave of real anchors $Z\le n<2Z$. Write $V=\log_2 Z$, $J=\lfloor\log_2 D/24\rfloor$, $x=V-12J$, and $Y=2^x$. We use $D=\lfloor e^{A\sqrt{\log X}}\rfloor$ for fixed large $A$ and $Z$ comparable to $X$. Thus $x\sim V$ and $J/\sqrt x$ tends to a positive constant times $A$. The phase $s=\log_2(n/Y)$ ranges over one turn with inverse derivative $O(Z)$. Except on a set of length $O(Z(E(x,J)+x^{-1/2}))$, some $0\le j<J$ gives
$$
        y=Y2^{\{s+j\alpha\}}=n3^j 2^{-b},\qquad
        b=\lfloor s+j\alpha\rfloor ,
$$
with both $\lfloor y\rfloor+3$ and $\lfloor y\rfloor+4$ convergent. Pick one, $u$, not divisible by three.

Perform $j$ inverse moves $u\mapsto (2^e u-1)/3$, each with $3\le e\le8$ selected to leave an integer not divisible by three. This is always possible since 2 generates the units modulo nine. Each move gives a positive odd predecessor which reaches the previous value. It is permissible for the original $u$ to be even. For exponent sum $S$ and partial sums $S_i$ the final integer is $2^S3^{-j}(u-\xi)$ with
$$
                  0\le\xi=\sum_{i=1}^j3^{i-1}2^{-S_i}\le1/5.
$$
Double another $b-S\ge0$ times since $b\ge12J$. This gives a convergent integer $m$ with
$$
              0<m-n=n\left(\frac{u-\xi}{y}-1\right)
                       \ll Z/Y=2^{12J}\le\sqrt D .
$$
Apart from at most two boundary anchors per octave, passing from real to integer anchors costs one unit in the width, by using any good point in $[n,n+1)$. In particular each missed integer window accounts for a full unit of exceptional real anchors when $X$ is large.

Apply (2) with $U$ fixed, then let $U$ grow. The upper limit of the missed fraction is $O(1/A)$ on each fixed dyadic octave below $X$, with a common implied constant. Sum over finitely many octaves and then let their number tend to infinity, bounding the remaining initial segment by its length. This proves (1) for large $A$. Bounded $A\ge1$ can be absorbed into the constant. For any widths with $\log D/\sqrt{\log X}\to\infty$, compare from below with each fixed-$A$ width, take the upper limit, and finally let $A\to\infty$. This proves Theorem 1.

## 7. What remains open

The proof also finds witnesses for any other invariant indicator with positive lower density, with constants depending on that density. It does not distinguish convergence to 1 from a hypothetical second invariant component. If a positive integer fails, then in addition to (1) the [progression argument](CollatzProgressions.md) gives a strictly positive lower bound for every fixed $A$. The remaining problem is to force a zero limit at one fixed $A$, or to exploit a property specific to the component containing 1. The [first-visit application](CollatzRotationClock.md) uses the clock part of Theorem 2 and additional inputs to locate the earliest arrivals.
