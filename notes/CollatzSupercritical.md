# Actual Collatz misses just beyond the critical scale

Write $T(n)=n/2$ on the even integers and $(3n+1)/2$ on the odd integers. Let $f$ be a binary $T$-invariant label of natural mean $h$, and let $M_X(D)$ be the proportion of integer starts $1\le n\le X$ with $f(n+i)=0$ for $0\le i<D$. Use the notation
$$
 x=\log_2 X,\qquad a=\log_2D,\qquad A=a/\sqrt x,
 \qquad \alpha=\log_2 3,\quad d=1-\alpha/2 .
$$
Other logs are natural. We use the following earlier results and their proofs.

* [Critical rotation profile](CollatzRotationProfile.md), abbreviated RP. Its $Q_h(K)$ is the all-zero probability on a compact set $K$ of initial positions for coalescing Brownian motions of variance rate $1/(4d^3)$ run to time one, colored independently on the surviving classes with success probability $h$. Equivalently use the infimum of the finite-subset probabilities as in the [conditional critical sets note](CollatzCriticalSets.md), abbreviated CS. On an interval of length $B$ this is $\Psi_h(B)$. For $0<h<1$, $-\log\Psi_h(B)\sim\rho_h B$ for a positive finite $\rho_h$.
* The [early count range theorem](CollatzEarlyRange.md), abbreviated ER. Its constants are $\kappa$, the Haar-optimal cost per inverse odd step, and $\Gamma_0=d/(\kappa-\alpha)\ge1$.
* [Rotation averages](CollatzRotation.md), Theorem 2, and [density and clocks](CollatzDensityClocks.md), Theorem 1, along with the [fair pair estimates](CollatzFairPairProof.md).

## 1. Results

Suppose $0<h<1$. There is $c_h>0$ such that in the simultaneous limit
$$
         A\to\infty,\qquad A\le c_h\log\log x
$$
we have
$$
           -\log M_X(D)\sim\frac{\rho_h}{\kappa-\alpha} A.           \tag{1}
$$
In particular the fixed-$A$ exponential rate persists for every $A\to\infty$ with $A=o(\log\log x)$, with $x$ already the binary logarithm of $X$. This compares actual misses with the quadratic-in-$A$ exponent of the sufficient event of complete balanced fusion. No effective speed in the convergence defining $\kappa$ is needed.

The [angular concentration argument](CollatzAngularConcentration.md), [finer grid](CollatzAngularLayers.md) and [conditional variance estimate](CollatzAngularVariance.md) extend (1) through $A\le(\log x)^\zeta$ for every fixed $0<\zeta<1/14$. The [gap bounds](CollatzNegativeGaps.md) also hold at fixed $A$.

A second conclusion concerns joint trials. Fix finitely many anchors $3^{p_l}n+b_l$, where $p_l$ are nonnegative integers, $p_l/\sqrt x\to P_l$, and $|b_l|\le 2^{o(x)}$. Omit the negligible initial range where any anchor is nonpositive. Take full windows of lengths $D_l$ there with $\log_2D_l/\sqrt x\to A_l\in[0,\infty)$. Their simultaneous all-zero probability tends to
$$
       Q_h\left(\bigcup_l I_l\right),\qquad
 I_l=\left[\frac{P_l-A_l/2}{d},
         \frac{P_l-A_l/2}{d}+\frac{A_l}{\kappa-\alpha}\right].        \tag{2}
$$
The same is true conditionally on the first $\lceil C'\sqrt x\rceil$ low bits of $n$ in $L^1$ for any sufficiently large fixed $C'$. In particular two disjoint translates with the same critical width, separated by any $2^{o(x)}$, have asymptotically identical miss indicators. For $0<h<1$ they have limiting correlation one. Trying to amplify actual coverage by treating such windows as independent would fail under precisely the hypothesis one would need to exclude.

For $f$ the indicator of reaching 1, any counterexample implies $0<h<1$ by the positive density of the basin of every odd unit target, applied to 1 and to an odd unit on its orbit. Thus a super-exponential upper bound in $A$ along even one sequence with $A\to\infty$ and $A=o(\log\log x)$ would prove the conjecture. Conversely the conjecture makes the miss probability zero throughout. Equations (1) and (2) do not by themselves show which case occurs.

## 2. Quantitative approximation of staggered counts

Here and in the proof, all powers saved can be tiny. We record the estimates to justify uniformity with respect to a growing number of paths.

In the notation of RP §§2–3, take $m\le\log x$, $0\le j_i\le x^{.55}$, allowing repetitions, $v=\lfloor x/100\rfloor$, $T_*=\lfloor v/d\rfloor$, $p_i=\lfloor s+\alpha j_i\rfloor$, $p_*=\max p_i$, $\beta_i=3^{j_i}2^{-p_i}$, $H=2^{v-(\log x)^2}$. On an interval of length $2^{x/2}$ within one piece of constant $p_i$, take $u$ uniform in the linear coordinate $u=2^{x+s}$. In one copy the starts are $\lfloor\beta_i(u+z)\rfloor$ with a common $z$ uniform on $[0,H]$. A second copy uses an independent shift on the same interval, with the same $u$. Let $q_i(t)$ count odd inputs in $t$ steps. For the vector
$$
        V_i=\frac{j_i}{\sqrt x}+
            \frac{q_i(T_*)-T_*/2}{d\sqrt x}
$$
there is a coupling, per copy, to Brownian endpoints $B_i(v/x)$ from $j_i/\sqrt x$ as in §1, such that
$$
          \Pr\left(\max_i|V_i-B_i(v/x)|>x^{-c}\right)\ll x^{-c}        \tag{3}
$$
for some absolute $c>0$, uniformly over the pieces and intervals. In a two-copy experiment the Brownian copies are independent and the maximum covers both copies.

We also need this consequence in the fair pair setting. At an arbitrary prefix take states $w,3^k w+b$ with $w$ of odd slope on the remaining fair suffix, $0\le k\le\sqrt n\log n$, $|b|/3^k\le n^C$. Then the probability of remaining distinct in charged classes after $n$ further bits is
$$
                         \operatorname{erf}(k/\sqrt n)+O_C(n^{-c}).    \tag{4}
$$
We can decrease $c$ between occurrences.

### 2.1 Quantitative brackets

Discarding incomplete periods for the integer part of $u$ costs exponentially little, since $p_*+T_*<x/4$. Reveal shifts and the fractional part first, then binary digits. At common time $l\ge p_*$ the centered charge of a path is $Q_i(l)-l/2$ with $Q_i(l)=j_i+q_i(l-p_i)$. In units $d\sqrt x$ this is a martingale with increments $\pm1/(2d\sqrt x)$. Its starting position at $p_*$ is within $x^{-.15}$ of $j_i/\sqrt x$ outside a super-polynomially small event by the binomial bound. The signs all flip with the next bit so their pair products equal their predictable conditional expectations.

Here is the quantitative form of the bracket estimates of RP §2. Except on probability $O(x^{-2})$, on *every* time interval on which two same-copy scaled charges stay more than $x^{-.001}$ apart, the off-diagonal bracket over the interval has absolute value at most $x^{-.10}$. For two different copies this holds on every interval without any separation condition.

Indeed in RP §2.1 use the simultaneous intercept and multiplier bounds $x^{12}$ and charge gap bound $x^{.58}$. The square-root moment and binomial estimates make the exceptions $O(x^{-3})$ even after unions. Omit the first $O(x^{2/3})$ steps. At a fixed block start with the bounds and separated charges, order by current charge. For $b_0=\lfloor x^{1/3}\rfloor$ the lattice inequality is
$$
     2^{l-p_i}\ge 3^{|Q_i-Q_{i'}|}\ge 2^{b_0}
$$
where $i$ has smaller charge. The argument for the prescribed residue and word pair in RP §2.1 gives the same $x^{O(1)}2^{-2b_0}$ bound on either ordering. It uses only the bounds at that block start. Hoeffding's inequality excludes absolute sign-product sums over $\sqrt{b_0}\log x$ on all such blocks of a fixed partition, with super-polynomial accuracy. An arbitrary interval loses at most two partial blocks. After division by $x$ this is $O(x^{-1/6}\log x)$ including the omitted steps. For different copies use RP §2.2 with blocks of length $\lfloor x^{3/4}\rfloor$. The record-time word bound and binomial tails there give the estimate outside a super-polynomially small event. The omitted and misaligned terms after division by $x$ are $O(x^{-1/4}\log x)$, still sufficient with $p_*=O(x^{.55})$. These arguments need no conditioning on a previous separation history.

For the pair in (4) use the same within-copy estimate with $p_i=0$, spatial scale $\sqrt n$, and horizons up to $n$. As in RP §6.1, for fixed counts the extra term involving $b$ in the affine offset is a deterministic translation, which does not alter the lattice estimate. Both here and for one copy above, all normalized offsets stay polynomially bounded outside probability $O(x^{-2})$ (respectively $O_C(n^{-2})$). In the rotation case this follows from the two intercepts and proportional real starts as in RP §2.1, and in the pair case from contraction of the normalized square-root moment.

### 2.2 Coupling across short time blocks

We give details because applying a qualitative fixed-dimensional limit separately for each mesh would give no rate. Use $x$ for the large parameter in either setting. A step of the martingale corresponds to $d/x$ Brownian time for the rotation, $1/x$ in the pair case. The Brownian variance rates are respectively $1/(4d^3)$ and $1/4$, matching the deterministic diagonal brackets. Use the exact number of common steps starting at $p_*$. At the end the Brownian time is short of $v/x$ by $O(x^{-.45})$ for the rotation. This discrepancy and the missing $p_i$ centered steps in $V_i$ cost at most $O(x^{-.15})$ in position outside a super-polynomially small event, by Gaussian and marginal binomial tails.

Partition the common steps into $O(x^{.001})$ deterministic blocks of at most $x^{1-.001}$ steps, allowing any one additional deterministic cut. Initially retain all paths. Before each block, within each copy discard one member of any retained pair with distance at most $r=x^{-.0003}$ in **either** system, recording its partner. Make the same deletion on both sides. Repeat with fixed tie rules until all retained pairs are farther apart than $r$ in both systems. Each system still evolves in its entirety. The comparisons on this block use only the retained coordinates. Given the joint past, give each system its ordinary conditional transition on the whole block. A coupling of the retained increments can be extended to the full transitions by sampling conditional paths given those increments. This uses consistency of the Brownian law under restriction and the fact that the arithmetic paths do not depend on which coordinates are retained.

The Brownian transition for retained coordinates can be replaced for coupling purposes by independent increments at a total variation cost $O((\log x)^2 e^{-c_1 r^2 x^{.001}})$ per block, by reflection up to first contact. The arithmetic coordinates within a copy stay at distance at least $r/2$ on that block except with the same type of bound by the maximal inequality, conditional on the joint past. The off-diagonal bracket over each deterministic subinterval of this block therefore has expected absolute value $O(x^{-.10})$ for every retained pair, with the expectation taken over the joint experiment. More explicitly one can use the maximum over retained pairs, declared zero if none. This follows from §2.1 and boundedness on the exceptional events. It does not require a conditional bracket bound on every past.

To couple the retained increments, smooth both the block sum and its independent Gaussian comparison by fresh centered Gaussian noise of standard deviation $\sigma=x^{-.002}$ in each coordinate. The sum over blocks of the expected conditional total variation distances of the smoothed laws is $O(x^{-.002})$. To see this, subdivide each block into pieces of at most $x^{1-.02}$ steps, with $O(x^{.02})$ pieces in all. In the conditional comparison on a block replace pieces from last to first by independent Gaussian increments with the same diagonal variances. For any bounded test of magnitude at most one, the smoothed test, including all later Gaussian pieces, has each mixed partial of order $j\le3$ bounded by $C_j\sigma^{-j}$ by differentiating the convolution. These constants can be taken independent of the dimension by the product normal density.

Taylor expand through order two, conditioning on the past at the start of the current piece. The linear terms vanish and the diagonal quadratic terms agree. The cross terms are bounded by $C\sigma^{-2}$ times the sum of the conditional expected absolute off-diagonal brackets of this piece, by the martingale product identity. The expected cubed $\ell^1$ norms of the piece increments are $O(m^3 x^{-.03})$ by the marginal martingale bounds and the Gaussian estimate. The estimates are uniform in the test, including tests chosen from the initial block history. Thus the sum of the expected conditional distances is bounded by
$$
       C x^{.02}\big(m^2\sigma^{-2} x^{-.10}
                            +m^3\sigma^{-3} x^{-.03}\big)
                  =O(x^{-.002}).
$$
The conditional law used in this Taylor argument is just the ordinary arithmetic continuation on each block. It is legitimate to average the bracket errors over the joint past, since the coupled construction keeps this conditional marginal at every block.

By maximal coupling of the smoothed increments and then conditional sampling, outside $O(x^{-.002})$ probability all retained increments agree to within $O(\sigma\log x)$ per coordinate per block. The Gaussian smoothing noises exceed this bound only with super-polynomially small probability. Hence all retained locations at successive block boundaries agree to within $O(x^{-.001}\log x)$, including the initial error. At a deletion the two partners are therefore within $2r$ in both systems.

For a deleted pair within $2r$ the expected terminal Brownian distance is at most $2r$, by the stopped difference martingale. On the arithmetic side suppose first at least $\lceil rx\rceil$ steps remain and the current normalized offset is polynomial. Spend $O(\log x)$ steps contracting its square-root moment, at an expected absolute gap cost $O(\sqrt{\log x})$. The fair pair bound makes nonmerger by the horizon have conditional probability $O(\sqrt r)$. With fewer steps the conditional expected scaled distance at the horizon is $O(\sqrt r)$ by the bounded martingale increments. These estimates apply at deletion since the full conditional marginals hold from each block boundary, including future blocks, by iteration. The offset exception is charged by §2.1. Thus except with probability $O(m r^{1/4})$ all deletion edges have terminal length at most $O(r^{1/4})$ in both systems, on the event of successful coupling up to deletion. Following the recorded partners to a final retained coordinate costs at most $O(m r^{1/4})$. This proves (3) with a power saving. The proof works for the pair at any horizon between $n/2$ and $n$ with the corresponding Brownian time.

For clarity, in (4) at time $n$ actual merger forces the Brownian gap to be within $O(n^{-c})$ of zero except for the coupling error. The probability of a positive gap that small is $O(n^{-c})$ by the bounded Gaussian density before killing at zero. Conversely couple through $n-\lceil n^{1-c}\rceil$ steps. Brownian merger there gives an actual scaled gap $O(n^{-c})$ except on the coupling error, and with polynomial offset the remaining steps fuse it except with probability $O_C(n^{-c/2})$ by the fair pair bound after moment contraction. The Brownian probability of a first meeting over the omitted time is $O(n^{-c})$ uniformly in the starting gap by reflection. For variance rate $1/2$ of the difference, the nonmeeting probability at time one is $\operatorname{erf}(k/\sqrt n)$. Reducing $c$ proves (4).

## 3. Quantitative rotation probabilities

For $g_y(s)=f(\lfloor2^{y+\{s\}}\rfloor)$ on the circle, write $F_y(j)=\int\prod_{i=1}^m(1-g_y(s+j_i\alpha))\,ds$. We claim, uniformly for $m\le(\log x)^{1/3}$ and diameter $\max_i j_i-\min_i j_i\le x^{.53}$, that
$$
         F_x(j)=Q_h\big(\{j_i/\sqrt x:i\}\big)
                        +O_f((\log x)^{-1/800} m+(\log x)^{-5}).       \tag{5}
$$
The same holds with the circle weighted by $(\log2)2^s$.

### 3.1 One descent

For the one-step estimate allow $m\le(\log x)^{1/2}$ and diameter up to $x^{.55}$. Translate so the smallest index is zero. Use $v,T_*,H$ from §2 and $y=x-v$. For $B$ started at $j_i/\sqrt x$, the transition is
$$
       F_x(j)=\mathbb E F_y\big((\lfloor\sqrt x B_i(v/x)\rfloor)_i\big)
                          +O((\log x)^{-10}).                         \tag{6}
$$
We specify the quantitative changes to RP §§3–4.

For each coordinate restrict $V_i-j_i/\sqrt x$ to $[-\log x,\log x]$, at a total super-polynomially small tail cost by the binomial and Gaussian bounds. Use bins of width at most $\Delta=(\log x)^{-15}$, with $x^{o(1)}$ boxes in all since their number is at most $(C(\log x)^{16})^m$. Each fixed box $I$ in $V$ coordinates satisfies
$$
       \mathbb E_u\left|\Pr_z(V\in I)-\Pr(B(v/x)\in I)\right|^2
                     \ll m x^{-c}.
$$
Indeed expand the square and use (3) for one and two copies. In either case the probability of a coordinate lying within $x^{-c}$ of a box face is $O(x^{-c})$ by its bounded marginal density. This works even on the coalescence diagonals. The estimate is uniform on each length-$2^{x/2}$ interval as in §2.

On a box with upper endpoints $e_i$ use $k_i=\lceil T_*/2+\sqrt x e_i+x^{.45}\rceil$. At the first crossing $t$ of $t-\alpha q_i(t)\ge v$, the two binomial maximal estimates in RP (7) give
$$
     0\le k_i-j_i-q_i(t)\le \Delta\sqrt x+3x^{.45}
$$
outside a super-polynomially small exception. In particular the first crossing occurs by $T_*+\lceil x^{.6}\rceil$ there. As in RP §4, summing pair failures for **all** intervening indices beginning at the stopped prefix, without conditioning on the box, gives a total error
$$
               O\big(m(\Delta+x^{-.05}+\sqrt{\log x/x})\big)
$$
for replacing the original upper labels by $g_y(s+k_i\alpha)$. This bound is for the whole partition. All the comparisons use a remaining progression of length $\gg2^{x/2}$. The set of upper boxes need not be centered at zero because only $k_i-j_i$ enters the pair comparison.

Average the box tests using $u\mapsto u+z$ as in RP §4. Freezing the lower product costs $O(mH2^{-v})$ per box by its breakpoints. The interval endpoint and weight translation errors are $O((m+1)H/2^x)$ per box. The discarded remainders on subdividing the pieces have measure $O((m+1)2^{-x/2})$. By Cauchy–Schwarz the empirical replacement costs $O(\sqrt{m}x^{-c/2})$ per box also under the angular density, since the linear-coordinate weight there is $O(2^{-x})$. Summing still gives a power saving. Finally subtract the common integer $\lfloor T_*/2+x^{.45}\rfloor$ from the lower indices by angular translation. Rounding within a box costs $O(m(\Delta+x^{-1/2}))$ by the one-rotation estimate RP (4). This proves (6).

### 3.2 Iteration and terminal smoothing

Starting with $x_0=x$, take $x_{l+1}=x_l-\lfloor x_l/100\rfloor$ until the first $x_N\le x^{.97}$. Thus $x_N\asymp x^{.97}$ and $N=O(\log x)$. Let $B$ be the Brownian system from $j_i/\sqrt x$, and $t_l=1-x_l/x$. By scaling, the Markov property and (6),
$$
       F_x(j)=\mathbb E F_{x_N}
           \big((\lfloor\sqrt x B_i(t_N)\rfloor)_i\big)
                              +O((\log x)^{-8}).                      \tag{7}
$$
Indeed, outside a super-polynomially small event all Brownian displacements through time one are at most $\log x$. Thus the diameter stays below $x_l^{.55}$ in index units since $.97\cdot .55>.53$. To compare the rounded and unrounded initial positions at each step, run their union as coalescing Brownian motions in index units. The expected absolute difference between paired positions never increases by ordering and the martingale property. Hence averaging (6) with the unrounded starting points costs $O(m/\sqrt{x_{l+1}})$ by RP (4), including terminal rounding. This gives (7) by telescoping along the unrounded process.

Freeze the Brownian partition at $t'=1-x^{-.005}$, before $t_N$ for large $x$. The probability of any new merger from then to time one is $O(m^2x^{-.005})$ by the pair reflection formula with bounded time derivative on $[1/2,1]$. Conditional on the partition and positions at $t'$, we may use independent continuations of the survivors up to $t_N$ at that total error in expectation. Thus before the angular integration the product factors into smoothed translates of $1-g_{x_N}$, one per survivor. Each is a mixture over integer indices obtained by taking the floor of a normal variable of standard deviation comparable to $x^{(1-.005)/2}$ with arbitrary center.

Write $J=\lfloor x^{.49}\rfloor$. The smoothed function differs, uniformly in angle, by $O(Jx^{-(1-.005)/2})$ from that obtained by making an additional independent uniform shift of $0,\ldots,J-1$ indices. This follows by integrating the absolute derivative of the normal density and bounding each translation before rounding. Thus its $L^2$ distance to $1-h$ is at most
$$
       \left\| U_Jg_{x_N}-h\right\|_2+O(x^{-.0075}),
       \qquad U_Jg(s)=J^{-1}\sum_{j=0}^{J-1}g(s+j\alpha).
$$

Here the quantitative form of the rotation theorem suffices. The standard linear forms in logarithms theorem of Baker and Wüstholz, applied to the fixed positive rationals $2,3$ with $3^q\ne 2^p$ for $q\ge1$, gives $\|q\alpha\|_{\mathbb R/\mathbb Z}\gg q^{-C}$ for some finite $C>0$. The Erdős–Turán inequality truncated at $\lfloor J^{1/(C+1)}\rfloor$, using the geometric sum bound $O(q^C/J)$ for the normalized $q$th frequency, gives interval discrepancy $O(J^{-c_2})$ for some $c_2>0$, uniformly in the initial phase. In the rotation theorem take $U=c_3\log x$ with $c_3>0$ small enough that $2^U J^{-c_2}\le x^{-c_3}$. In the terminal range $U/2\le y\le U$ every angular profile has $O(2^U)$ pieces, so the terminal discrepancy is $O(x^{-c_3})$. Since $\sqrt{x_N}/J\ll x^{-.005}$, the theorem and the logarithmic octave estimate in the density note give
$$
                       \|U_Jg_{x_N}-h\|_2\ll_f(\log x)^{-1/800}.
$$
The bounded product therefore has integral within $O_f(m(\log x)^{-1/800})$ of the corresponding power of $1-h$. The meeting exception after $t'$ also permits replacing this power by the time-one power in expectation. This proves (5).

For the weighted version average the initial product over $\lfloor x^{.1}\rfloor$ consecutive rotations, at an $L^1$ cost $O(mx^{-.4})$ by RP (4). The adjoint average of the density $(\log 2)2^s$ differs from its mean by $O(x^{-c_4})$ uniformly by the interval discrepancy and bounded variation. This proves the assertion with angular weight.

## 4. Conditional probabilities with a common binary suffix

Let $Z$ be uniform on integers in $[2^y,2^{y+1})$. Uniformly over deterministic collections
$$
         w_i=3^{k_i}Z+b_i,\qquad
         0\le k_i\le\sqrt y\log y,\quad |b_i|\le e^{y^{.53}},
         \qquad \#\{i\}\le y^2,
$$
with charge diameter $\max_i k_i-\min_i k_i\le C\sqrt y\log\log y$, one has
$$
       \Pr(f(w_i)=0\ \text{for all }i)
          =Q_h\big(\{k_i/(d\sqrt y):i\}\big)+O_{f,C}((\log y)^{-\delta})   \tag{8}
$$
where $\delta=1/10000$. The empty collection gives probability one.

For $m\le(\log y)^{1/3}$ selected indices, use $j_i=\lfloor k_i/d\rfloor$ and $p_i=\lfloor\alpha j_i\rfloor$. In the finite selection proof of CS §3, the expected absolute charge difference at $p_i$ is $O(1+\sqrt{p_i})$, and $O(y^{.53})$ additional steps suffice to contract the normalized offset moment to a constant. This costs $O(y^{.265})$ more in the expected absolute gap. Applying the fair pair bound for $\lfloor y/8\rfloor$ further bits, the comparison with the angular references fails on $O(my^{-.23})$ mass, including fixed-offset floor errors. The integer octave has exponentially small boundary and period errors here. Apply weighted (5), changing $j_i/\sqrt y$ to $k_i/(d\sqrt y)$ at a further cost $O(m/\sqrt y)$ by the Brownian pair nonmeeting probability and consistency under restriction.

We quantify the mesh step of CS §3 to allow all $y^2$ states. Choose $0<\epsilon<\min(c/4,.01)$ with $c$ from (4), and take $s_0=\lfloor y^{1-\epsilon}\rfloor$. At time $s_0$, outside probability $O(y^{-c_5})$ for some $c_5>0$, all centered charge changes have magnitude at most $y^{1/2-\epsilon/3}$, all normalized offsets are polynomial, and the number of charged classes is at most $y^\epsilon$.

Indeed the charge assertion follows by binomial tails and a union bound. Put $r=\lceil y^{.8}\rceil$. At each of $r,2r,\ldots,7r,s_0$ the charge range is $O(\sqrt y\log y)$ and normalized offsets are bounded by $y^{40}$ except on probability $O(y^{-10})$, by contraction and union bounds. At the earlier times sort the classes by charge and sum the fair pair bounds over adjacent gaps as in CS §3, contracting offsets for $O(\log y)$ steps first. If $J_t$ counts classes, then for $t=r,2r,\ldots,7r$ and $u\ge r$ with $t+u\le s_0$,
$$
      \mathbb E J_{t+u}\ll 1+\sqrt{y/u}\log y+
                      \sqrt{(\log y)/u}\,\mathbb E J_t .
$$
The exceptional contribution is negligible even with $y^2$ classes. Starting with $J_r\le y^2$ and taking six steps of length $r$ gives $\mathbb E J_{7r}\ll y^{.1}\log y$. Taking $u=s_0-7r$ gives $\mathbb E J_{s_0}\ll y^{\epsilon/2}\log y$. Markov's inequality proves the claim.

In scaled charge coordinates partition the range into cells of length $\xi=(\log y)^{-1/5000}$. Select a minimal and maximal initial charge from every occupied cell, with fixed tie choices. There are $O_C(1+\xi^{-1}\log\log y)$ selected indices. On a good prefix at $s_0$ follow the classes of each cell for another $\lfloor y/8\rfloor$ steps. As in CS §3, the probability of a surviving class containing neither selected endpoint in a given cell is at most the sum of adjacent pair survival probabilities in current charge order minus the survival probability of the selected pair. By (4) the total approximation error in that cell is $O(y^{\epsilon-c})$. The sum of adjacent gaps differs from the selected gap by $O(y^{1/2-\epsilon/3})$, and both scaled gaps are $O(\xi+y^{-\epsilon/3})$. The linear upper bound and cubic remainder of the error function therefore give a bound
$$
                 O(\xi^3+y^{-\epsilon/3}+y^{\epsilon-c})
$$
per occupied cell. This controls the change of the arithmetic all-zero event upon passing to the selection. All prefix tests use fewer than $y/3$ bits, so pass to the uniform octave with negligible period error. The Brownian counterpart changes by $O(\xi^3)$ per cell by CS §2. Sum over the cells and apply the finite selection estimate, observing that the term $m(\log y)^{-1/800}$ in (5) is also $O_C((\log y)^{-1/10000})$ for this choice of $m$. This proves (8).

## 5. The mildly supercritical limit

Work first on the integer octave $[2^x,2^{x+1})$ with dyadic $D=2^a$. Allow $A\to\infty$, $A\le C\log\log x$ for fixed $C$. Set $m=\lceil44a\log 2\rceil$, $y=x-m$. For $0\le i<D$ let $q_i$ count odd inputs from $n+i$ in the first $m$ steps. On a uniform prefix $n\bmod 2^m$, let $E$ be the event that every path first crosses slope $2^{-a}$ by time $m$. The binomial union bound in ER §2 gives $\Pr(E^c)\le e^{-c_6 a}$. On $E$ there are at most $O(m^2)$ charged classes by the first-stop intercept bound of ER. All states on the remaining suffix $Z=\lfloor n/2^m\rfloor$ are $3^{q_i}Z+b_i$ with $|b_i|\le e^{O(m)}$ by the affine formula for a residue plus $i$. Given a prefix, the law of $Z$ differs from uniform in its octave by $O(2^{-y})$ in total variation. All hypotheses of (8) apply on $E$, since $m=O(\sqrt x\log\log x)$ and $m^2=o(y^2)$. Thus on **each** good prefix,
$$
 \Pr(\text{miss}\mid n\bmod2^m)
      =Q_h\big(\{q_i/(d\sqrt y):0\le i<D\}\big)
                       +O_{f,C}((\log x)^{-\delta}).                  \tag{9}
$$
Period errors are exponentially small in all prefix estimates.

Write $\Lambda=1/(\kappa-\alpha)$. For fixed $0<\eta<1/2$, ER gives $\max q_i-\min q_i\le d(\Lambda+\eta/2)a$ with probability $1-o(1)$. Since $x/y\to1$, this covers the scaled set by an interval of length $(\Lambda+\eta)A$. Translation invariance, monotonicity and (9) yield the octave lower bound
$$
      (1-o(1))\Psi_h((\Lambda+\eta)A)-O_{f,C}((\log x)^{-\delta}).     \tag{10}
$$
Thus the qualitative error on the exterior cap of ER contributes only a multiplicative loss.

For the upper bound we need a finer inner mesh than Hausdorff convergence at a fixed tolerance. Use the minimizing-block construction in ER §3 with fixed margin up to $(\Lambda-\eta)a$. Its block length $r$ and padding parameter $v_0$ are fixed independently of $a$ and of $j$ below. For every positive multiple $j$ of $r$ up to this cap, put
$$
             L=a+\lfloor\alpha j\rfloor-v_0.
$$
Except with probability $O_\eta(e^{-c_\eta j})$ there is a path with count $j$ at $L$. Indeed choose the mean-cost margin $\epsilon>0$ so $(\kappa+2\epsilon-\alpha)(\Lambda-\eta)<1$, and use the exponential cost bound there. Its prescribed target, of size comparable to $2^{x-a}$, has distribution modulo $3^{j+1}$ dominated by a constant times uniform for all these $j$, as $x/a\to\infty$. Here the path-existence event uses only the first $L$ prefix bits. The first such path selected on that prefix has $q_i=j+(m-L)/2+O(x^{.3})$ except with probability $\ll e^{-x^{.08}}$ by fresh fair bits. Hence its charge satisfies
$$
                 q_i=(m-a)/2+dj+O(x^{.3}).
$$
The same formula for $j=0$ uses the all-even word of length $a$.

Take a uniform mesh on $[0,(\Lambda-\eta)a]$ with steps comparable to $\xi\sqrt x$, $\xi=(\log x)^{-1/5000}$, including both endpoints. Round down to multiples of $r$. The stated bounds apply simultaneously, except with probability $o((\log x)^{-\delta})$, since all positive mesh indices are $\gg \xi\sqrt x$. After translating and scaling as in (9), each selected point is within $O(x^{-.2})$ of the corresponding unrounded mesh point divided by $\sqrt x$. This uses $a/\sqrt y-a/\sqrt x=O(A^2/\sqrt x)$. The Brownian pair bound costs $O((1+A/\xi)x^{-.2})$ for those changes. Refining this mesh to the entire interval costs $O(A\xi^2)$ by RP §7.1. Equation (9) therefore gives the octave upper bound
$$
                \Psi_h((\Lambda-\eta)A)+O_{f,C,\eta}((\log x)^{-\delta}).  \tag{11}
$$

To conclude, RP §6 gives $\Psi_h(B)\ge(1-h)^{1+2d^{3/2}B/\sqrt\pi}$. Take $c_h>0$ small enough that
$$
      2c_h(\Lambda+1)\,\frac{2d^{3/2}}{\sqrt\pi}\,|\log(1-h)|<\delta/2 .
$$
Both errors in (10)–(11) are negligible relative to their main terms for $A\le2c_h\log\log x$. Apply the Brownian exponential rate and let $\eta\downarrow0$.

For the original prefix of integers $1\le n\le X$, split into dyadic octaves down to $X/2^{\lceil\log x\rceil}$. The initial remainder has negligible relative mass compared to $(\log x)^{-\delta}$. In each retained octave its lower-end binary logarithm is $x+O(\log x)$, so its $A$ changes by a relative $o(1)$ uniformly. The factor two in the choice of $c_h$ allows these changes and dyadic rounding of $D$ in both directions. The octave bounds are uniform by the sequential criterion, or directly by (10)–(11), and monotonicity in width gives (1). Endpoint integer rounding costs $O((1+\log x)/X)$.

## 6. Joint affine windows

First restrict $|b_l|\le\exp(C\sqrt x)$ in (2), and put $a_l=\log_2D_l$, $m_l=\lceil44\log D_l\rceil$, $m=\lceil C'\sqrt x\rceil$ with $C'$ large enough that $m_l\le m$ for every $l$. In the first $m$ low bits of $n$, each anchor $n_l=3^{p_l}n+b_l$ has uniform residue modulo $2^m$, since its coefficient is odd. This is a marginal assertion, valid jointly for probability-one asymptotics by finite union bounds and with negligible period error in every fixed octave through $X$.

For $A_l>0$ let $q_{l,i}(t)$ be the odd count from $n_l+i$ through $t$ steps. At $m_l$ there are $O(m_l^2)$ classes with probability $1-o(1)$, and by ER
$$
       \left\{\frac{q_{l,i}(m_l)-(m_l-a_l)/2}{\sqrt x}:0\le i<D_l\right\}
               \ \longrightarrow\ [0,\Gamma_0 A_l]
$$
in Hausdorff probability. Conditional on this initial prefix, each representative has binomial count increment through $m$ by the odd slope on the shared fresh suffix. A union bound over the classes makes the discrepancy from $(m-m_l)/2$ be $o_{\Pr}(\sqrt x)$ simultaneously. For $A_l=0$ with $D_l\to\infty$ the same $O(m_l^2)$ class bound applies before the union bound and the initial charge range is $O(m_l)=o(\sqrt x)$ deterministically. For bounded $D_l$, including $D_l=1$, simply use one marginal binomial bound per path. These alternatives suffice by subsequences.

On conditioning through $m$ bits, the states on $Z=\lfloor n/2^m\rfloor$ are
$$
               3^{p_l+q_{l,i}(m)} Z+c_{l,i},
              \qquad |c_{l,i}|\le\exp(O(\sqrt x)).
$$
The number of classes cannot increase after $m_l$ on any single block. The total number is $O(x)$ with probability $1-o(1)$. Translating all charges by $-m/2$ and dividing by $d\sqrt{x-m}$ yields Hausdorff convergence to the union in (2). Apply (8) on each fixed octave with the corresponding suffix height, and use continuity of $Q_h$ from CS §2. Integrating the bounded conditional error over prefixes gives $L^1$ convergence, since the limiting set is deterministic. A fixed number of octaves followed by an arbitrarily small initial remainder proves the corresponding conditional claim through $X$. This proves (2).

For example, if $I_2\subseteq I_1$, the probability of missing window 1 and hitting window 2 tends to zero, regardless of whether the original windows have any common integers. With equal intervals and $0<h<1$, the common limiting miss probability belongs to $(0,1)$ by the interval lower bound and the single-point upper bound. The symmetric difference has vanishing probability, giving the correlation assertion in §1. The same conclusion holds for arbitrary integer translates of size at most $2^{o(x)}$ when the two windows have a common fixed critical width and the powers of three agree, as shown below.

### Larger translations

In fact all of (2), including its conditional version, holds for $|b_l|\le 2^{o(x)}$. For each fixed prefix write $b_l=3^{p_l}2^m t_l+b_l'$ where $0\le b_l'<3^{p_l}2^m$ and $|t_l|\le2^{o(x)}$. Replacing the offsets by the remainders $b_l'$ does not change any counts through $m$, and changes the remaining common suffix in block $l$ only by the translation $Z\mapsto Z+t_l$. We show that the resulting all-zero events agree up to $o(1)$ in probability conditional on each good prefix. It suffices to work separately in each block.

Choose a fixed small mesh $\xi_0>0$ in its bounded scaled charge range, and retain the two extreme charges per occupied cell as in §4. For either the original or the shifted suffix, replacing the block by this selection changes its miss probability by $O(\xi_0^2)+o(1)$. Indeed the event on the full block is contained in that on the selection. Apply (8) to both with the reduced offsets. Translation of the uniform suffix law costs only $2^{-x+o(x)}$ in total variation for the individual block. The difference of the two Brownian probabilities is $O(\xi_0^2)$ by the mesh estimate of CS §2.

Each retained state $3^k Z+c$ changes to $3^k Z+c+3^k t_l$. The base state has odd slope on $Z$. The zero-gap fair pair estimate through $\lfloor x/4\rfloor$ steps bounds the probability of failure of label equality by
$$
              O\left(\sqrt{\frac{1+k+\log(1+|t_l|)}{x}}\right)=o(1),
$$
including negligible period errors. There are boundedly many selected states for fixed $\xi_0$. Sum over the finite blocks, send $x\to\infty$, then $\xi_0\downarrow0$. This proves the extension without a uniform union bound on the exponentially many original starts.
