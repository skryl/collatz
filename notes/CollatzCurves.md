# Smooth curves and the conditional law on shorter intervals

Let $T$ be the Collatz shortcut, $\alpha=\log_2 3$, $d=1-\alpha/2$. Let $f_i$ be fixed bounded $T$-invariant labels of natural means $h_i$. We use [Resonance](CollatzResonance.md), R, and its references LF (linear forms), AT (affine tests), and RP (rotation profile).

**Theorem.** On a fixed compact interval $I$ of positive length let $\phi_i:I\to(0,\infty)$ be $C^1$ with Hölder continuous first derivatives bounded away from zero in absolute value. Suppose at almost every $t$,
$$
          \frac{\phi_i'(t)}{\phi_j'(t)}
                         \notin\mathcal S\cup\mathcal E
                       \qquad(i\ne j),                         \tag{1}
$$
where $\mathcal S=\{2^u3^v:u,v\in\mathbb Z\}$ and $\mathcal E$ is the dimension-zero set of R §5, defined by infinitely many approximations of accuracy $e^{-v^2/k}$ for some fixed $k$. Then, for uniform integers $n\in XI$,
$$
           \mathbb E\prod_i f_i(\lfloor X\phi_i(n/X)\rfloor)
                         \ \longrightarrow\ \prod_i h_i.         \tag{2}
$$
In particular any fixed list of real polynomials with nonconstant pairwise derivative ratios works on intervals of positivity, omitting arbitrarily small neighborhoods of derivative zeros. Indeed the preimage of $\mathcal S\cup\mathcal E$ under each nonconstant rational function is null, by local invertibility outside a finite set. For instance this gives independence of the labels at $n$, $\lfloor n^2/X\rfloor$ and $\lfloor n^3/X^2\rfloor$ on $X\le n<2X$.

There is a conditional strengthening. Partition $I$ into intervals of comparable lengths $X^{-b}$ for any fixed $0<b<1$ and let $\mathcal B$ specify the interval containing $n/X$. Write $Y_i=f_i(\lfloor X\phi_i(n/X)\rfloor)$. Then
$$
  \mathbb E\left|
     \mathbb E\left[\prod_i Y_i\mid\mathcal B\right]
                    -\prod_i \mathbb E[Y_i\mid\mathcal B]
            \right|\longrightarrow0.                             \tag{3}
$$
Thus the local samples become independent given their location, in mean over the cells, even though individual local means need not approach their global values. For finite-valued labels this gives total variation by applying (3) to indicators. In particular (3) applies to $n,N-n$ on compact interior fractions of $[1,N]$, uniformly in the integer $N$ tending to infinity. The product formula concerns variables sampled at the **same** integer.

## 1. Descent to a specified terminal height

Use real $w$ uniform on $I$, and replace the integer arguments by $\lfloor X\phi_i(w)\rfloor$. This costs $o(1)$ in the global integral including the conditional test (3). Indeed the change from $w$ to $\lfloor Xw\rfloor/X$ moves arguments by $O(1)$ before rounding, and the marginal density of $X\phi_i(w)$ is $O(1/X)$, so use the pair estimate summed over a bounded number of shifts. The interval boundaries together cost $O(X^{b-1})$. As in R §2 the real labels may be taken to be $g_{x,i}(s_i(w))$ with $x=\log_2 X$,
$$
  s_i(w)=\log_2\phi_i(w),\qquad g_{y,i}(s)=f_i(\lfloor2^{y+\{s\}}\rfloor).
$$
We normalize $|f_i|\le1$.

For fixed $b<\Delta<1$ put
$$
 Y=x-\lfloor(1-\Delta)x\rfloor,\qquad b_*=\{\alpha\lfloor(x-Y)/(2d)\rfloor\},\qquad
 P_i(w)=\mathbb E_U g_{Y,i}
       (s_i(w)+b_*+\alpha\lfloor\sqrt x U\rfloor)
$$
where $U$ is centered normal of variance $(1-\Delta)/(4d^3)$. We claim, writing $H_i(w)=g_{x,i}(s_i(w))$, that
$$
 \mathbb E\left|
       \mathbb E\left[\prod_i H_i-\prod_i P_i\mid\mathcal B\right]
           \right|\longrightarrow0.                               \tag{4}
$$
The same holds on all sublists with the same $P_i$. This specified terminal height and phase allow the local comparison to use a different number of steps for different derivative profiles.

### 1.1. Selecting a cell

Suppose (4) fails. Then there is a fixed positive discrepancy on a set of cells of total measure bounded away from zero along some sequence. For each fixed positive integer $k$, the set of $w$ with a derivative ratio within $X^{-1/k}$ of $2^u3^v$, $|v|\le k\sqrt x$, has measure tending to zero by (1) and dominated convergence, as in R §5. By diagonal selection we can therefore take one such discrepant cell at each height with a point $w_0$ whose derivative vector $\lambda=(\phi_i'(w_0))$ has no resonances for any fixed constants as in R (1), eventually. Throughout the cell,
$$
                  \phi_i'(w)=\lambda_i+O(2^{-\omega b x})
$$
for a fixed Hölder exponent $0<\omega\le1$.

Use the maximal-rank construction of R §1 on these vectors after passing to a subsequence, with its $\sigma$ chosen also less than $\min(\omega b,\Delta-b)/20$. Take its parameter $\eta$ small enough that also $\eta<(\Delta-b)/100$.

### 1.2. Replacing affine arguments

The LF transition (3) holds on these cells, with $s_i$ in place of the affine angular positions, for any fixed descent fraction $0<\theta\le d\eta/4$ and $Y\le y\le x$. We detail the localization in R §§2–4. Use its $u=2^{y+\beta}w$, with arbitrary phase $\beta\in[0,1)$, and local delays
$$
      p_i=\lfloor\beta+s_i(w)+\alpha j_i\rfloor
$$
for the indices $j_i$ after the common addition there. On a piece of constant floors the inputs before taking integer parts, including the scalar shift $z$, are
$$
        3^{j_i}2^{-p_i}2^{y+\beta}
                        \phi_i((u+z)2^{-y-\beta}).
$$
At the boundary one may extend the functions locally with the same derivative control, for instance by linear extension. Divide the piece into intervals of length $2^{\sigma x}$ as there. The remainder relative to the whole cell tends to zero since its length in $u$ is comparable to $2^{y-bx}$. The shifted real arguments differ from
$$
        3^{j_i}2^{-p_i}
          \left(2^{y+\beta}\phi_i(u_0 2^{-y-\beta})+
                        \lambda_i(u+z-u_0)\right)
$$
by $O(2^{(\sigma-\omega b)x})$, where $u_0$ is the interval's left endpoint. In fact the shift length $2^{\lfloor\theta y\rfloor-(\log y)^2}$ is smaller than the interval length, and the derivative bound holds with a larger constant on its enlargement. The rounding cost is negligible by the bounded nonzero derivatives. Thus the local torus experiment and two-copy estimate in R §§2–3 apply verbatim with the new constant terms. In particular they hold for the original parity words on each such interval. This only compares words at that step, without any change to the arguments at later heights.

The marginal pair comparisons in LF §4 also hold on one cell. Indeed each real input in the octave is supported on a bounded number of intervals of lengths $O(2^{y-bx})$, with density $O(2^{-y+bx})$. The entire crossing prefix through $T_*+O(y^{3/5})$ and the adjacent counts in that argument use at most $(\Delta-b)x/4$ bits, leaving at least $\lfloor(\Delta-b)x/4\rfloor$ fresh fair bits up to exponentially small boundary cost when using uniform intervals and marginal domination. Thus each bounded-gap pair comparison still costs $O_{b,\Delta}(x^{-1/2})$, and the $O(y)$ offset comparison has vanishing cost. This also gives the local version of RP (4) for one rotation with arbitrary initial phase, by the same finite-offset argument there.

For a fixed box of the centered counts, the lower angular profiles at height $y-v$, where $v=\lfloor\theta y\rfloor$, have $O(1+2^{y-v-bx})$ jumps on the cell by monotonicity and bounded derivatives. Thus replacement of the shifted lower profiles by unshifted ones costs
$$
         O\left((1+2^{y-v-bx})2^{v-(\log y)^2}2^{-y+bx}\right)=o(1).
$$
The endpoint losses are smaller. These are all changes to the proof of the transition in LF §4 and R §4.

### 1.3. Fixing the common phase

Take an integer $s$ large enough that $\theta=1-\Delta^{1/s}\le d\eta/4$ and iterate $s$ times. The terminal height is $Y+O_s(1)$, with the difference an effect of rounding the integer decrements.
Since each decrement and $x-Y$ are integers, this discrepancy is integral. A bounded integer shift in the terminal height costs $o(1)$ by the same bounded-offset, bounded-dyadic-exponent comparison as in LF §1 on the terminal intervals of lengths comparable to $2^{Y-bx}$. The common rotation accumulated is by $\alpha$ times an integer differing from $\lfloor(x-Y)/(2d)\rfloor$ by $O_s(x^{.45})$ from the rounding margins of LF (3), so it may be replaced by $b_*$ at vanishing cost by the local one-rotation estimate. Summed independent normal increments have variance $x(1-\Delta)/(4d^3)+O_s(1)$, and index roundings cost $o(1)$ as before. Truncate to fixed bounded rescaled boxes at every step and then enlarge them, as in LF §4. Equivalently one can make the last integer decrement end exactly at $Y$, since altering it by a bounded amount has no effect on any margin in the transition proof. We have proved the local comparison with the specified terminal expression, contradicting the choice of cell and proving (4).

## 2. From the projection to independence

To obtain (2), first use (4) with $b=\Delta/2$. As in R §4, inserting a further average over $\lfloor \epsilon'\sqrt x\rfloor$ consecutive rotations in each $P_i$ costs $O(\epsilon')$ for $\Delta\le1/2$ by the normal density estimate. The marginal $s_i(w)$ modulo one over all of $I$ has bounded density, uniformly under translations. Apply RP (3) at height $Y$, sending $x$ to infinity, then $\Delta$ to zero and $\epsilon'$ to zero. Each $P_i$ converges to $h_i$ in mean absolute error in these limits, proving (2).

For (3) fix $b$ and instead let $\Delta\downarrow b$. Given the cell, take $w,w'$ independent uniform on it. We claim
$$
   \mathbb E|P_i(w)-P_i(w')|
            \ll \sqrt{\frac{1+Y-bx}{Y}}+O(2^{-bx}).                \tag{5}
$$
Use the same normal shift in both factors and consider any fixed resulting phase. The first angular argument has bounded density globally, and the other, conditionally on $w$, has density $O(2^{bx})$ supported at distance $O(2^{-bx})$, by the derivative bounds. A wrap costs $O(2^{-bx})$. The first integer at height $Y$ has atom bound $O(2^{-Y})$ and the signed integer difference lies within $O(2^{Y-bx})$, with conditional atom bound $O(2^{bx-Y})$. Sum the equal-slope fair pair estimate over these possible differences and the first integer using the first $\lfloor Y/2\rfloor$ bits, as in [Local fractions](CollatzLocalFractions.md), §2. This proves (5), with the same constants for every phase.

Apply (4) to the full list and to each singleton. The error in (3) is then bounded by $o(1)$ plus the integrated absolute gap between $\mathbb E[\prod_i P_i\mid\mathcal B]$ and $\prod_i\mathbb E[P_i\mid\mathcal B]$. By telescoping and Jensen it is at most $\sum_i\mathbb E|P_i(w)-P_i(w')|$. First take $x\to\infty$ with fixed $\Delta>b$, then $\Delta\downarrow b$. This proves (3).

## 3. Independent rotation profiles

Now suppose all labels binary. At each curve $i$ take finitely many angular sites
$$
        g_{x,i}(s_i(w)+\beta+\alpha j_{i,r}),\qquad
        j_{i,r}/\sqrt x\to a_{i,r}.
$$
The common phase $\beta$ may vary arbitrarily. Under uniform real $w$ the finite lists **converge jointly to independent copies, one per curve, of the RP colored process**, evaluated at their own $a_{i,r}$. Within one copy the colors are shared according to coalescence at time 1, using variance rate $1/(4d^3)$ and mean $h_i$. This is independence of the lists as random vectors, allowing repeated limiting sites within any list.

We give the grouped version of (4). Let $W_{i,r}$ be coalescing Brownian motions of this variance from the $a_{i,r}$, independent between lists. With $b,\Delta,Y,b_*$ as in §1, let $H_i$ be the product of the list on curve $i$. Take
$$
 P_i(w)=\mathbb E_W\prod_r g_{Y,i}
  \left(s_i(w)+\beta+b_*+\alpha
          \lfloor\sqrt x\, W_{i,r}(1-\Delta)\rfloor\right).        \tag{6}
$$
Then (4) holds with these products and $P_i$. Indeed in the discrepant cell and maximal-rank argument keep just the original $m$ derivative rows, one per curve. The torus coupling transfers the entire collection with the same surrogate input per curve before multiplication by the different angular factors. Its proof uses only a fixed finite union over rounding costs and delays. The brackets between different curves vanish as before. The arguments give the estimates for every partial sum by summing the absolute block errors and accounting for one partial block. The different-copy estimates in RP §2.2 apply also between corresponding rows.

Within a curve and copy the surrogate real inputs have exactly the form $3^{j_r}2^{-p_r}U$ with the **same** real $U$, and the $p_r$ all use the same additive phase in their floors. At common time $l$ use delays $p_r-e_i$, $e_i$ the binary power removed from row $B_i$ in R §2. Thus the charge differences at equal common times have centered initial positions $d(j_r-j_{r'})+o_{\Pr}(\sqrt x)$ in the sense of RP §2. The delay adjustment $e_i$ cancels. For the absolute positions subtract the common deterministic correction within this list, equivalently work with $j_r$ plus the centered count fluctuations divided by $d$ at individual time $T_*$. Initial and terminal omissions of $o(y)$ centered increments cost $o_{\Pr}(\sqrt x)$ for $y\asymp x$. The same angular factor before removal lies in a fixed compact subinterval of $(0,\infty)$. At any common time after activation the real linear terms cancel identically from
$$
                X_{r'}(l)-3^kX_r(l),\qquad
          k=j_{r'}-j_r+q_{r'}(l-p_{r'}+e_i)-q_r(l-p_r+e_i),
$$
where $X_r$ is the current integer state and $q_r$ counts odd steps. This cancellation uses the common $U$, including its whole additive term. The pair therefore satisfies the lattice bound and the normalized offset bound of RP §2.1, using the odd row of R §2 as the source of fresh fair bits. If some delays exceed $y^{2/3}$ we omit the first $\max_r(p_r-e_i)+\lceil y^{2/3}\rceil=o(y)$ dates in that lattice estimate.

Apply the driver removal and martingale limit of RP §3, allowing removals only within a curve and copy. Conditional on the bits already exposed, any such pair at a small gap uses a common fresh suffix with odd stride, so the short burn and merger estimate there applies. This proves the required empirical count law for joint boxes. Following §1.2 and RP §§4–5 now proves (6) in (4) by Brownian scaling and the Markov property over finitely many steps. Initially equal rescaled sites and rounding of intermediate positions are treated as in RP §5, by the local single-rotation bound and Brownian continuity. All comparisons are uniform for rescaled sites in compact sets, by passing to convergent subsequences if necessary. In particular a common addition and the deterministic phases are undone or accumulated as in §1.3, since Brownian motion and merger are translation invariant within each list.

To conclude the unconditional joint limit, take $b=\Delta/2$ in this grouped projection. For the survivors of each attachment pattern at time $1-\Delta$ use RP §5. Their positions have subprobability densities converging in $L^1$ to those at time one. The box approximation and RP (3) used there work unchanged since each $s_i(w)$ has bounded density modulo one, including under any translation. Thus (6) tends in integrated absolute error to $\mathbb E h_i^{K_i(1)}$, where $K_i(1)$ counts its survivors at time 1, in the successive limits $x\to\infty$ and $\Delta\downarrow0$. This proves the assertion by taking all sublists.

The conditional result (3) also holds for the listed products $H_i$ on real cells, by (5) applied to each fixed realized phase of the finite list in (6) and telescoping.

## 4. Local fractions

Take the finite product $H_i$ at each curve as in §3, or products of indicators of any prescribed colors by inclusion-exclusion. The random variables
$$
                       \mathbb E[H_i\mid\mathcal B]
$$
converge jointly in law to **independent** limits. For each curve the $k$th moment of the limit is the probability of the prescribed colors in the following experiment.

* Start $k$ independent coalescing systems, each from the same list $a_{i,r}$. Evolve them independently to time $1-b$.
* Put all their positions together and evolve as a single coalescing system for another time $b$. Color each final survivor independently with mean $h_i$. Read back the colors at every original site of all $k$ systems.

For a general product of color indicators, positions whose colors disagree after identification give probability zero. The prescription extends to mixed moments for finitely many such products in a list, using the matching sites and color tests in each experiment.

Indeed by (4) and (5) with the finite-list changes, each displayed random variable differs in mean absolute error from (6), with the same color tests, by $o(1)$ in the successive limits $x\to\infty$, $\Delta\downarrow b$. For any product of powers of (6) take independent copies of the $W$ experiments within the expectation. Apply the unconditional result of §3 at height $Y$ with the new common phase $\beta+b_*$. The rescaled starting positions at that height converge to the first-stage positions divided by $\sqrt\Delta$. This application is for fixed realizations of the Brownian positions, followed by bounded convergence. Brownian scaling gives precisely the second stage above with $\Delta$ in place of $b$. Now let $\Delta\downarrow b$ by continuity of the finite Brownian laws. The resulting product of moment sequences proves the assertion by compactness and polynomial approximation.

In particular, with one site on each curve the integer cell means $\mathbb E[Y_i\mid\mathcal B]$ of the main theorem converge jointly to independent variables of the laws $P_{1-b,h_i}$ in [Local fractions](CollatzLocalFractions.md), (19a), by §1 and Brownian scaling. For $0<h_i<1$ these lie strictly between zero and one almost surely by (21) there. Together with (3), the **whole table** of joint color fractions in a random cell converges in law to a product of independent random Bernoulli distributions. For any sequence $\varepsilon_X\downarrow0$, all its entries are at least $\varepsilon_X$ in a fraction tending to one of the cells, by first testing against a fixed small closed neighborhood of zero. Weighting by the cell lengths or counting cells equally makes no difference to this last assertion by comparability.

For example, a counterexample to Collatz would imply $0<h<1$ for the indicator of reaching one, by the basin result cited in LF. For any fixed $0<\lambda<1$ and $0<c<1/2$, partition $[cN,(1-c)N]$ into intervals of lengths comparable to $N^\lambda$. Then almost every such interval, in the sense just given, would contain at least $\varepsilon_N N^\lambda$ representations $N=n+(N-n)$ with $n$ in the interval and **each** of the four prescribed pairs of outcomes, for every $\varepsilon_N\downarrow0$.

## 5. Complete critical windows

Let $f_i$ be binary with $0<h_i<1$. Fix widths
$$
        \frac{\log_2D_i}{\sqrt x}\longrightarrow A_i\in(0,\infty),
      \qquad Z_i=\prod_{0\le j<D_i}
           (1-f_i(\lfloor X\phi_i(n/X)\rfloor+j)).
$$
Thus $Z_i=1$ detects a missed block. Under (1),
$$
                 \mathbb E\prod_i Z_i\longrightarrow
                    \prod_i \Psi_{h_i}(A_i/(\kappa-\alpha))          \tag{7}
$$
in the notation of [Critical sets](CollatzCriticalSets.md), CS. The conditional independence (3) holds for the $Z_i$ as well. Their cell means converge jointly to independent random variables, with the moment prescription of §4 for all-zero tests, taking dense dyadic grids on intervals of lengths $A_i/(\kappa-\alpha)$. The placement of each such interval is immaterial. Single sites can be mixed in, as separate curves.

Here is the transfer. First use $N_i=\lfloor X\phi_i(w)\rfloor$ as anchor with continuous $w$. A shift by a bounded integer changes $Z_i$ at $O(1+X/D_i)$ anchors. Indeed each run of zeros of length at least $D_i$ contributes at most two boundary changes of the unit-shift comparison, and the range of anchors is $O(X)$. Thus the switch of sample costs $o(1)$ even for cell tests by §1. The marginal probability of $Z_i=1$ tends to the corresponding factor in (7) by CS (2) on integer prefixes. To see this, use differences of prefixes through fixed multiples of $X$, then approximate the bounded continuous density of $\phi_i(w)$ on its range by step functions.

Take a common $m=\max_i\lceil44\log D_i\rceil$ and put $y=x-m$. We compare $Z_i$ to a finite angular test at height $y$. Suppress $i$ temporarily, writing $N,D,A,\phi$, and put $a=\log_2 D$. For any fixed dyadic grid of points $u\in[0,A/(\kappa-\alpha)]$ take
$$
                j_u=\left\lfloor\frac{m-a}{2d}+\sqrt x\,u\right\rfloor.
$$
With probability tending to one there is, simultaneously for each $u$, a member of the block whose $m$-step odd count $q$ satisfies
$$
                       q=dj_u+o(\sqrt x)
$$
in probability. Choose these members by the first $m$ bits. Indeed CS §5 gives this with $m_i=\lceil44\log D_i\rceil$ in place of $m$. Extend the selected paths by $m-m_i$ steps with fresh bits, under a uniform binary source, to add $(m-m_i)/2+o_{\Pr}(\sqrt x)$ odd counts. The same estimates hold for $N$ by domination of its law by $C/X$ per integer in $[1,CX]$ and complete periods. For a single site treated instead of a block set $a=u=0$ and use the binomial law directly.

After $m$ steps a selected state is $3^q V+c$, where $V=\lfloor N/2^m\rfloor$ and $c$ is fixed by the prefix with $|c|\le e^{O(\sqrt x)}$. Compare to
$$
     \left\lfloor 2^{y+\{s(w)+\alpha j_u\}}\right\rfloor
             =\lfloor3^{j_u}2^{-p}V\rfloor+O(1),
      \qquad p=\lfloor s(w)+\alpha j_u\rfloor .
$$
There are a bounded number of possible $p$ and integer offsets. Use each as fixed before taking a union. With fresh bits of $V$ the charge gap after $p$ steps of the selected state relative to the reference is $q+\operatorname{Bin}(p,1/2)-j_u=o_{\Pr}(\sqrt x)$, since $p=\alpha j_u+O(1)$. Here the reference has yet to take any steps. The normalized offset is at most $e^{O(\sqrt x)}$, by the affine formulas after cancellation of the remaining suffix. Burn a further $C\sqrt x$ fair steps and use the pair bound for $\lfloor x/8\rfloor$ steps as in CS §3. This proves agreement of the labels with probability tending to one by the same marginal domination. Consequently $Z_i=1$ implies that all the corresponding angular tests are zero, outside an event of probability $o(1)$.

The latter all-zero probability tends by §3 to the finite-grid probability. As we refine the grids this decreases to $\Psi_{h_i}(A_i/(\kappa-\alpha))$, exactly the limiting marginal probability of $Z_i=1$. Thus the all-zero products on the grids approximate $Z_i$ in mean absolute error in these successive limits. This avoids a simultaneous comparison over the many original members of the block.

Apply §§3–4 to the grids at height $y$, with cell lengths $2^{-b y+o(y)}$. This harmless variation is allowed throughout §§1–4. In (5) specifically, replace $bx$ by the actual negative binary log of a cell length, using the same derivative bounds and bounded comparability. Here a common comparison length $X^{-b}$ works. The limiting angular positions in each grid are a translate of the stated sites, since $m/\sqrt x$ has a limit and $y/x\to1$. Brownian translation invariance removes this shift. Passing to the limit in every finite product and cell moment gives (7), (3) for the $Z_i$, and the claimed joint law by the same bounded-product estimate as in §4.

## 6. Local scarcity and abundance of missed blocks

Let $R$ have one of the limiting cell laws in §5 with mean parameter $0<h<1$, width parameter $A>0$, and write $\lambda=1-b$. Then the law of $R$ is absolutely continuous with density bounded below almost everywhere on every compact subinterval of $(0,1)$. In particular its support is $[0,1]$. Moreover
$$
 \begin{aligned}
   \lim_{\zeta\downarrow0}
          \frac{-\log\Pr(R\le\zeta)}{\sqrt{\log(1/\zeta)}}
         &=2\sqrt{2\lambda/b}\,\chi(h),\\
   \lim_{\zeta\downarrow0}
          \frac{-\log\Pr(R\ge1-\zeta)}{\sqrt{\log(1/\zeta)}}
         &=2\sqrt{2\lambda/b}\,\chi(1-h),
 \end{aligned}                                                       \tag{8}
$$
with $\chi$ of Local fractions (26)–(28). These constants are independent of $A$ at every fixed $A$. The limit on cells is always taken first. In particular the fractions realizing each joint pattern of hits and misses are at least $\varepsilon_X$ in a proportion tending to one of all the cells, for any $\varepsilon_X\downarrow0$, by (3). When the label indicates reaching one and a counterexample exists, almost every power-width cell would therefore contain complete runs of failures of the stated critical length, starting at a proportion exceeding $\varepsilon_X$. The converse obstruction concerns the abundance of these runs, without a bound forcing their absence.

### 6.1. A conditional representation

Scale the spatial coordinates to work with standard Brownian motions. The initial interval now has length $L=2d^{3/2}A/(\kappa-\alpha)$, and we center it at zero.

Use the stationary point process and Brownian duality in the final section of Local fractions, now at time $b$, i.e. dilate its time-one process by $\sqrt b$. Independently mark each complementary interval good with probability $1-h$. Write $C(u)$ for its indicator, assigning arbitrary binary values at the boundary points. For a finite dyadic grid $G$ including both endpoints let $S_G$ be the set of particle positions after coalescing from $G$ through time $\lambda$, independently of $C$. Put
$$
 R_G(z)=\mathbb E_{S_G}\prod_{u\in S_G} C(z+u),\qquad
 R_*(z)=\lim_G R_G(z).
$$
The functions decrease along nested refinements by consistency. The arrival points have nonatomic marginals, so the boundary convention is harmless. By duality $R_G(0)$ has the cell law for this grid. Indeed taking powers uses independent first-stage experiments, while sampling the same field $C$ reproduces exactly the second stage of §4 by duality and independent coloring. Thus $R_*(0)$ has law $R$. The process $R_*$ is stationary.

### 6.2. Analyticity by translating every particle

For a fixed realization of $C$ we show $R_*$ is the restriction of an entire function, with uniform bounds on compact sets depending only on $L,\lambda$. Run the coalescing system with independent Brownian drivers $B_i$ and retain the least index at each merger. Let $K(t)$ count distinct particles and put
$$
   M=\sum_i\int_0^\lambda\mathbf1_{\{i\text{ active until }t\}}\,dB_i(t),
   \qquad J=\int_0^\lambda K(t)\,dt.
$$
The quadratic variation of the indicated martingale at the terminal time is $J$.

For each $a\ge0$ we have $\sup_G\mathbb E e^{aJ}<\infty$. At fixed $t>0$, [Negative gaps](CollatzNegativeGaps.md), §§1–2, gives
$$
       \mathbb E e^{s K(t)}
               \le \exp\left(s+(e^s-1)L/\sqrt{\pi t}\right)
               \qquad(s\ge0)
$$
by time scaling and the linear upper bound for the error function. Apply Jensen to $aJ$ inside the exponential with probability density $1/(2\sqrt{\lambda t})$ on $(0,\lambda)$. The displayed bound at $s=2a\sqrt{\lambda t}$ is uniform in $t$.

For real $z$ put $c=z/\lambda$. Then
$$
          R_G(z)=\mathbb E_{S_G,B}
           \left[e^{cM-c^2J/2}\prod_{u\in S_G} C(u)\right].        \tag{9}
$$
Indeed adding common drift $c$ to every active driver translates all particle positions at time $t$ by $ct$, without changing the collision times. Girsanov's formula with the active indicators gives (9), with bounded integrands at each fixed grid. For every $a\ge0$ the expectations $\mathbb E e^{a(|M|+J)}$ are uniformly bounded over the grids, by Cauchy–Schwarz using the mean-one exponentials $e^{\pm 2a M-2a^2J}$ and the preceding bound on $J$. Thus (9) is entire in $z$, with uniform bounds on every compact disk. Local uniform convergence to an entire function follows by normal families and uniqueness from convergence on the real axis. The derivative on the whole real axis is bounded by a deterministic constant by applying the same disk bound to translates of $C$.

Almost surely there are arbitrarily long intervals of either constant color up to their boundary points, by the argument in Local fractions. Evaluate $R_*$ at their centers. All points of $S_G$ lie between the two endpoint arrivals, whose marginal tails tend to zero uniformly in $G$. Thus $R_*$ has supremum one and infimum zero on the positive half line. Its derivative has only isolated zeros. Stationarity and local inversion as in that note prove absolute continuity of $R$. Explicitly one may evaluate $R_*$ at an independent uniform point in $[0,N]$ for any $N$. Almost surely every null set has null preimage there. Given any compact subinterval of $(0,1)$ take $N$ large enough that with positive probability its whole range is covered on $[0,N]$. On this event the Lipschitz bound above lower bounds the lengths of preimages by a fixed multiple of the measures of all Borel subsets of that subinterval. This gives the claimed lower bound for the density.

### 6.3. Endpoint constants

Write $P_t=\int C(u)\varphi_t(u)\,du$ for $\varphi_t$ the centered Gaussian density of variance $t$. Thus $P_t$ has the law $P_{t/(b+t),1-h}$ of Local fractions. For $0<2\epsilon<\lambda$ there is a constant $c_\epsilon>0$ with
$$
                     c_\epsilon P_{\lambda-2\epsilon}
                         \le R_*(0)\le P_\lambda .
$$
The upper bound uses the midpoint of the grid. For the lower bound, with positive probability independent of the grid both endpoints have met by time $\epsilon$ and the common position then lies in $[-1,1]$. This follows from reflection and the Gaussian law after meeting. Then every particle is at that same position by order. The endpoint density after the remaining time, from any such position, dominates a positive constant times $\varphi_{\lambda-2\epsilon}$, by the strictly larger variance. This proves the inequality. Local fractions (27) and the tail statement there, followed by $\epsilon\downarrow0$, give the first limit in (8).

For the second limit $\mathbb E R^k\le\mathbb E P_\lambda^k$. Conversely with $R_k=(1+\epsilon)\sqrt{2\lambda\log k}$, with probability $1-o(1)$ all arrivals from $k$ independent first stages lie in $[-R_k,R_k]$, uniformly in the grid, by the Gaussian union bound on their endpoint particles. Given these arrivals, the probability all are good is at least $q_{1-h}(2R_k/\sqrt b)$ of Local fractions (26), by consistency and Brownian scaling. Thus
$$
           \mathbb E R^k\ge (1-o(1))q_{1-h}(2R_k/\sqrt b).
$$
Let $\epsilon\downarrow0$ after $k\to\infty$. Equations (26)–(27) there show that $-\log\mathbb E R^k$ has the second constant in (8) on division by $\sqrt{\log k}$. Passing to probabilities uses $k=\lfloor1/\zeta\rfloor$ for the upper bound from $\Pr(R\ge1-\zeta)\le (1-\zeta)^{-k}\mathbb E R^k$ and $k=\lceil\zeta^{-1}\log(1/\zeta)\rceil$ for the lower bound from $\Pr(R\ge1-\zeta)\ge\mathbb E R^k-(1-\zeta)^k$, proving (8).
