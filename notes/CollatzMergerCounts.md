# A local moderate-deviation law for the common count at a Collatz merger

Use [Critical law](CollatzCriticalLaw.md), CL, [Early range](CollatzEarlyRange.md), ER, and [Fair pairs](CollatzFairPairProof.md), FP. The balanced merger time $T_D$ for $D$ consecutive starts from a uniform binary anchor is the first shortcut time when all states and odd-input counts agree. Continue after visits to one. Let $Q_N$ be the anchor's count at time $N$. These events through $N$ can equivalently be counted on any complete binary period of size $2^N$. Write
$$
 a=\log_2 D,\quad \alpha=\log_2 3,\quad d=1-\alpha/2,\quad
 \Gamma_0=\frac{d}{\kappa-\alpha},\qquad
 A=-\frac12,\quad B=\Gamma_0-\frac12,
$$
where $\kappa>1$ solves $\kappa\log\kappa-(\kappa-1)\log(\kappa-1)=\log3$ by [Full entropy](CollatzFullEntropy.md). Unmarked logarithms are natural.

## 1. The exact atom

Assume throughout
$$
                     \sqrt N\ll a\ll N
            \quad\text{in the strict sense}\quad
                a/\sqrt N\to\infty,\qquad a/N\to0 .
$$
Set
$$
 I(z)=2(z-A)_+^2+2(B-z)_+^2,\qquad
 I_\tau(z)=\inf_{y\in\mathbb R}
       \left(\frac{I(y)}{\tau}+\frac{2(z-y)^2}{1-\tau}\right)
                     \quad(0<\tau<1),
       \qquad I_1=I.
$$
**Theorem 1.** For each fixed $0<\tau\le1$ and integers $q$ with $z=(q-N/2)/a$ in any fixed compact interval,
$$
 \Pr(T_D\le\lfloor\tau N\rfloor,\ Q_N=q)
        =\frac1{\sqrt N}
           \exp\!\left[-\big(I_\tau(z)+o(1)\big)\frac{a^2}N\right].
                                                                    \tag{1}
$$
Thus for a uniform parity word conditioned on its exact count $q$ the negative log merger probability divided by $a^2/N$ equals $I_\tau(z)-2z^2+o(1)$, by Stirling's inequalities. The factor $N^{-1/2}$ in (1) is relevant even when $a^2/N$ diverges more slowly than $\log N$.

The minimum of $I$ occurs at $\bar z=(A+B)/2$ and is $\Gamma_0^2$, the exponent in ER §5. In particular prescribing the ordinary half count costs a strictly larger exponent $I(0)$. For $z$ outside $[A,B]$, only the further extreme pays in $I(z)$. A control on that single extreme sweeps the block and can continue with the same bias after fusion. For interior counts both extremes must move and the optimal first-order biases on holds and moves generally differ.

## 2. An upper bound retaining the atom factor

We first take $\tau=1$. Use $M=\lceil44\log D\rceil$. By ER (1) and the Hausdorff conclusion there, for any fixed $\epsilon>0$ outside probability $\exp(-\Omega_\epsilon(a))$ the minimum and maximum of the centered counts at $M$ are respectively at most $(A+\epsilon)a$ and at least $(B-\epsilon)a$. This exceptional probability is negligible even compared with $N^{-1/2}\exp(-C a^2/N)$ for fixed $C$. Select a pair at these two extremes by the known prefix.

We need an elementary local estimate. If the conditional probabilities of one for a sequence of $l$ bits differ from $1/2$ by at most $u$, their sum has every atom bounded by
$$
                        O(l^{-1/2}+u).                            \tag{2}
$$
This holds even if the probabilities use the entire past. To see this let $f_j(s)$ be the maximal probability of producing sum $s$ in $j$ remaining bits. Then $f_0=\mathbf 1_{\{0\}}$ and
$$
         f_{j+1}(s)=\tfrac12(f_j(s)+f_j(s-1))
                            +u|f_j(s)-f_j(s-1)|,
$$
taking $u\le1/2$. The functions are symmetric about $j/2$ and unimodal by induction, since the recursion is nondecreasing in each input and the middle values respect the symmetry. Their $\ell^1$ first differences have norm twice $m_j=\max_s f_j(s)$. Iterate the recursion using the fair binomial kernel on each source term. Its maximum after $i$ steps is $O((1+i)^{-1/2})$. Thus
$$
          m_j\le C/\sqrt{1+j}+Cu\sum_{i<j}m_i/\sqrt{j-i}.
$$
Since $\sum_{i<j}((1+i)(j-i))^{-1/2}=O(1)$, induction gives $m_j\le2C/\sqrt{1+j}$ as long as $u\sqrt{1+j}$ is bounded by a sufficiently small absolute constant. Apply this to the last $\min(l,\lfloor c/u^2\rfloor)$ bits, with trivial bounds for larger $u$ and the usual interpretation at zero. This proves (2).

Let $X_t,Y_t$ be the two selected paths' parity bits minus $1/2$ after the prefix. Use the same pair through the whole remaining interval, even after changes of order or a merger. Both signs are fair given the past and $\chi_t=4X_tY_t\in\{-1,1\}$ is predictable. By the upper estimate on the number of moves in CL §6,
$$
                \sum_t\chi_t\ge-\epsilon N
$$
except with probability $\exp(-\Omega_\epsilon(N))$ uniformly in the prefix. This uses the raw kernel throughout, as in the block argument there, with a move meaning different parities.

Put $u=4(z-A)_+ a/N$, $v=-4(B-z)_+ a/N$. Tilt the conditional law at every step by the exponential of $uX_t+vY_t$ divided by its conditional mean. The log normalizer is
$$
       \log\cosh((u+\chi_t v)/2)
           \le (u^2+v^2+2uv\chi_t)/8 .
$$
Thus off the last exception its sum is at most $N(u^2+v^2+2\epsilon |uv|)/8$, since $uv\le0$. On the required event both selected counts at $N$ equal $q$. Therefore
$$
   u\sum_t X_t+v\sum_t Y_t
           \ge a\big(u(z-A-\epsilon)+v(z-B+\epsilon)\big).
$$
Subtracting the normalizers gives a log likelihood relative to fair bits at least $(I(z)-O(\epsilon))a^2/N$ there. Under the tilted law the first selected path's conditional bit probabilities differ from $1/2$ by $O(a/N)$. By (2) the probability that its count equals $q$ is $O(a/N)$, including the selected prefix. Converting back to fair mass costs the negative exponential of the log likelihood bound. Since $\log(a/\sqrt N)=o(a^2/N)$, letting $\epsilon\downarrow0$ proves the desired upper bound.

## 3. A two-bias control

Here is the band lower bound from which we shall recover exact atoms. For a prescribed fixed $z$ and $\epsilon>0$,
$$
 \liminf\frac N{a^2}
       \log\Pr\!\left(T_D\le N,\
             |Q_N-N/2-za|<\epsilon a\right)\ge-I(z).              \tag{3}
$$
Use first the fair preparation in CL §6. With probability tending to one the extreme centered counts at $M$ are $Aa+o(a),Ba+o(a)$ by ER. Also all paths have crossed the slope threshold by $M$ with probability tending to one. At $t_1=o(N)$ after the additional fair sorting as in CL, we have $m=O((a/\sqrt N)(\log N)^2)$ remaining representatives and each pair has normalized offset at most $N^{30}$. The two centered extremes are still $Aa+o(a),Ba+o(a)$, by the simultaneous binomial deviations in that preparation. Work conditionally on such prefixes.

Take a fixed small $\delta>0$ and write
$$
   u=(z-A)_+,\qquad v=(B-z)_+,\qquad
   \theta=(1+\delta)(u+v)a/N,\qquad
   \xi=(1+\delta)(u-v)a/N.
$$
Use CL §3's interruptions, fair on all pauses. At an active move choose the sign decreasing the gap with probability $1/2+\theta$. On an active hold the two extreme bits agree. Choose their common bit to be one with probability $1/2+\xi$. The biases tend to zero, and $\theta\ge|\xi|$. After fusion use fair bits when $A\le z\le B$. For $z>B$ or $z<A$ continue instead with probability $1/2+\xi$ of an odd input at the common state.

Let $H$ be the number of active steps, $J$ the number of active moves and $P$ the total number of paused steps, stopping at fusion or at time $N$. In probability under the changed law,
$$
                  P=o(a),\qquad J=H/2+o(N).                       \tag{4}
$$
These are the estimates in CL §6, now including the bias on holds. We detail why they continue to hold.

* The conditional square-root contraction coefficient at each pair increases by $O(\theta)=o(1)$ relative to the fair bound. The offset cutoffs and fair pause estimates are unchanged, so $\mathbb E P=O(m\log N)=o(a)$ and the expected number of pauses is $O(m)$.
* In the stationary comparison of CL §4 for the raw active pair, averaged transition errors increase by $O(\theta)$ on each bounded cylinder test. Every limiting occupation measure normalized by $N$ thus remains stationary for the **fair** kernel. In the segment bound for the expected time to the next move we may use $w(i)=6+\nu_2(i)$ at positive gap $i$. Indeed while the offset valuation is at least $\nu_2(3^i-1)$, one branch at each hold drops it to one below this threshold.
This branch has conditional probability at least $1/3$ eventually. Below the threshold the valuation decreases to zero deterministically and the next step is a move. Use $\nu_2(3^i-1)\le 2+\nu_2(i)$.
* The exclusion of level zero in the limiting occupation uses the same potential as in CL §6. Explicitly, for $p=1/2+\theta$, take $V(0)=0$ and
$$
 V(i)-V(i-1)=p^{-1}\sum_{j\ge0}
    ((1-p)/p)^j\,w(i+j)\mathbf1_{2^h\mid i+j,\ i+j\le N}.
$$
The expected drop at a move is $w(i)\mathbf1_{2^h\mid i}$. A hold makes no change. The potential bounds there become
$$
  V(g)\ll (1+h)2^{-h}\theta^{-1}(g+\theta^{-1}),\qquad
  \max_i |V(i)-V(i-1)|\ll \theta^{-1}+\log N .
$$
The initial range $g$ is $\Gamma_0 a+o(a)$ and $\theta\asymp a/N$. Thus the expected time divided by $N$ at active levels divisible by $2^h$ is $O((1+h)2^{-h})+o(1)$ as in CL. Indeed the potential errors of pauses are $O(\mathbb E P(\theta^{-1}+\log N))=o(N)$, and interrupted segments cost $O((1+m)\log N)=o(N)$. This excludes level zero on sending $h\to\infty$. By the fair stationary classification used there, the limiting move fraction is one half relative to active mass, proving (4). The fair classification can also be obtained from [Stationary offsets](CollatzStationaryOffsets.md) Theorem 1.

The range changes only at moves and pauses, with conditional mean change $-2\theta$ at moves. The centered midpoint of the extremes has zero change on moves and mean change $\xi$ on holds. Bounded martingale fluctuations are $O_{\Pr}(\sqrt N)=o_{\Pr}(a)$.
Consequently the range at stopping is
$$
                       \Gamma_0 a-\theta H+o_{\Pr}(a).
$$
Since $u+v\ge \Gamma_0$, a timeout without fusion would force a strictly negative limit bound on the normalized range. Thus fusion has probability tending to one and $H/N$ converges to $\Gamma_0/((1+\delta)(u+v))$.

For $A\le z\le B$ the resulting centered count including the fair continuation is
$$
       \bar z a+\xi H/2+o_{\Pr}(a)=za+o_{\Pr}(a).
$$
For $z>B$ the lower extreme itself uses probability $1/2+\theta$ of an odd input at every active step and this continues after fusion, so the centered count at $N$ is $(z+\delta u)a+o_{\Pr}(a)$. For $z<A$ the analogous statement following the upper extreme gives $(z-\delta v)a+o_{\Pr}(a)$. Choose $\delta$ small enough for (3).

The conditional log likelihood increments at bias $b$ have mean $2b^2+O(b^4)$ and variance $O(b^2)$, so the centered sum is $O_{\Pr}(a/\sqrt N)=o_{\Pr}(a^2/N)$. In the interior case including endpoints the total mean cost along the path is at most
$$
                N(\theta^2+\xi^2)+o_{\Pr}(a^2/N)
$$
by (4). In the exterior case the same holds because $\theta^2=\xi^2$. This bound equals $((1+\delta)^2 I(z)+o_{\Pr}(1))a^2/N$. Restrict to successful words satisfying the count condition and the likelihood upper bound. They have changed-law mass tending to one, proving (3) by transfer to fair mass and then $\delta\downarrow0$.

## 4. Local recovery and an earlier deadline

To recover exact counts, let $q$ vary with $(q-N/2)/a\to z$. First use (3) with horizon $N'=\lfloor(1-\eta)N\rfloor$ for a fixed $0<\eta<1$.
After merger the remaining common parity stream is fair. For each retained count $q'$ with $|q'-N'/2-za|<\epsilon a$, Stirling gives uniformly
$$
     \Pr\{\operatorname{Bin}(N-N',1/2)=q-q'\}
       \ \gg_\eta N^{-1/2}
          \exp\left[-(2\epsilon^2/\eta+o(1))a^2/N\right].
$$
Indeed the deviation from the mean is at most $(\epsilon+o(1))a=o(N)$, and the quartic term in the log estimate is $o(a^2/N)$. Therefore the liminf of the log of the left of (1) multiplied **inside** the log by $\sqrt N$, and then divided by $a^2/N$, is at least $-I(z)/(1-\eta)-2\epsilon^2/\eta$ for $\tau=1$. Send $\epsilon\downarrow0$ and then $\eta\downarrow0$. This proves (1) at $\tau=1$, uniformly on compact sets by a subsequence argument.

For $0<\tau<1$ sum over the anchor count $q'$ at $N'=\lfloor\tau N\rfloor$, using (1) for fusion there and the independent fair binomial atom for the remaining $N-N'$ steps. On a compact range of $y=(q'-N'/2)/a$ the summands are
$$
      N^{-1}\exp\left[-\left(\frac{I(y)}\tau+
                       \frac{2(z-y)^2}{1-\tau}+o(1)\right)a^2/N\right].
$$
The $O(a)$ terms incur a negligible $\log(a/\sqrt N)$ in the normalized log upper bound. For a lower bound use $\lfloor\sqrt N\rfloor$ consecutive terms near a minimizer. The remaining tails $|y|>K$ cost at most $O_\tau(N^{-1/2})\exp(-2K^2 a^2/N)$ by the unconditioned first binomial tail and the maximum of the last binomial mass. Taking $K$ large proves (1).

## 5. Common first arrivals in moderate bands

Use the setup of [Prefix coverage](CollatzPrefixCoverage.md) with [uniform residues](CollatzUniformResidue.md), UR, and the first-visit limits [Gaussian clocks](CollatzGaussianClocks.md), GC, and [Exact clock](CollatzExactClock.md), EC. This application, unlike the binary-period law, uses the Subspace Theorem through UR.

Let $x=\log_2 X$, $a=\log_2 D$ with $a/\sqrt x\to\infty$, $a/x\to0$. Fix $\rho\in(0,1)$ and $\eta>0$, put $N=\lfloor\rho x\rfloor$, and optionally prescribe any residue of the anchor modulo an odd $b$ supported on a fixed finite set of primes, with $b\,2^N\le X^{1-\eta}$. Fix $z\in\mathbb R$, $l<u$, and put
$$
       c=3/(2d),\qquad \sigma=(1+\alpha)/(2d^{3/2}).
$$

**Corollary.** In the band of ordinary times
$$
   cx+\frac{1+\alpha}{d}za+[l,u]\sigma\sqrt x                    \tag{5}
$$
there are $\gg\sqrt x$ different times, each shared as the **first** visit to one by all members of at least
$$
     \frac{X}{b\sqrt x}\,
        \exp\left[-\left(I(z)/\rho+o(1)\right)a^2/x\right]          \tag{6}
$$
synchronized runs of length $D$ anchored in the chosen class in $[X,2X)$. Count runs by anchor. At each such time one can require the same shortcut time and odd count as well. All selected runs have balanced fusion by $N$.

Indeed take the binary prefixes merging by $N$ with $|q-N/2-za|\le\sqrt N$. Summing (1) gives total prefix probability
$$
        \exp\left[-\left(I(z)/\rho+o(1)\right)a^2/x\right].
$$
Each prefix jointly with the odd residue occurs $(1+o(1))X/(b\,2^N)$ times by counting complete periods. For each such joint class UR (9) compares the actual law of ordinary first time at one in TV up to $o(1)$ with that on the octave $[Y,2Y)$ shifted by $N+q$, where
$$
      Y=3^q2^{-N}X,\qquad
      y=\log_2 Y=x-dN+\alpha(q-N/2).
$$
Here and below the comparison has a separate symbol on nonarrival. All members stay above one through $N$ since $X/2^N\to\infty$ and no step more than halves. Therefore if the anchor eventually reaches one, so does the whole run synchronously at both first times.

For the shifted reference law,
$$
      N+q+cy=cx+\frac{1+\alpha}{d}(q-N/2),\qquad
                   y/x\to1-d\rho>0 .
$$
Thus (5) has mass bounded below uniformly over the retained prefixes by GC, applied to the difference of the prefix laws at $2Y,Y$. In these Gaussian units the endpoints remain bounded with separation bounded below, and the density of visiting one is positive. By EC (2), each finite reference atom has mass $O(1/\sqrt x)$. The same lower bound on band mass and upper bound on atom mass hold for the mixture of reference laws over the selected prefixes.

The corresponding actual mixture is still within $o(1)$ in TV. Since the band has $O(\sqrt x)$ integers, removing all actual atoms smaller than $c_1/\sqrt x$ for sufficiently small fixed $c_1>0$ leaves positive mass bounded away from zero, also under the reference mixture. There are therefore $\gg\sqrt x$ remaining times. This yields (6), absorbing fixed positive factors into the exponent since $a^2/x\to\infty$. One may remove the final $D$ anchors from the octave at negligible cost because $D=X^{o(1)}$ and $X/b\ge X^\eta$.

Finally at a fixed ordinary first time on this octave the odd count is unique by [Simple correction](CollatzSimpleCorrection.md) §3, as in Prefix coverage §3.
