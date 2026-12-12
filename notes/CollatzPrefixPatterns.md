# Joint Collatz patterns after revealing low and high digits

Use the shortcut map $T$ and binary invariant labels $f_i$ with natural means $h_i$. Put
$$
           \alpha=\log_2 3,\qquad d=1-\alpha/2,\qquad
           \mathcal S=\{2^u3^v:u,v\in\mathbb Z\}.
$$
We prove that any fixed positive proportion of the binary digits left free at the **top** of the input suffices to get asymptotic independence of nonresonant integer linear tests, in mean over the other digits. Equivalently, one can condition on any fixed proportion less than one of the initial shortcut parities. A fixed additional list of prime bases is allowed within the same total budget. For power-scale intervals one instead obtains an explicit distribution of the conditional frequencies. The profiles of entire critical blocks require a further shared first stage even when no high digits are revealed.

We use [Smooth curves](CollatzCurves.md), SC, and its references R, RP, AT, LF and CS. Section 3 gives the argument for both even and odd moduli. The use of the Subspace Theorem in §3 is ineffective.

## 1. Main results

Let $I$ be a compact interval of positive length and choose an integer $n$ uniformly in $XI$ for $X\to\infty$. Write $x=\log_2 X$. Fix nonzero integers $a_i$ with $a_i/a_j\notin\mathcal S$ for $i\ne j$. Take integers $c_i$ which can vary with $X$, with
$$
              N_i=a_i n+c_i\asymp X,\quad N_i>0
                          \qquad(n\in XI).
$$
Take any modulus $M$ supported on a fixed finite set of primes, including possibly two.

**Low digits.** For any $\epsilon>0$, if $M\le X^{1-\epsilon}$ then
$$
      \mathbb E\left|\mathbb E\left[\prod_i f_i(N_i)
                              \mid n\bmod M\right]-\prod_i h_i\right|
                          \longrightarrow0 .                      \tag{1}
$$
Taking all sublists gives mean convergence in total variation to the product Bernoulli law. In particular the limiting frequencies are unchanged under any further selection depending only on $n\bmod M$ with probability bounded away from zero. When $M=2^k$, the low digits are in bijection with the first $k$ parities by odd-stride lifting.

For example, if Collatz fails then the indicator of reaching one has mean $0<h<1$ by the basin result cited in LF. Among starts of comparable size, even after any such finite-prefix selection, the disagreement at $n,5n$ would have limiting density exactly $2h(1-h)$. The same holds at $n,N-n$ for $n$ in any fixed interior fraction of $[1,N]$, and by exhaustion also throughout $1\le n<N$, with $X=N$. This excludes a strategy of obtaining vanishing discrepancy by selecting special sums, fixed shifts, or common parity conditions of the indicated length and positive proportion. We do not prove that disagreement vanishes.

**Two ends.** Fix $0<b<1$. Partition $XI$ into cells of lengths comparable to $X^{1-b}$ and let $\mathcal D$ specify both the cell and $n\bmod M$. For $b=0$ take just one cell. Suppose
$$
     M\le X^{1-b-\epsilon},\qquad k=v_2(M),\qquad k/x\to\gamma.
$$
Set
$$
                  \lambda=1-\frac b{1-d\gamma}.
$$

Then
$$
 \begin{aligned}
    \mathbb E\left|\mathbb E[\prod_i f_i(N_i)\mid\mathcal D]
               -\prod_i\mathbb E[f_i(N_i)\mid\mathcal D]\right|&\to0,\\
    \left(\mathbb E[f_i(N_i)\mid\mathcal D]\right)_i
                  &\ \Longrightarrow\ (P_{\lambda,h_i})_i
                       \quad\text{independently}.
 \end{aligned} \tag{2}
$$
Here $P_{\lambda,h}$ is the local fraction law (19a) of [Local fractions](CollatzLocalFractions.md), with $P_{1,h}=h$. Thus (1) follows by subsequence compactness. In particular only the power of two in the modulus contributes to the correction in the time parameter. When $0<h_i<1$, almost every such cell and residue contains a positive fraction of each joint pattern, in the sense of any vanishing threshold as in SC §4. There is no assertion for every prescribed residue.

The general pattern law in §2 also covers products on critical blocks
$$
           Z_i=\prod_{j=0}^{D_i-1}(1-f_i(N_i+j)),\qquad
            \log_2 D_i/\sqrt x\to A_i>0,\quad 0<h_i<1 .
$$
Now the limiting conditional frequencies need not be deterministic even at $b=0$.

## 2. Three stages for critical blocks

Use the following experiment for mixed moments, each evaluated by finitely many replicas. A replica is an independent sample of $n$ given $\mathcal D$, with some specified color tests at the $N_i$ or tests $Z_i$. Use at most one test per $i$ in each replica, and fix the type of test (site or block) per $i$ across replicas. All Brownian motions have variance rate $1/(4d^3)$.

* Use independent experiments for different $i$. Within $i$ take one initial site for a single test, or a finite dyadic grid of the interval $[0,A_i/(\kappa-\alpha)]$ for the block test of CS. The position of each interval or site may be translated arbitrarily, with the same translation across its replicas.
* Run **one** coalescing system on this list for time $d\gamma$. Every replica using $i$ receives the same positions at this date.
* Run independent continuations for time $1-b-d\gamma$ in different replicas. Within each replica retain ordinary coalescence, with equal starting points moving together.
* Put the resulting positions of all replicas together in a single coalescing system for the final time $b$. At $b=0$ there is no further movement. Mark distinct final survivors by independent Bernoulli labels of mean $h_i$. Require the indicated color for a single site and zero everywhere for a block. Take the probability of fulfilling every requirement, then let the grids become dense by successive refinements.

**Pattern law.** The probability of the sampled tests converges to that of this experiment. In particular, in (2) one may replace any $f_i(N_i)$ by $Z_i$, using for its limiting cell law the moments from the experiment above. The independence across $i$ in the second line of (2) follows by taking in each replica just one $i$. The first line follows even in mean square by expanding its square, as each of the three terms before the signs and coefficient two uses two identical tests per $i$, with the same limiting expectation irrespective of how they are grouped into replicas. Existence and determinacy of the limiting cell laws follow by compactness and polynomial approximation on a cube.

For a single site the first movement is a translation of the common initial point. Remove it by translation invariance and rescale the remaining duration $1-d\gamma$ to one, yielding (19a) with exactly the parameter in (2).

## 3. Independent binary anchors after separation

We state the arithmetic needed for the second stage. Use $M=2^k m$, $m$ odd, and
$$
        U=3^J2^{-P}(u_0+M h),\qquad
       h\ \text{uniform among }H\ge 2^{\epsilon x/2}
                           \text{ consecutive integers}.
$$
Here $J\ge0,P$ are integers of absolute value $O(x)$ and $u_0$ is real. Take $t\asymp x$ with $100t<\epsilon x$ and suppose $P\ge k-o(x)$ and
$$
                H W\ge 2^{10t},\qquad
                  W=3^J2^{k-P}m .
$$
For the tests below, $U\bmod 2^t$ can be replaced by a variable with fresh fair binary digits above its first $l=(k-P)_+=o(x)$ integer digits. More precisely, we may couple it to such a variable with circular distance $\le2^{-t/2}$ except with probability $o(1)$. The lower digits and fractional part may have an arbitrary joint law, independent of the fresh digits.

Indeed if $P-k+t\le \log_2 H-t$ use complete periods modulo $2^{P-k+t}$. Their total boundary error is $O(2^{-t})$. The step after scaling by $2^{P-k}$ is an odd integer, giving the stated independence. Otherwise $N=P-k+t>\log_2 H-t>4t$. In this case the circle discrepancy of $U/2^t$ is $o(2^{-2t})$ using the following bounds.

* If $W<2^{-2t}$, use the Riemann sum on the full turns and bound the two incomplete ends by $O(2^t/(HW))$. The discrepancy is $O(2^{-3t}+2^t/(HW))$.
* Otherwise for $1\le a\le2^{3t}$, put $D=3^J m$. We have, for all large $x$,
$$
                         \|aD/2^N\|\ge 2^{-5t}.                    \tag{3}
$$
A nearest integer $q=0$ works directly. A violation with $q>0$ gives the two coordinates $(aD,q2^N)$. At infinity use their difference and their second coordinate, and at two, three and each prime of the fixed set use the coordinates, once per prime. The product is at most
$$
                  2^{N-5t}\cdot 2aD\cdot(2^N D)^{-1}
                     \le 2^{1-2t} .
$$
All heights are $2^{O(x)}$ and $t\gg x$. The $p$-adic Subspace Theorem in the form used in [Stride bound](CollatzStrideBound.md), §3, forces along any infinite sequence a fixed ratio on a subsequence. Since that ratio tends to one it must equal one, impossible as $D$ is odd and $a<2^N$. Now apply Erdős–Turán through $2^{3t}$. By (3) and geometric summation the discrepancy is $O(2^{-3t}+t2^{5t}/H)=o(2^{-2t})$.

See also [the residue estimate](CollatzTernaryResidue.md) §2 for the related progression argument. The discrepancy estimate couples to a uniform real by inverse distribution functions, even after rescaling to $[0,2^t)$, with error $o(2^{-t})$. The claim follows. This calculation works also for moduli with an extra odd factor $2^{o(x)}$, since the product bound only acquires that loss.

## 4. A common angular normalization

Trim each cell to have integral endpoints and length an integer multiple of $M$, costing $O(X^{-\epsilon})$ in the overall sampling law, including for any fixed number of replicas. To see this directly, couple the initial cell and residue on the event of no trimming, then use the loss of probability in this conditional class to bound the loss in each further draw. Equivalently every residue loses at most a bounded number out of $\gg X^\epsilon$ equally likely positions. With $L_C$ the trimmed length and $A_C$ the left endpoint, use real replicas
$$
       u_r=A_C+s+M h_r,\quad 0\le s<M,\qquad
                 0\le h_r<L_C/M ,
$$
where $s$ is continuous uniform and the $h_r$ are uniform integers, independent given the cell. The same $s$ is used throughout. Their integer parts are the required draws. The cell is sampled in proportion to its length, so each real marginal has density $O(1/X)$ and, apart from trivial trimming, ranges over the full interval $XI$.

For each curve write $s_i(u)=\log_2((a_i u+c_i)/X)$. By SC §1, we may start one site with
$g_{x,i}(s_i(u_r))$. For blocks use the finite grids of SC §5, initially at common height $x-V_0$ with $V_0=\max_i\lceil44\log D_i\rceil=O(\sqrt x)$ and integer indices $J_{irj}=O(\sqrt x)$ for grid points indexed by $j$. Here $g_{y,i}(s)=f_i(\lfloor2^{y+\{s\}}\rfloor)$. Single sites then also use the prescription in SC §5. If no blocks are present take $V_0=0$ and indices zero.

All approximations here are in mean absolute error on the marginal sampling law and hence suffice jointly by a finite union bound, letting the grids refine last. The $c_i/X$ may vary. Indeed the marginal input moves by $O(1)$ in rounding, its density is $O(1/X)$, and the comparison of the limiting block probabilities uses only uniformly bounded intervals with moving endpoints at scale $X$. Passing to convergent $c_i/X$ or squeezing the endpoints proves the same result. Within each $i$ keep identical initial indices in all replicas. One may supply the full list in every replica, ignoring unused sites in the final color test by consistency.

At a general height $y=x-V$ of the iteration we have indices, denoted individually by $J_i'$ with replica and grid indices temporarily suppressed, satisfying
$$
            V\in\mathbb Z,\qquad
              J_i'=V/(2d)+O(\sqrt x),\qquad J_i'\ge0 .
$$
Use the inputs
$$
        \left\lfloor 3^{J_i'}2^{-P_i}(a_i u_r+c_i)\right\rfloor,
                    \qquad P_i=V+\lfloor\alpha J_i'\rfloor .         \tag{4}
$$
These replace the corresponding octave-normalized angular labels $g_{y,i}(s_i(u_r)+\alpha J_i')$ with cost $o(1)$ in the integral for $y\asymp x$. The real inputs differ before flooring by a dyadic factor of bounded exponent, since $s_i$ stays bounded. For each of the boundedly many such exponents, use the marginal density bound $O(2^{-y})$ at scale $2^y$ and the fixed-shift comparison of LF §1. The advantage of (4) is that $P_i$ is independent of $u_r$.

## 5. One step of the joint projection

Fix
$$
           b<\Delta<b+\epsilon/2 .
$$
Split the depth from $V_0$ to $\lfloor d\gamma x\rfloor$ if $\gamma>0$, and from there to $\lfloor(1-\Delta)x\rfloor$, into finitely many integer increments $v\asymp x$ each less than $d\min(\epsilon,\Delta-b)x/1000$, each with a limiting ratio to $x$. For $\gamma=0$ omit the first part and start the second at $V_0$. Use $D=\lfloor v/d\rfloor$ and $t=3D$. The first part will keep indices identical across replicas, and the second will use independent random updates in different replicas.

To describe one update at depth $V$, set
$$
    J=\min J_i',\quad E=\max_i v_2(|a_i|),\quad
    P=V+\lfloor\alpha J\rfloor-E,\quad
    \eta=3^J2^{-P}\asymp 2^{-V},\qquad U_r=\eta u_r .
$$
Take $j_i=J_i'-J$, $p_i=P_i-P$, $e_i=v_2(|a_i|)$. In the count calculation use one or two independent common real shifts $z,z'$ uniform on $[0,2^{V+v-(\log x)^2}]$. In each copy the shift is shared even across replicas. The shifted (4) becomes
$$
      \left\lfloor3^{j_i}2^{-p_i}
                  (a_i(U_r+\eta z)+\eta c_i)\right\rfloor ,
              \qquad p_i\ge e_i,\quad j_i,p_i=O(\sqrt x).         \tag{5}
$$
The real coefficients on $U_r$ are bounded above and away from zero in absolute value.

Write $Q_i(D)$ for the odd count through $D$ shortcut steps of (5). The experiment used in this update takes coalescing Brownian motions from
$$
                    A_i=(J_i'-V/(2d))/\sqrt x
$$
in each list, run for time $v/x$ with variance rate $1/(4d^3)$. Different $i$ use independent systems. Inside each $i$ take identical systems for all replicas in the first part, independent systems in the second. Write $B_i$ for the resulting positions. Our count assertion is that
$$
              A_i+\frac{Q_i(D)-D/2}{d\sqrt x}                       \tag{6}
$$
has this joint asymptotic law, with **two independent copies** of the whole law in the two-shift calculation. For precision, take a subsequence with convergent $A_i$ and use the Brownian limit from those positions. All estimates at one step are uniform over compact sets of the $A_i$ by this subsequence convention.

### 5.1. Single replica

Each $U_r$ has, up to the negligible trimming, a uniform real marginal on an interval of length comparable to $2^{x-V}$. Thus it supplies fair low bits through $t$ with negligible boundary error. For (5) use the staggered clocks of SC §3, now with integer derivative rows $a_i$ so no torus approximation is needed. At common date $l$ the local date is $l-p_i+e_i$ after activation. The fresh stride is $3^{j_i+q_i}(a_i/2^{e_i})$ with $q_i$ the current odd count. Sign products are predictable, and all centered counts are martingales. Delays $p_i-e_i=O(\sqrt x)$ cost $o_{\Pr}(\sqrt x)$ centered increments in passing between common and individual clocks.

Within the same list the linear expressions inside (5) before their individual angular factors agree exactly. Thus SC §3, including both the lattice and removal estimates, applies. Different lists have the vanishing off-diagonal brackets of AT §3. Different shifts in the two-copy experiment work by RP §2.2, since the shift in $U_r$ has length comparable to $2^{v-(\log x)^2}$. This proves (6) within a single replica by the joint empirical count calculation of SC §3. As there, initially equal limiting positions may be identified, or removed immediately at a fixed small threshold. Indeed their charge differences are $o_{\Pr}(\sqrt x)$ at the latest activation and the same normalized-offset control holds there.

### 5.2. Identical replicas for the first part

For this part $P_i+D\le k+o(x)$, since $P_i=V/d+O(\sqrt x)$, $V+v\le d\gamma x$ and $k=\gamma x+o(x)$. The indices are identical between replicas within each list. The common real shift and $u_r-u_{r'}\in M\mathbb Z$ imply that the corresponding shifted starts (4) agree modulo $2^{k-P_i}$, with $k-P_i>0$ for large $x$. Hence their parity words agree through at least $D-o(x)$ steps. The omitted centered sums are $o_{\Pr}(\sqrt x)$ by the single-replica binomial bound. This proves the full assertion for this part.

### 5.3. Independent replicas for the second part

Now $P\ge k-o(x)$. Given the cell and $s$ use §3 independently in each replica with $H=L_C/M\gg X^\epsilon$, $u_0=A_C+s$. Its size condition holds since
$$
              HW=\eta L_C\gg 2^{(1-b)x-V}
                          \ge 2^{(\Delta-b)x}\gg 2^{10t}.
$$
Use one coupled variable for both shifts in that replica. The $o(1)$ coupling error in §3 gives matching parity words of (5) through $D$ steps for all indices except on a set of probability $o(1)$. Indeed subtracting an integer multiple of $2^t$ in $U_r$ changes each real input by a multiple of $2^{t-p_i}$, with $t-p_i>D$. A rounding ambiguity within $O(2^{-t/2})$ costs $o(1)$ by the original continuous marginal and bounded nonzero derivatives, before conditioning on the cell or $s$.

Reveal the shifts and the fractional part and low $l=o(x)$ bits of every coupled variable, then its remaining fair bits simultaneously, independently across replicas. Start the martingale calculation at date $\max(l,\max_i(p_i-e_i))=o(x)$, omitting only $o_{\Pr}(\sqrt x)$ centered increments on the original marginal law and hence on the coupled law. Between replicas the off-diagonal predictable brackets are zero by independence of their fresh bits. Within each replica the partial sign-product estimates of §5.1 transfer by the matching of the words, with the omitted $o(x)$ dates harmless for the bracket. These estimates are in probability under the full experiment. No uniformity over the conditioned lower digits is required.

For the removal estimate choose positive representatives of the inputs (5), translating the coupled $U_r$ by a common multiple of $2^t$ to lie in a fixed period wholly within the middle of $\eta XI$. Such a period exists by the length bound, and all the input arguments are positive there for large $x$, even after shifts. The translation can be determined solely by the residue representative's fixed domain $[0,2^t)$, so all fresh-bit properties persist. The intercept and slope bounds of RP §2.1 are functions of parity words alone. Thus their simultaneous high-probability bounds transfer, and the exact common affine argument in a list still gives polynomial normalized offsets at removals. The remainder of SC §3 applies with the enlarged martingale filtration. In particular the driver replacement after removals uses fresh increments independent of the other replicas. This proves (6) in the second part.

### 5.4. Updating the labels

To see the empirical box property of (6), condition on the original unshifted samples and average over the common shift. For each fixed rectangular box the resulting probability differs from the Brownian box probability by $o(1)$ in $L^2$. Indeed this follows from the two-copy law since the powers of that conditional probability are tested with independent shifts, and each coordinate of the limiting vector has a continuous density.

For any product of the labels at (4) the integral therefore equals the Brownian average of the corresponding integral at depth $V+v$, with new indices
$$
             J_{i,\mathrm{new}}'
                  =\left\lfloor (V+v)/(2d)+\sqrt x\, B_i\right\rfloor ,
                                                                      \tag{7}
$$
up to $o(1)$. Here and below disregard outcomes outside large bounded boxes for the $B_i$ and take those boxes to infinity last.

For clarity, this follows by the rounding argument of RP §4 on the full marginals. At one site let $U>0$ be the real input before the floor in (4). Its density is $O(2^{-x+V})$ on an interval at scale $2^{x-V}$. For an upper box endpoint $w_i$ in (6) use
$$
      J_i^*=\left\lceil (V+v)/(2d)+\sqrt x\,w_i+x^{.45}\right\rceil .
$$
The first crossing of depth $v$ has odd count
$Q=D/2+(Q_i(D)-D/2)/d+O_{\Pr}(x^{2/5})$ as in RP (7), here for the unshifted input. Thus for a bin of width $\delta$ the integer $J_i^*-J_i'$ lies between $Q$ and $Q+\delta\sqrt x+O(x^{.45})$ except on probability $o(1)$. At any such count $l$ the target (4) with depth $V+v$ and index $J_i'+l$ is the floor of
$$
           3^l2^{-t_l}U\quad\text{or twice this real argument},
                 \qquad t_l=\lceil v+\alpha l\rceil .
$$

This follows by subtracting the two floor exponents in (4). Thus the adjacent comparisons of RP §4, made over that entire range before selecting a bin, replace the label at cost $O(\delta)+o(1)$ in all bins together. Indeed $t_l\le D+O(x^{3/5})$ except for negligible tails, and $x-V\ge\Delta x+v$ leaves a fixed positive proportion of $x$ fresh bits, using also $x-V-v\ge\Delta x$ for the margin. In making this last estimate choose all the finitely many steps small enough also that $v<d\Delta x/100$. There is no loss for conditioning on further sites or replicas, since we bound the marginal probability of failure before multiplying by any other tests.

Average the binned integrals under a common shift $z$ as in (5). For each fixed $z$ the change of the joint sampling law costs $O((M+|z|)/\min_C L_C)=o(1)$ in total variation, by reducing $s+z$ modulo $M$ and translating every replica index by the same integer of magnitude at most $1+|z|/M$. In any fixed bin, the lower real arguments move by $O(2^{-(\log x)^2})$, so freezing the lower labels at the unshifted arguments has vanishing marginal error. The empirical box property now removes the bin test against this bounded product. In passing from the bin representatives to (7) the $O(\delta\sqrt x+x^{.45})$ shifts of angular index cost $O(\delta)+o(1)$ by RP (4) and the marginal density bound after normalization, on integrating over the independent Brownian positions. Send the mesh to zero and the truncation box to all space. This proves the update.

## 6. End of the projection

By finitely many updates, all terminal indices at depth $V=\lfloor(1-\Delta)x\rfloor$ have the joint prescription
$$
                   \left\lfloor V/(2d)+\sqrt x\,W_i\right\rfloor
$$
in the integral up to vanishing error, with $W_i$ the outputs of the first two motions in §2, now using $1-\Delta-d\gamma$ for the second duration. Indeed use Brownian scaling and the Markov property, with (7) preserving equality across replicas within the first part. Uniformity on compact sets and the continuity argument in RP §5 justify all deterministic rounding and the change from increment ratios to their limits. The initial centered positions $A_i$ in (6) converge to the indicated lists up to common translations within each $i$, by the formula for $j_u$ in SC §5.

At fixed terminal indices resample $s$ independently for the different replicas. This moves each underlying $u_r$ by at most $M$ and each real argument of (4) by $O(2^{-V}M)=o(1)$. Their marginal density bounds imply a negligible rounding cost, uniformly in the indices. Thus the $u_r$ are now independent uniform real samples within the same cell. Restore the ordinary angular normalization of §4 at terminal height $Y=x-V$.

When $b=0$, there is just one cell, so the replica integrals now factor at fixed Brownian positions. Use the joint result of SC §3 on each replica at height $Y$. The term $\lfloor V/(2d)\rfloor$ in the indices goes into the arbitrary common phase. The angular functions are $\phi_i(w)=a_i w+c_i/X$ in variable $w=u/X$. Their possibly varying translations are harmless in SC §3. Indeed all derivatives are fixed, all functions stay in a common compact subset of $(0,\infty)$, and the real marginal, torus and orientation bounds used there are uniform in such translations. The trimmed sampling law can be replaced by the full interval with vanishing cost.

The starting positions for this last application are $W_i/\sqrt\Delta$, so it gives independent Brownian continuations of duration $\Delta$ in different replicas. This completes their independent durations to $1-d\gamma$. Bounded convergence permits integrating over the positions.

When $b>0$, replace all the $u_r$ by the same real cell sample. The cost per site is
$$
                       O\left(\sqrt{\frac{1+Y-bx}{Y}}+2^{-bx}\right)
$$
by SC (5), uniform in the terminal phases by the same marginal derivative bounds. Apply SC §3 now on the one common sample, with all the sites and replicas of each $i$ forming a single list. It gives precisely a common coalescing continuation of duration $\Delta$ for each $i$, independently between $i$. Again integrate over the Brownian positions by bounded convergence. Let $\Delta\downarrow b$ to remove the sample replacement error and obtain the prescribed law by continuity of the finite coalescing system. This finishes the pattern law for fixed lists. The finite-grid approximations of §4 and SC §5 complete the proof.

For $b=0$ and $M=2^k$ with $\limsup k/x<d$ one can avoid the Subspace Theorem in this argument. Take the terminal depth proportion $1-\Delta$ strictly between that limit superior and $d$, in place of the choice in §5. The shifted law still incurs a vanishing error and $2^{-V}M=o(1)$ at the terminal step. At every second-part step we have $P\le (1-\Delta)x/d+O(\sqrt x)<x-cx$ for some $c>0$, while $\log_2 H=x-k+O(1)$. Choose the steps small enough that $2t<cx$. Thus every application of §3 uses complete periods only.

## 7. A different tail for the revealed parity prefix

Suppose $b=0$ and $0<\gamma<1$, and consider a single critical block with $A>0$ and $0<h<1$. Write $R$ for the limit of its conditional miss frequency, $B=A/(\kappa-\alpha)$ and $T_0=d\gamma$. In contrast with high-digit cells in SC §6, we have
$$
 \begin{gathered}
  0<R\le 1-h\quad\text{almost surely},\qquad
  \Pr(R=1-h)=\operatorname{erfc}(d^{3/2}B/\sqrt{T_0}),\\
   \Pr(R\le e^{-z})=\exp(-\Theta_{A,\gamma,h}(z^3))
                                 \qquad (z\to\infty).              \tag{8}
 \end{gathered}
$$
In particular one cannot obtain vanishing conditional miss probabilities by restricting to *any* positive-proportion low-digit conditions within the budget in (1). This conclusion also holds uniformly over such moduli by subsequences. At $\gamma=0$ the limiting frequency is simply the positive constant in CS (2).

By §2 the limiting variable has the representation
$$
                 R=Q_h(S/\sqrt{1-T_0})
$$
with $S$ the first-stage set of survivors at time $T_0$ from a dense dyadic grid in $[0,B]$, using the coalescing probabilities of CS. Indeed given this set at any finite refinement, different replicas continue independently and each has the stated conditional probability by Brownian scaling. The countable systems may be coupled by consistency on the nested grids. At positive time $t$ the increasing survivor counts on those grids have expectations bounded by $1+B/(\sigma\sqrt{\pi t})$, with $\sigma=1/(2d^{3/2})$, by the adjacent-pair formula. Thus the increasing sets are almost surely eventually constant at any such time. This proves the representation by moments. A singleton gives $1-h$, whereas any two distinct positions yield a strictly smaller probability by positive nonmeeting chance. The equality probability follows by order and reflection at the two endpoints. Finiteness of $S$ gives positivity.

### Upper bound

For any $L>0$ let $K_{\rm out}$ count positions of $S$ outside $[-L,L]$. The joining estimate of Local fractions after (26), and [Negative gaps](CollatzNegativeGaps.md), (2), give
$$
  R\ge \Psi_h(2L/\sqrt{1-T_0})(1-h)^{K_{\rm out}}
       \ge \exp(-2\rho_h L/\sqrt{1-T_0})(1-h)^{1+K_{\rm out}}.
$$
Take $L=c z$ for a sufficiently small fixed $c>0$. Thus $R\le e^{-z}$ implies $K_{\rm out}\ge c' z$ for a fixed $c'>0$ and large $z$.

For a finite grid and large $L$ we prove
$$
                    \Pr(K_{\rm out}\ge k)\le C e^{-c_1 k L^2}
                                  \quad(k\ge1)                    \tag{9}
$$
with constants uniform over grids. Let $t_j=2^{-j}T_0$ for $j\ge0$, and set $w_j=(1-2^{-1/4})2^{-j/4}$, with sum one. Trace each final survivor back along a representative initial path. A position outside $[-L,L]$ requires some displacement of absolute value at least $w_j L/2$ on a step $[t_{j+1},t_j]$, by continuity at zero and $L>2B$. The representatives of distinct final survivors are distinct at all positive dates. Thus for some $j$ at least $r_j=\lceil k w_j\rceil$ distinct arrivals at $t_j$ have such a displacement along a representative.

Here we use independent Brownian drivers with fixed priorities, keeping the higher-priority driver at each merger. Choose the actual surviving driver as representative. Its increments follow its own Brownian motion throughout. At time $t_{j+1}$ let $N$ be the then-active count. Before conditioning on later mergers all active drivers have independent increments across the step. Hence the probability of the event for $j$ is at most
$$
     \mathbb E\binom N{r_j}
             \left(2\exp(-c_2 L^2 2^{j/2})\right)^{r_j}
      \le \left(C 2^{j/2}\exp(-c_2 L^2 2^{j/2})\right)^{r_j}.
$$
For the last inequality, $N$ is one plus the sum of the surviving gap indicators. Use their negative association from Negative gaps §1 on each product in the binomial expansion, obtaining $\mathbb E\binom N r\le(\mathbb E N)^r$. For large $L$ the last display is at most $\exp(-c_3 k L^2 2^{j/4})$. Sum over all $j$ to obtain (9), and pass to the dense grid by the eventual stabilization at time $T_0$. This proves the upper bound in (8).

### Lower bound

Select $k+1$ equally spaced points on the initial interval with $k$ a power of two. By consistency we may consider these particles on their own. Ask that each independent driver from $iB/k$ stay within $B/(4k)$ of the straight path joining it to $2i$ at time $T_0$, for $0\le i\le k$. For large $k$ the tubes are disjoint at every date and the arrivals are at least one unit apart. Each tube has probability at least $\exp(-C k^2)$. Indeed a centered tube of width $B/(4k)$ has this lower bound by scaling and the Markov property. Divide scaled time into unit intervals, each time staying in the tube and ending in its middle half, with probability bounded below uniformly for starts in that middle half by positivity and continuity of the killed Brownian transition density. The last partial interval can use a full-interval event. Adding a constant drift of size $O(k)$ costs at most another $\exp(C k^2)$ in the reciprocal bound by the Brownian shift formula on this event.

Thus the $k+1$ separated positions all occur in $S$ with probability at least $\exp(-C'k^3)$. On that event use only this subset in the continuation for duration $1-T_0$. Its adjacent nonmeeting probabilities are bounded below by a constant $p>0$, so Negative gaps (4) gives
$$
                            R\le(1-h)(1-hp)^k .
$$
Choose the least such power of two above $z/(-\log(1-hp))$ to finish (8).
