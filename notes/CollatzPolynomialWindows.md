# Polynomial windows by two stages of partial mergers

Use [Sparse mergers](CollatzSparseMergers.md) (SM), [Pair conditioning](CollatzPairConditioning.md) (PC), [Critical law](CollatzCriticalLaw.md) (CL), [Rotation profile](CollatzRotationProfile.md) (RP) and [Every residue](CollatzUniformResidue.md) (UR). Below $T(2n)=n$, $T(2n+1)=3n+2$ and counts record odd inputs regardless of visits to one. Put
$$
       \alpha=\log_2 3,\qquad d=1-\alpha/2,\qquad
       x=\log_2 X,\qquad a=\log_2 D.
$$
Unmarked logs are natural.

## 1. Two estimates

**Coverage.** Let $f$ be a binary invariant label of natural mean $h<1$. Use a uniform integer anchor $n$ on $[X,2X)$ or $[1,X]$. Optionally prescribe an arbitrary class modulo an odd integer $b\le X^{1-\eta}$ supported on a fixed finite set of primes, with fixed $0<\eta\le1$. Write $M_X(D)$ for the probability that $f$ is zero on the whole length-$D$ window starting at $n$. For each fixed sufficiently small $\lambda>0$ with $\lambda/\eta$ sufficiently small, if $a/x\to\lambda$ then
$$
        \limsup_{X\to\infty}
                  \frac{-\log M_X(D)}{x}
          \ll \eta\left(\frac\lambda\eta\right)^4.    \tag{1}
$$
The implied constant is absolute. For example when $b=1$, a decay $M_X(\lfloor X^\lambda\rfloor)\le X^{-\lambda^3}$ along a subsequence for arbitrarily small fixed $\lambda>0$ for the label of a visit to one would imply [the conjecture](CollatzNaturalDensity.md).

**Binary estimate.** Use a uniform anchor on a complete period of $2^N$ integers. Take $a/N\to w$ for fixed sufficiently small $w>0$. Write $K_N$ for the number of distinct final state and count pairs over the entire window after $N$ steps. There is an absolute constant $c>0$ such that for every fixed integer
$$
                 1\le k\le c\,w^{-2}
$$
we have
$$
       \limsup_{N\to\infty}
               \frac{-\log\Pr(K_N\le k)}N
                      \ll \frac{w^2}k .                            \tag{2}
$$
We may also require any two final states ordered by count to have the form $W,3^g W+c'$ with count difference $g$ and $|c'|/3^g\le N^C$ for an absolute $C$. The exact result SM (1) at any fixed class bound concerned $w\to0$ along the large-scale sequence. Here $w$ is fixed first. We make no claim to the optimal coefficient in (2).

## 2. Positive joint chance at widely different ranks

For a real $Y=2^y\to\infty$ and $W$ uniform real on $[Y,2Y)$ take a fixed number of expressions
$$
                        3^{g_i}W+c_i,\qquad
         0\le g_i=O(y),\qquad |c_i|/3^{g_i}\le 2^{o(y)}             \tag{3}
$$
with integer $g_i,c_i$. Also assume $|c_i-3^{g_i-g_j}c_j|/3^{g_i-g_j}\le 2^{o(y)}$ whenever $g_i\ge g_j$. Then
$$
        \liminf\Pr\big\{ f(\lfloor 3^{g_i}W+c_i\rfloor)=0
                                \text{ for every } i\big\}>0.      \tag{4}
$$
This extends the positivity argument in SM §§5–6 from sublinear to linearly separated charges. We do not need independence of labels at the different ranks.

Pass to subsequences so each $g_i/y$ has a limit. Group by equality of these limits. We argue by induction on the number of groups, taking the empty product to be one. Take the top group of largest limiting charge ratio. Write $\ell$ for the smallest charge in that group and $c_*$ for one corresponding offset. Change to the coordinate
$$
            U=3^\ell W+c_*,\qquad z=y+\alpha\ell,\qquad
                                  s=\log_2 U-z .
$$
Up to negligible endpoint changes $U$ is uniform real on the octave of rank $z$, by (3). Changing to uniform $s\in[0,1)$ multiplies probabilities by factors bounded above and below by absolute positive constants, sufficient here. In particular the product $F(s)$ of the failure indicators of all lower groups has integral bounded below by a fixed positive number by induction. If there is no lower group take $F=1$. This step function has at most $O(2^{(1-\delta)z})$ jumps for some fixed $\delta>0$, since the corresponding input ranges have that order or smaller.

The top group consists of $3^{g_i-\ell}U+(c_i-3^{g_i-\ell}c_*)$ with charges $o(z)$ and offsets bounded by $2^{o(z)}$. SM (8) applies to give, up to $o(1)$ in probability, their failure indicators as
$$
             G_z(s+\alpha j_i),\qquad
        j_i=\lfloor(g_i-\ell)/d\rfloor,\qquad
             G_z(r)=1-f(\lfloor 2^{z+\{r\}}\rfloor).
$$
Indeed the offset bound there is used only to allow $o(z)$ bits to burn the initial discrepancy, still valid here.

### 2.1. One step on the top group

Take a fixed $0<\vartheta<\min(\delta/2,1/100)$, $v=\lfloor\vartheta z\rfloor$, $z'=z-v$ and $T_*=\lfloor v/d\rfloor$. As in SM §5, after another subsequence regroup the top indices by bounded differences on the scale $\sqrt z$, giving centers $b_r$ and limiting positions $a_i$ relative to center $b_{r(i)}$. Start independent groups of coalescing Brownian motions $B_i$ from the $a_i$, of variance rate $1/(4d^3)$. The one-step comparison of that section gives
$$
 \int F(s)\prod_i G_z(s+\alpha j_i)\,ds
            =\int F(s)\,Q_z(s)\,ds+o(1),                            \tag{5}
$$
where the product is over the top group and
$$
    Q_z(s)=\mathbb E\prod_i G_{z'}\left(s+\alpha
       \left(\lfloor T_*/2\rfloor+b_{r(i)}
                               +\lfloor\sqrt z\,B_i(\vartheta)\rfloor\right)\right).
$$
Indeed the proof of RP (5) in SM §5 permits this smaller fixed positive step. All terminal comparisons use marginal errors valid also under multiplication by $0\le F\le1$. Keep the common rotation index instead of subtracting it at the end. The $z^{0.45}$ round-up margin can still be removed by RP (4) in $L^1$. In the projection of RP §4, the box comparison RP (6) is used against arbitrary bounded weights once the lower profiles are frozen. The additional factor $F$ is frozen in the same averaging, at total cost $O(2^{(1-\delta)z}2^{v-z})=o(1)$ by the jump count. This proves (5).

### 2.2. Lower quantiles

For every $\epsilon>0$ there is an $\epsilon'>0$ such that for large $z$,
$$
                      |\{s:Q_z(s)<\epsilon'\}|<\epsilon .         \tag{6}
$$
For one Brownian group, all particles have positive probability to meet by $\vartheta/2$ with common position in some fixed bounded interval. Indeed ordered extreme paths have positive probability to meet, and then all have met. The common terminal position on this subevent has subprobability density bounded below by a positive constant on any fixed interval $[-A,A]$, by the remaining independent Gaussian increment. This holds also with just one particle. Independent groups and the binary property of $G_{z'}$ now bound $Q_z$ below by a positive constant depending on $A$ times the product, over groups $r$, of
$$
      \frac1{2A}\int_{-A}^{A}
         G_{z'}(s+\alpha(\lfloor T_*/2\rfloor+b_r+
                                   \lfloor\sqrt z\,t\rfloor))\,dt .
$$
These rotation averages tend to $1-h$ in $L^2$ in the successive limits $z\to\infty$, $A\to\infty$, by RP (3) and translation invariance of the norm. In detail they have $2A\sqrt z+O(1)$ consecutive terms with at most two partial endpoint weights, and any contrary sequence with $A\to\infty$ would contradict RP (3). Choose a sufficiently large fixed $A$. Outside a set of measure $<\epsilon$ all averages are at least $(1-h)/2$, proving (6).

Taking $\epsilon$ smaller than half the lower bound on $\int F$, (5) now proves (4). The subsequence argument gives the claimed uniform positivity since a sequence with probabilities tending to zero would contradict this conclusion on a further subsequence.

### 2.3. Terminal transfer

Take $N=\lfloor\eta x/2\rfloor$, $w=2\lambda/\eta$ and $k$ the largest permitted integer in (2). Given any binary prefix counted by that theorem with the offset bounds, use SM §6 on the octave $[X,2X)$. The smallest-count state is uniform on a progression of stride $3^p b$ with $p$ the minimum count. Its first term and span are asymptotic to $Y=3^p2^{-N}X$, since $D=o(X)$ and there are $\gg X^{\eta/2}$ terms. As there UR (10) removes that restriction on the entire finite list at cost $o(1)$ for the joint label law. The list size $k$ may be large but is fixed before $X\to\infty$, all strides remain bounded by a fixed power of the progression length and all counts are $O(\log_2 Y)$. The offsets satisfy (3) and its pairwise condition. Thus (4) gives a fixed positive conditional probability of a complete miss on every retained prefix. Their weights on the chosen odd residue class are uniformly $(1+o(1))2^{-N}$. Formula (1) follows from (2), and then also on $[1,X]$ by taking its top octave.

## 3. Two layers of controls

We prove (2). Throughout the proof fix $w,k$ in the stated range. All constants in exponential rates are absolute. In estimates tending to zero at fixed $w,k$ the threshold for $N$ may depend on them.

### 3.1. Preparation and pauses

Use the fair prefix of SM §2 through $t_1$ with $M=\lceil44\log D\rceil$ and $t_1=1001M+8\lfloor N/\log^2 N\rfloor$. Now $M/N\to44w\log2$. Take $w$ small enough that $t_1<N/4$ eventually. The following events hold together with probability tending to one.

* The span of the counts at $t_1$ is at most $40wN$.
* There are $m=O(\sqrt N\log^2 N)$ representatives for the state-count pairs.
* Normalized offsets for all pairs are at most $N^{30}$.

Indeed CL §2 first reduces to $N^3$ representatives at $M$, since the all-crossing condition there holds with high probability by [Early range](CollatzEarlyRange.md). The offset estimate after $1000M$ further bits is unchanged. The simultaneous deviations from centered count increments through each sorting interval endpoint are now $o_{\Pr}(N)$ since $t_1=O(N)$, sufficient for the span bound as $M\le31wN$ eventually. The sorting recurrence in CL §2 with the trivial span bound $N$ gives the stated representative bound. Use fair bits throughout preparation, and on these good prefixes track all $m$ representatives. Use fair continuation without steering on the exceptional prefixes.

Use [Ordered pauses](CollatzOrderedPauses.md) with these representatives. For each of the two stages we will use finitely many fixed representatives called guards. Include throughout the $m$ paths in tie detection, ignoring any pairs whose states and counts already agree. Take
$$
                           h_N=\lceil N^{1/20}\rceil .
$$
Whenever distinct classes have absolute count gap below $h_N$, select one such pair and take a conditioned fair pause, recording its auxiliary random length. Use this rule also in clearing ties before ending each stage. The following properties are from that note, with the designated pair now allowed this small gap.

1. The designated close pair fuses and guard order relative to all paths is preserved, including merger on an initial guard tie. Thus outside pauses paths between two guards stay between them. Upon fusion of the guards the intermediate paths also agree in count and state by completion of ties.
2. Each pause costs $O(1)$ in log likelihood on the enlarged sample space. The total number of pauses is at most $m$, and total time $O(mN^{1/5})=o(N)$.
3. The construction may abort on excessive offsets. The probability of this is $o(1)$ and otherwise the required polynomial bounds hold at the end. Off pauses the subsequent bit biases in probability are at most $.01$.

Indeed the only change is to condition a pause on merger of the designated pair even for nonzero gap below $h_N$. Its fair failure probability is still $o(1)$ by the [pair bound](CollatzFairPairProof.md). To see this, first contract the polynomial offset during $O(\log N)$ steps, adding $O(\sqrt{\log N})$ to the expected gap, and then use $(1+h_N+O(\sqrt{\log N}))/N^{1/10}=o(1)$. Thus the probability of conditioning is still at least $1/2$ in large problems. Both order preservation and the repeated-decision estimates are unchanged.

At the start of each stage mark the selected guards before handling any outstanding ties. Both stages use exactly $n_0=\lfloor N/4\rfloor$ single steps outside pauses. Finish all ties after the last single step before changing stage or ending. The total horizon fits inside $N$ by the slack in $t_1$. The proof for repeated pauses only needs a bounded number of marked paths at each pause, so choosing new guards at the stage boundary is allowed. Finish unused bits fairly. Balanced mergers persist, and the offset cutoff at $N$ holds with high probability by the same contraction and a union bound, enlarging the final power to $N^{70}$ if necessary.

### 3.2. The stages and the bias

Put $H=40 wN/k$. Cover the initial count interval by $k$ successive bins of width $H$, assigning boundary points deterministically. Use centered counts, subtracting half the common elapsed time, so the geometry below is in a stationary reference frame.

* In stage one take the odd-numbered bins. Select in each nonempty bin two fixed guard labels of minimum and maximum initial count there, using just one for a singleton. Carry their identities through the stage. A bin is complete as soon as both guards are fused, including a singleton from the outset.
* Set aside all labels that have fused with a stage-one guard by the end of that stage, including the guards themselves. In stage two use the remaining labels from the even-numbered bins, again choosing the two extreme guards **at the start of this stage** and retaining their identities. A bin with no remaining label is omitted.

If a bin is complete by the end of its stage, all its selected labels have fused there, by the order property and the rule that distinct classes cannot be tied at the end. Indeed outside pauses distinct-count order can only be lost through a tie, which is resolved before further single steps. This applies also if one of the guards is already part of a larger class. Thus completion of every bin would give at most $k$ classes.

At a single step, use only guards of incomplete bins in the current stage. Assign $v_i=1$ to each lower guard and $v_i=-1$ to each upper guard. Write the next centered odd indicator of each label as $\sigma_i e/2$, where $e=\pm1$ is the fresh anchor sign and $\sigma_i=\pm1$ is known from the prefix. Set
$$
      S=\sum_{\text{active guards }i}v_i\sigma_i,\qquad
      \theta=400w/k,\qquad
      \Pr(e=1\mid\text{past})=(1+\theta S)/2 .
$$
The absolute probability bias is at most $400w<.01$. Stop the construction as a failure if two guard labels of different bins of the current stage ever fuse, checking at the end of each decision. Extend fairly upon any failure. We show that this failure has negligible probability.

### 3.3. Controlling the cross terms

To obtain the quartic rate we will only charge sign products at gaps between $h_N$ and $2000wN$. Write $G_t$ for the signed count difference in any fixed order and $\chi_t$ for the predictable product of parity signs for one pair. Put
$$
 Z_*=\max_{I\subset[t_1,N)}
       \left(\left|\sum_{t\in I}\chi_t\right|
                -\#\{t\in I: |G_t|\notin[h_N,2000wN]\}\right),
$$
where $I$ ranges over integer intervals including the empty one. Given the $M$-bit prefix, for each pair selected at $M$ and each fixed $\zeta\in(0,1)$, for all sufficiently large $N$ under the fair law,
$$
                 \Pr(Z_*\ge\zeta N)\le\exp(-c_0\zeta^2 N)
$$
for absolute $c_0>0$. Conditioning here is **before** the extra fair preparation through $t_1$.

We verify this improvement on PC (2). Extend the fair bits independently to date $2N$. Let $Q$ be any alternative law through $2N$ on the suffix after $M$, of relative entropy $D_*$ in nats against fair bits. For $\lambda'>0$ use the bad windows $[t-4r,t+\lfloor r/2\rfloor)$ of PC §2 with $A=30$ and $r\ge h_N$. A bad window requires $|G_t|=r$ and some subinterval of its forward part with absolute sign sum greater than $C_A\sqrt{r\log(2+r)}+\lambda' r$. These windows must fit between $M$ and $2N$. Write $L_{\lambda'}$ for the maximum sum of lengths of a disjoint collection of such bad windows.

The argument of PC §3 using PC (4) for each fixed disjoint collection gives
$$
            \mathbb E_Q L_{\lambda'}
              \ll \min\left(N,\frac{D_*+Nh_N^{1-A}}{(\lambda')^2}\right).
$$
No gap or offset hypothesis at $M$ enters PC (4). For any interval in the definition of $Z_*$ start at its first date and partition successively. Skip a single date if its current gap magnitude is outside the range. Otherwise, writing $r=|G_t|$, take the forward part of that window up to the end of the interval if sooner. The full window is available since $4r\le8000wN\le t_1-M$ for large $N$ and $t+r/2<2N$. The skipped single dates are covered by the subtraction in $Z_*$. The ordinary terms $C_A\sqrt{r\log(2+r)}$ for all pieces cost $O(N\sqrt{\log(2+h_N)/h_N})$, allowing one final partial piece by charging its entire length in the extended horizon. The excess is $O(\int_0^\infty L_{\lambda'}\,d\lambda')$ as in PC because the full forward pieces are disjoint, and the expanded bad intervals are covered by triple enlargements of a disjoint subcollection obtained in decreasing length order. All these bounds hold simultaneously over the intervals. Integrating yields
$$
            \mathbb E_Q Z_*
                          \ll o(N)+\sqrt{N D_*}.
$$
Take $Q$ conditioned on the event in question to prove the claim.

Set $\zeta=10^{-4}/k$. Retain at $t_1$ a subset of the at most $N^4$ representatives selected on the $M$-bit prefix. At each decision boundary stop as a failure if any pair of retained labels violates $Z_*<\zeta N$ on the history so far, using the same definition restricted to intervals already observed since $t_1$. Under the original fair law the probability of such a violation on any good preparation is bounded by
$$
              N^8 \exp(-c_1 N/k^2) .                             \tag{7}
$$
Indeed take the union over the larger list before conditioning on any further bits. At the first violation the bound still holds with an additional $O(N^{1/5})$ for the last decision.

Stop also as a failure if the absolute gap of any retained pair exceeds $2000wN$ at a decision boundary. This has probability $o(1)$ under the changed law. In fact each path's centered displacement has predictable drift bounded by $400w$ in absolute value on every single step. By Azuma the simultaneous maximal martingale errors are $o_{\Pr}(N)$, the pauses cost $o(N)$ and the initial span is at most $60wN$. Thus on any calendar interval of single steps and intervening pauses, up to the last decision and before the considered pair is fused, the sum of sign products over the single steps has absolute value at most $\zeta N+o(N)$. Indeed at every such single step the gap magnitude is in the charged range by the two stopping rules and the near-pair pause rule. The subtraction in $Z_*$ and the removal of terms on pauses both cost at most the total pause length.

Consider the full experiment with independent random pause lengths in the reference law, conditioning them along with the fair blocks in the construction. Through the last decision up to and including any failure,
$$
                      \sum_{\rm single}S^2\le 3kN                  \tag{8}
$$
for large $N$. In fact the diagonal terms cost at most $2kN$. Each pair among the at most $2k$ guards of one stage is jointly active on an initial segment of that stage's single steps. Both are followed only until fusion for cross terms, since fusion within a bin completes it and fusion between bins ends steering. Omitting the pauses from that calendar interval costs $o(N)$ deterministically, so each pair contributes at most $\zeta N+o(N)$ in absolute value before its multiplier of two. This proves (8), including both stages.

At a single step the conditional mean log likelihood relative to the fair sign is at most $\theta^2 S^2$ by the binary entropy formula. The centered sum is $o_{\Pr}(N)$ by bounded martingale increments. Pauses cost $O(m)$ in total log likelihood, so with changed-law probability tending to one the full log likelihood is at most
$$
                           C_2 w^2 N/k                             \tag{9}
$$
for an absolute $C_2$. Taking the absolute constant $c$ in the allowed range for $k$ sufficiently small ensures
$$
              C_2 w^2/k\le c_1/(2k^2).
$$
Thus (7) and transfer on (9) make the sign-sum failure probability $o(1)$ even under the constructed law.

### 3.4. The paths at both stages

With probability tending to one, for all $m$ labels simultaneously, every prefix of the centered count increments on single steps differs from its sum of conditional means by $o(N)$, by Azuma and a union bound. Use this event and exclude abort and sign-sum failures. Through the end of the procedure, including any possible inter-bin fusion failure, a guard's centered displacement from its own stage start through any decision boundary there is
$$
                \frac{\theta v_i}2 n_i + E_i,\qquad
               |E_i|\le\theta k\zeta N+o(N)<H/100 ,              \tag{10}
$$
where $n_i$ counts the single steps during which that guard was active. Indeed each active self term contributes $\theta v_i/2$. For every other active guard $j$ the sum of cross terms is bounded by $(\theta/2)(\zeta N+o(N))$ by exactly the interval argument in §3.3. Even after its own completion a guard cannot fuse with a guard still active without ending the experiment. Direct count changes on pauses are $o(N)$. A label which has not fused with **any** guard of that stage satisfies the same estimate without the self term.

During stage one the guard pair in each active bin remains ordered through decision boundaries and permanently coincident after fusion. The lower guard cannot move left by more than $H/100$ nor the upper guard right by more than $H/100$, in centered coordinates. Both therefore stay in the original bin expanded by $H/100$ at both ends. These expanded odd bins are disjoint. This rules out any inter-bin fusion, since even at the first such endpoint the estimates hold. A bin still incomplete after the stage would have lost at least $\theta n_0-2H/100>2H$ from its initial range at most $H$, impossible.

All labels still needed from the even bins have moved in centered coordinates by less than $H/100$, by (10) without a self term. Thus the starting guard intervals in stage two lie in the expanded even bins, in particular are disjoint and of width at most $1.02H$. Repeating the argument enlarges those bins by at most another $H/100$ on each side. Again there is no inter-bin fusion, and all bins complete.

The event in (2) has therefore been attained with probability tending to one under the constructed law, including the extra offset requirement. Transferring to the original law by (9) proves (2).

## 4. Normalized powers of three, including thickened lists

This applies also to the tests in [Power list](CollatzPowerList.md), PL. Set
$$
          p_j=\lfloor\alpha j\rfloor,\qquad
          Y_j(B)=\left\lfloor4B\,3^j2^{-p_j}\right\rfloor .
$$
Consider **all** entries $Y_j(B)+e$ for $0\le j\le J$, $|e|\le R$ with $J,R$ nonnegative integers. Use $J\to\infty$, $R\le 2^J$, and write $\ell=\log_2(2R+1)$.

**Binary comparison.** On a uniform $N$-bit prefix of $B$, count the distinct charged pairs
$$
      \left(T^{N+2-p_j}(Y_j(B)+e),\
                   j+N_{N+2-p_j}(Y_j(B)+e)\right)                 \tag{11}
$$
and call the result $K_N^*$. Here $N_i$ counts odd departures through $i$ steps. The count of distinct pairs is a prefix statistic. Use any sufficiently large positive lift to compute it. If $J/N\to w$ for sufficiently small fixed $w>0$, (2) holds with $K_N^*$ in place of $K_N$, possibly adjusting the absolute constants. If
$$
           J/\sqrt N\to\infty,\qquad J/N\to0,\qquad \ell/J\to\rho,
$$
then for each fixed positive integer $k$,
$$
        \lim\frac N{J^2}\log\Pr(K_N^*\le k)
                         =-\frac{(d+\rho\Gamma_0)^2}k ,           \tag{12}
$$
where $\Gamma_0$ is from SM. The polynomial offset conditions using charged counts hold at no extra exponential cost in both statements.

**List consequences.** Draw $B$ uniformly from $[2^{L-1},2^L)$ or from $1,\ldots,2^L$. Use the binary invariant label of §1, and write $M_L^*$ for the probability that all positive entries of the thickened list have label zero. Optionally prescribe a class of $B$ modulo $b\le2^{(1-\eta)L}$ as in §1. For $J/L\to\lambda$ in the range of (1), that estimate holds also for $M_L^*$ with $x=L$. And for any $J/\sqrt L\to\infty$, $J/L\to0$,
$$
                          -\log M_L^*=o(J^2/L).                   \tag{13}
$$
In particular these lower bounds on missed fractions hold simultaneously against every adaptive selection of nearby units in the indicated ranges.

### 4.1. Common preparation

Take $M=\lceil50J\rceil$ and at each $j$ observe the entries for $t_j=M+2-p_j$ steps. Increasing $B$ by $2^M$ increases the uniterated entries by $2^{t_j}3^j$. Thus after observation the affine form on the common remaining suffix has stride $3^{g_{j,e}}$ with $g_{j,e}=j+N_{t_j}(Y_j+e)$, by PL §2. The same calculation with $N$ proves the prefix assertion about (11). For bounds on the offsets evaluate at a low representative $0\le B<2^M$, extending the parity maps to all integers. Here $|Y_j+e|\le 2^{M+5}$, so all absolute values after observation are at most $2^{2M+7}$ by the shortcut recursion. Consequently all normalized pair offsets are at most $2^{2M+8}$.

Under the fair prefix the distribution of $Y_j-R$ modulo $2^{t_j}$ has density at most four relative to uniform, as in PL §2. At each $j$, run the first slope crossing argument of CL §2 for the block of length $2R+1$. The chance of any missed crossing by $t_j$ is exponentially small in $J$, since at this date the union bound costs
$$
           4\cdot2^\ell\Pr\left\{\operatorname{Bin}(t_j,1/2)>
                                               (t_j-\ell)/\alpha\right\}
                    \le e^{-cJ}
$$
since $t_j\ge48J$ and $\ell\le J+2$. Thus with high probability there are only $O(J^3)\le N^4$ classes in total, using $O(t_j^2)$ per list position. With $R=0$ one can simply count the entries.

The total charge range at $M$ is at most $M+2$, since $p_j\ge j$. In fact for $\ell/J\to\rho$ the set of charges minus $(M+2)/2$, divided by $J$, tends in Hausdorff probability to
$$
                       [-\rho/2,\ d+\rho(\Gamma_0-1/2)].          \tag{14}
$$
At any fixed tolerance the exception is exponentially small in $J$. For $\rho>0$, apply the proof of PL (11) to each index, with $\ell$ in place of its window log width. Its concentration uses only that $t_j\ge\lceil44\log(2R+1)\rceil$, $t_j=O_\rho(\ell)$, and that we can sum $O_\rho(\ell)$ exponential tails. The centered count range at that index on dividing by $J$ is thus asymptotic in Hausdorff distance to
$$
             dj/J+\rho[-1/2,\Gamma_0-1/2],
$$
by $j-p_j/2=dj+O(1)$. Taking the union gives (14). For $\rho=0$ apply the binomial bound directly at each index and offset, summing over $2^{o(J)}$ entries.

### 4.2. Completing the transfer

Spend $1000M$ additional fair bits contracting all offsets, then use twelve sorting intervals in place of eight in §3.1. Indeed $\chi^{1000M}2^{M+4}=O(1)$ for the fair square-root coefficient $\chi<.97$. The same union bound over $N^4$ representatives gives cutoff $N^{30}$ with high probability. Twelve contractions by $N^{-0.4}$ of the previous class count in the sorting bound suffice from $N^4$. The resulting date is still $<N/4$ eventually for $w$ sufficiently small. In the fixed-$w$ case the count span is at most $60wN$ with high probability by binomial concentration. Use $H=60wN/k$ and otherwise the very same §3.2–3.4 proof. The displacement $\theta n_0-2H/100$ still exceeds $1.5H$, more than the maximum required initial $1.02H$.

In the sublinear case the preparation date is $o(N)$, the remaining class count is $O((J/\sqrt N)\log^2 N)$, and the centered counts have changed by $o_{\Pr}(J)$ by the simultaneous binomial deviations of CL §6. Apply the proof of SM §§2–4,8 with $J$ replacing $a$ and $d+\rho\Gamma_0$ replacing the starting diameter $\Gamma_0$. For the opposite bound use SM §§7,9 with the net from (14) at $M$. Its exceptional mass is exponentially small in $J$, negligible at the required speed, and the initial log offsets and gaps are $O(J)$ uniformly as needed there. This proves (12).

Finally use $N=\lfloor\eta L/2\rfloor$ on the top octave of $B$ as in §2.3. The least-charge observed form at date $N$ relative to that octave has stride $3^p$ on the remaining suffix where $p$ is its charge. Its constant term in that suffix is $O(3^p)$, since the uniterated entry at $0\le B<2^N$ has absolute value $O(2^{N+2-p_j}3^j+R)$, $R=o(2^{N+2-p_j})$, and the affine intercept of the subsequent steps is bounded by three to their odd count. Thus both the lower endpoint and length of the least-charge state interval are asymptotic to $Y=3^p2^{L-1-N}$, with the same progression treatment as above. All actual starts are positive on this octave. By §2.3 and the polynomial version of (2) we get the fixed-ratio estimate. In the sublinear case apply the same transfer with (12) and then send $k$ to infinity, passing first to subsequences for $\rho$ if needed. This proves (13). Restriction to this octave suffices also for the full sampling range.
