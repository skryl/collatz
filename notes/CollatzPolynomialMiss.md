# Polynomial windows with no fixed power saving

Use [Polynomial windows](CollatzPolynomialWindows.md) (PW), [Collective covariance](CollatzCollective.md) (CC) and [Ordered pauses](CollatzOrderedPauses.md). Use the shortcut Collatz map, with charges incremented at every odd departure. Equality of two states with their charges is called fusion. Logs in rates are natural.

## 1. Result

There is an absolute $\lambda_0>0$ with the following property. For any fixed binary invariant label $f$ of natural mean $h<1$, any $0<\eta\le1$ and any fixed $0<\lambda<\eta\lambda_0$, the missed fractions of PW §§1,4 satisfy
$$
            M_X(D)=X^{-o(1)},\qquad M_L^*=2^{-o(L)}.              \tag{1}
$$
Here the respective limits are $\log_2 D/\log_2 X\to\lambda$ and $J/L\to\lambda$. In both results we allow all the indicated sampling laws, including prescription of any odd residue class modulo $b$ supported on a fixed finite set of primes with $b\le X^{1-\eta}$ or $b\le 2^{(1-\eta)L}$ respectively.

In particular take $f$ to be the indicator of a visit to one. Any failure of Collatz would imply $h<1$ by [Natural density](CollatzNaturalDensity.md). Hence **any positive power saving** on missed fractions along a subsequence at one sufficiently small fixed polynomial exponent implies Collatz. This is a conditional criterion. It gives no such saving.

The first statement concerns all $D$ consecutive starts on one window. The second concerns all positive entries
$$
        \lfloor4B\,3^j2^{-\lfloor j\log_2 3\rfloor}\rfloor+e,
              \qquad 0\le j\le J,\qquad |e|\le 2^J
$$
simultaneously, and so also any sublist.

We prove the following binary assertion in the setting of PW (2), including the offset requirement there. For some absolute $w_0,C>0$, whenever $\log_2 D/N\to w\in(0,w_0)$ and $k\ge1$ is any fixed integer,
$$
       \limsup_{N\to\infty}\frac{-\log\Pr(K_N\le 2k)}N
                                 \le C w^2/k.                    \tag{2}
$$
The same holds in PW §4 for $K_N^*$ and $J/N\to w\in(0,w_0)$. In particular the permissible $w_0$ is independent of $k$. Applying PW §§2,4 with $N=\lfloor\eta\log_2 X/2\rfloor$ or $\lfloor\eta L/2\rfloor$ respectively proves (1) by letting $k\to\infty$ **after** the ambient limit. No uniform lower bound in $k$ on the conditional joint failure probability in PW (4) is needed.

We steer many bins simultaneously. CC controls the total errors well enough to collapse most bins. The surviving labels are covered by fewer bins at a **coarser** resolution. This compensates for working in shorter time intervals in later rounds. The same initial fair history is available in all the covariance estimates.

## 2. Parameters and the experiment

Use PW §§3.1,4.1–4.2, through the fair preparation date $t_1<N/4$. In both versions, at the earlier date $M$ we take at most $N^4$ rows which on a good preparation represent all charged states. At $t_1$ retain one per class. With probability tending to one these have the following properties.

* There are $O(\sqrt N\log^2 N)$ of them.
* The charges have span at most $60wN$.
* The normalized pair offsets are at most $N^{30}$.

The date $t_1-M$ exceeds $8001wN$ for large $N$. Continue fairly on exceptional preparations. Use PW §3.1 throughout, taking a conditioned pause to fuse a designated close pair whenever any two distinct classes have absolute charge gap less than $h_N=\lceil N^{1/20}\rceil$. As there, the total pause time is $O(N^{7/10}\log^2 N)$, the total log likelihood cost is $o(N)$, and excessive offsets cause abort with probability $o(1)$. Only a bounded number depending on $k$ of guard labels need be marked in the order protection. We keep **all** rows from $t_1$ in tie detection and offset checks. The retained marks may be enlarged on the basis of the previous history. Clear all close pairs before the end of a stage, including any ties among unmarked rows. The final offset requirement after completing unused steps fairly holds with probability tending to one as in PW.

Write
$$
   R=\lceil 2000wN\rceil,\qquad \delta=2^{-12}.
$$
Use rounds $j=0,1,\ldots$ as long as unresolved labels remain and $\delta^j k\ge1$. If the latter condition fails with unresolved labels we stop steering as a failure. In round $j$ write
$$
     H=8^j60wN/k,\qquad T=\lfloor2^{-j}N/16\rfloor,\qquad
     \theta=4H/T .
$$
Each round has two stages of exactly $T$ single steps each, in addition to the pauses. The time budget holds since the total number of single steps is at most $N/4$.

Use centered charges, subtracting half the elapsed common time. At the start of a round, partition unresolved labels by their centered charges into consecutive bins of width $H$ with the first left endpoint at the minimum. Use the convention that an exact positive multiple of $H$ from that minimum goes to the preceding bin. Keep bin indices even across empty bins. Let $m$ be the number of occupied bins. At the first round $m\le k$. Stop steering as a failure at the beginning of any round in which
$$
                                m>\delta^j k .
$$
Mark a left and a right extreme of **each** occupied bin before the first pause of the round, retaining the marks throughout. A marked extreme remains an extreme of those same labels by the order protection.

At each single step the next centered charge increment of row $i$ equals $\sigma_i e/2$ with predictable $\sigma_i=\pm1$ and fresh source sign $e$. Select at most two active rows per occupied bin, with coefficients $v_i=\pm1$ as described below. Bias the fresh sign by
$$
                  S=\sum_i v_i\sigma_i,\qquad
                  \mathbb E(e\mid\text{history})=\theta S .
$$
We have $m\theta\ll w(16\delta)^j$, so the absolute probability bias is at most $.01$ for small enough $w$. In each stage **stop steering** immediately if the cumulative sum of $S^2$ over its single steps exceeds $4mT$. Unused bits after any stop are taken fairly.

### 2.1. Stage rules

Clear any outstanding close pairs at the start of the round before the first stage. All unqualified position comparisons below are at decision endpoints, so any pause is taken as a single decision. During a stage an active bin has its lower guard driven with coefficient $+1$, its upper with $-1$. Relative to the start of the stage and through $s$ single steps, their intended displacements are $\theta s/2$ and $-\theta s/2$, respectively. In stage one use the original bin positions **before** the clearing pauses as origin. The discrepancy caused by these pauses is $o(N)$. Use the following rules.

* In stage one drive the odd bins using the marked extremes. In either stage a bin is initially inactive and complete if its guards are already fused. For each other driven bin keep both guards active until the first decision at which either has absolute displacement error exceeding $H/100$, or they fuse. In the first case flag the bin as bad and deactivate both guards. This rule takes precedence. In the second case deactivate both as complete. If any driven bin remains active at the end of the stage flag it as bad.
* Discharge from further requirements all labels fused with a stage-one guard at the end of stage one, including labels at either guard of a bad bin. For the even bins flag a bin as bad if any of its remaining labels has moved by more than $H/100$ in absolute value, from the original bin positions, at **any** decision endpoint through this first stage. Use the same rule at the initial clearing.
* In stage two drive only the unflagged even bins which still have remaining labels, marking as their guards the two extremes among the remaining labels in the bin **now**. Use the same completion and error rules, with displacement from this new start. Discharge all labels fused to any of these guards by the end of this stage.

No other labels are discharged. Once discharged a label is never needed in the unresolved set. Its fusion with the corresponding guard persists.

By order preservation a completed bin has no remaining labels from its driven list. If the extreme charges have met, all intermediate charges are equal as well, and clearing outstanding ties fuses the states. Thus after both stages every remaining label belongs to some bad bin. We will show that the number of bad bins is at most $\beta m$ and that all remaining labels occupy at most $\delta m$ new bins of width $8H$, where $\beta>0$ is an absolute constant chosen sufficiently small. This suffices. For every completed round the number of charged classes used to discharge labels is at most $(1+\beta)m$, since each driven bin not flagged contributes at most one and each flagged bin at most two. Therefore the total final count is at most $(1+\beta)k/(1-\delta)\le2k$.

## 3. Estimates under the construction

All negligible errors below are as $N\to\infty$ for fixed $w,k$, with probability tending to one under the changed law. Statements can be stopped at the last actual steering decision, even on the event of a stop.

First, uniformly for every retained row, its centered charge change on any interval between decisions differs by $o(N)$ from the sum over its single steps of $\theta\sigma_i S/2$, with the appropriate round's $\theta$. This follows from Azuma on the numbered decisions with zero martingale term for pauses, a union bound on all retained rows, and the deterministic bound for total time in pauses. In particular the charge span through the construction is at most
$$
 60wN+ 4\sum_j m\theta T+o(N)
       \le\left(60+\frac{960}{1-8\delta}\right)wN+o(N)<R .        \tag{3}
$$
Here $m$ in the sum denotes the value in the indicated round.

For CC take the affine intercepts starting at date $M$, initially zero. With high probability these remain at most $N^{100}$ through the whole horizon on the rows in use. Indeed under fair steps or single biased steps, the square root of the intercept has conditional expectation after one step bounded by $.99$ times its current value in square-root units, plus a constant. This follows from the two possible affine updates in CC §1 and the probability bound $.51$. The same holds for a completed conditioned pause by the probability lower bound $1/2$ and the length lower bound, as in Ordered pauses §2. At any intermediate step in such a pause its expected square root, with the indicator that this step is reached, is bounded by twice the current square root plus a constant by the same conditioning. Markov and a union bound prove the assertion, starting with the fair steps after $M$ on the larger list, viewed conditionally on that prefix. Rows not selected at $t_1$ can simply be ignored thereafter.

Secondly, include all independent pause-length proposals in the reference law. The total log likelihood relative to it, with probability tending to one under the changed law, is at most
$$
      \sum_j 2\theta^2(4mT+4m^2)+o(N)
                       \le C_0 w^2 N/k                             \tag{4}
$$
with $C_0$ absolute. The conditional mean contribution on single steps is at most $\theta^2 S^2$, with bounded martingale differences, and the last decision can exceed the cap by at most $4m^2$. The pauses cost $o(N)$ in all. To obtain the last bound use $\sum_j mH^2/T\ll (w^2 N/k)\sum_j(128\delta)^j$.

### 3.1. Covariance estimates available in a stage

Set a small absolute tolerance $\epsilon>0$, to be chosen independently of $w,k$. Extend the underlying bits if necessary so the suffix starting at $M$ has length $N$, with fair bits on the extra dates. Apply CC (5) conditional on the $M$-bit prefix, with parameters
$$
       H'=\lfloor H/1000\rfloor,\qquad R,\qquad
       n=2T .
$$
Use every interval of this length beginning at or after $t_1$ and fitting in the suffix. This allows the whole stage including its pauses or a stage stopped prematurely, padding the rest of the interval by zero vectors. We have $n\ge H'$ and the starting date in the suffix exceeds $4R$ for large $N$. The observed dates may omit all pauses since their total length is less than $N^{9/10}$.

For clarity, on the events (3) and the intercept bound, we may use the following estimate. Choose piecewise constant lists of at most $10m$ rows with coefficients $a_i,b_i\in\{-1,0,1\}$, all zero outside the stage and changing only at $O(m)$ cuts. At each observed date selected rows must be distinct in charged state. Require also a graph of bounded degree, constant on each piece, such that nonadjacent rows have charge gaps at least $H'$ at all observed dates there. The minimum gap of any two selected rows at a single step is at least $h_N$ by the pause rule. Then simultaneously
$$
          \left|\sum_{\rm single}\sum_{i\ne l}
                        a_i b_l\sigma_i\sigma_l\right|
                                      \le\epsilon mT.              \tag{5}
$$
These choices may be retrospective.

Indeed the number of pieces is $O(R/H')$ since $mH\le60wN$. We only need absolute constants in the cut count and graph degree, supplied below. CC with a corresponding constant multiple of $\epsilon$ gives fair failure probability at most $\exp(-c\epsilon^2 nH'/R)$ for each such setup, uniformly over the choices. Here
$$
                         nH'/R\gg 4^j N/k .
$$
A union bound over the possible stage intervals, values of $m$ and rounds, then transfer on (4), proves the claim under the construction for sufficiently small $w_0$. The constants determining $w_0$ are independent of $k$. The high-probability estimates (3) and the intercept bound need hold only under the construction. The fair tail is used for violations on the stated restrictions.

Here is a convenient sufficient condition for the graph requirement. Suppose the selected rows at every observed step are a union of a bounded number of sets, each with at most a bounded number of charges in every interval of length $H$. Make $O(m)$ further cuts subdividing a stage into lengths at most $T/(100m)$. Every selected centered charge then changes by at most $H/10$ on the observed dates of each piece, by the uniform martingale estimate and the drift bound $m\theta$ per step. Join rows if at the first observed date their charges differ by at most $H/2$. This graph works and has absolutely bounded degree.

## 4. Errors of driven bins and passive labels

Work henceforth on the joint high-probability event. A driven bin has two active rows only up to its stopping endpoint. Until then both are between the original bin boundaries enlarged by $H/40$ in each direction. Indeed each moves inward up to $H/100$ error and stays ordered relative to the other. In stage two allow also the initial $H/100$ error from stage one. The same position bound holds at a first failing endpoint up to $o(N)$ overshoot from one decision.

In particular active rows from different bins of a stage cannot fuse while both active, and rows within one driven bin are active only through steps preceding their fusion. The active set changes at most $m$ times and satisfies the sufficient condition of §3.1. Thus (5) with both coefficient vectors equal to the drive vector gives
$$
                         \sum_{\rm single} S^2\le (2+\epsilon)mT.
$$
This includes a possible stopping step, so the cap $4mT$ cannot be exceeded.

For each driven bin stopped on discrepancy pick one of its offending rows. Give it test coefficient equal to the sign of the displacement error, up to the stopping endpoint, and zero thereafter. Use as second vector the driving coefficients. On the common active dates the omitted diagonal in (5) contributes exactly the intended displacement when multiplied by $\theta/2$. Consequently the sum of these selected absolute errors is at most
$$
                  \theta\epsilon mT/2+o(N)=2\epsilon mH+o(N)
$$
by (5) and the martingale bound. Here and below the sum of $O(m)$ or $O(m^2)$ negligible terms is harmless for fixed $k$. No bin can stay active through the stage without completing or incurring a discrepancy, since its initial width at most $1.02H$ would have decreased by at least $\theta T-2H/100>3H$.

For each even bin flagged after stage one select a remaining offending label and stop testing it at its first offending endpoint. On observed dates through that interval it is in the original bin enlarged by $H/100$. It remains unfused with **every** stage-one guard, since it still belongs to the remaining labels at the end. The selected test labels from different even bins are also distinct before their respective cutoffs whenever tested together. Use again the signs of their displacements as test coefficients up to their cutoffs, and the drive as second vector. There is no diagonal here. The very same aggregate bound applies to the selected absolute displacements.

Adding the three applications, counting both stages for the driven bins, gives at most $600\epsilon m+o(1)$ bad bins. We use the upper bound
$$
                          b\le \beta m,\qquad \beta=1000\epsilon    \tag{6}
$$
for their number $b$.

## 5. Widths of all remaining bins

A bad bin might travel outside its original region. We control how many new bins are needed to cover the remaining labels, without requiring a uniform displacement estimate for all labels.

Trace the $b$ original bad bins retrospectively from the beginning of the round. For each take its interval between its two original marked extremes, following the same labels. At each endpoint all its original labels remain inside this interval. The intervals are ordered and disjoint except for possible common endpoints. Whenever the gap between two adjacent intervals is at most $H/8$, replace them by their combined hull, using the two outer marked labels as the new endpoints. Do this repeatedly at the beginning and at each decision endpoint, and keep each combination permanently. This rule still covers the labels in question. Each combination adds at most $H/8$ to the total width and there are at most $b-1$ of them if $b>0$.

Within either stage, between these combinations, the changes of total width are the sums of the right endpoint displacements minus the sums of the left endpoint displacements. We bound these two sums separately. For the right endpoints take one test coefficient $+1$ on each and use the current drive as second vector. At single steps these endpoints are separated by at least $H/8$ across intervals. The union with the active rows therefore satisfies the spatial condition of §3.1. If a tested endpoint and an active row coincide or are fused, represent both by the same row with the respective coefficients, since their parity signs agree. At most one row of each kind represents a given fused class. This representation requires only $O(m)$ cuts. Besides guard deactivations and combinations, we need cuts only at strict reductions in the number of fusion classes among the $O(m)$ marked and driven labels in use.

Thus (5) controls the off-diagonal contribution. The absolute diagonal contribution is at most $bT$. Including the martingale errors and all pauses, the right endpoint sum in this stage has absolute value at most
$$
                  \frac\theta2(\epsilon mT+bT)+o(N)
                          =2H(\epsilon m+b)+o(N).
$$
The same holds for left endpoints. Summing over both stages and including the initial widths and combinations, the final total width is at most
$$
                     H\left(\frac{9b}{8}+8(\epsilon m+b)\right)+o(N).
$$
This also absorbs the initial clearing pauses. The remaining labels at the end of the round are covered by at most $b$ intervals of this total length. Hence they occupy at most
$$
                   2b+\frac18\left(\frac{9b}{8}+8(\epsilon m+b)\right)
                          +o(1)\le\delta m
$$
bins of the next width, using (6) and choosing $\epsilon$ sufficiently small.

Thus every round meets the required contraction, and no unresolved label remains when $\delta^{j+1}k<1$. The construction attains the class count from §2.1 with probability tending to one. Transferring with (4) proves (2), completing the proof.
