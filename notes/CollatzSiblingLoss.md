# The exact leading constant for a late Collatz sibling loss

Use the shortcut map $T(n)=n/2$ on even inputs and $T(n)=(3n+1)/2$ on odd inputs. Put $\alpha=\log_2 3$ and $d=1-\alpha/2$. Write $\tau(t)$ for the first shortcut visit to 1, including time zero or infinity on failure, $f(t)=\mathbf 1_{\{\tau(t)<\infty\}}$ and $h$ for the natural mean of $f$. Take integer deadlines with
$$
        D_{k+1}\ge D_k+1,\qquad
        (D_k-k/d)/\sqrt k\longrightarrow+\infty .
$$
In particular $D_k=5k$ is allowed. For $t$ uniform on the integers of $(2^k,2^{k+1}]$ put
$$
          U_k=\Pr\{\tau(t)\le D_k,\ \tau(3t-1)>D_{k+1}-1\}.
$$
This is the statistic from [Lean Assurance Lab, rStation paper 275](https://rstation.ai/problems/collatz/papers/275/v1). The pointwise dichotomy of [the local fractions note](CollatzLocalFractions.md) needs only a long-rotation estimate. Here we use the [critical rotation profile](CollatzRotationProfile.md) to compute the limit.

For an anchor $t$ with independent fair binary digits, start the [fair pair process](CollatzFairPairProof.md) from $t,3t-1$, with respective initial charges 0 and 1. Add one to a charge at each odd departure. Let $G_n$ be the absolute charge gap after $n$ steps. Define
$$
                    L=\lim_{n\to\infty}\mathbb E G_n .
$$
This is a pair-process constant, independent of the basin. Then $1\le L<\infty$ and
$$
              \lim_{k\to\infty}\sqrt k\,U_k
                    =2\sqrt{d/\pi}\,L h(1-h).                       \tag{1}
$$
More generally the same limit holds for $\Pr\{f(t)=1,f(3t-1)=0\}$ for any binary $T$-invariant label of natural mean $h$. Reversing the orientation of this exact-fate event gives the same constant. In particular, the pair of exact fates has mismatches of either orientation on a fraction asymptotic to $4\sqrt{d/\pi}\,L h(1-h)/\sqrt k$ when $0<h<1$.

## 1. A two-coordinate progression comparison

We first prove the additional progression estimate needed here. Let $H$ be a large integer, $K=\log_2 H$, $P=3^p$ with $0\le p\le 0.01K$, and let
$$
                   a(w)=3^g w+c,\qquad 0\le g\le C\sqrt K,
                   \quad |c|/3^g\le K^C .
$$
All exponents and offsets in this formula are integers. Take $u\ge1$ with $a(u)\ge1$. The distributions of
$$
                            (f(w),f(a(w)))                          \tag{2}
$$
under $w$ uniform on $u+P[0,H)$ and under $w$ uniform on $[u,u+PH)$ differ by $o_C(1)$ in total variation. Intervals of indices or inputs are restricted to integers. This extends the one-coordinate [progression estimate, §6](CollatzProgressions.md). We need only a qualitative error. Throughout this comparison $f$ may be any binary invariant label.

### Local lists and counts

Set
$$
 b=\lfloor0.15K\rfloor,\quad B=2^b,\quad W=b+\alpha p,\quad
 t_0=\lceil(W+K^{3/4})/d\rceil,\qquad n_0=\lfloor0.9K\rfloor.
$$
For large $K$, $t_0\asymp K$ and $n_0-t_0\gg K$, since $(0.15+0.01\alpha)/d<0.80$. For fixed anchor $i$ use the two lists
$$
     w=u+P(i+j)\quad(0\le j<B),\qquad
     w=u+Pi+e\quad(0\le e<PB).
$$
Select an index uniformly in either list and use the two coordinates $w,a(w)$. Averaging each list over $0\le i<H$ changes the corresponding law in (2) by $O(B/H)$, by the endpoint count. For the prefix tests use $i$ uniform modulo $2^{n_0}$, losing $O(2^{n_0}/H)$ for the actual anchor range. Only merger and parity-prefix tests are transferred in this manner.

The label pair is determined by its two states at any common elapsed time. Write $q_1(s),q_2(s)$ for their respective counts of odd inputs. Given the list index, the two states after $s$ bits of $i$ have respective slopes $P3^{q_1(s)}, P3^{g+q_2(s)}$ on the common unseen binary suffix. Each has fair next parity, and all active parities flip together on switching the next bit.

Pass to a subsequence on which $g/\sqrt K\to G$ and $t_0/K\to T_0>0$. Under either list the empirical distribution, conditional on $i\bmod 2^{t_0}$, of
$$
       K^{-1/2}(q_1(t_0)-t_0/2,\ g+q_2(t_0)-t_0/2)                    \tag{3}
$$
converges in probability on each fixed coordinate rectangle to the same distribution. The limit consists of Brownian motions started at $0,G$ with variance rate $1/4$, coalescing on meeting, read at time $T_0$. We verify the required variance and independence estimates next.

### Two independent indices on a common anchor

Run one or two independent choices of index from a list at a common anchor. For each index, the two coordinates form exactly the charged pair of [the critical rotation profile, §6.1](CollatzRotationProfile.md), since the starting anchor slope $P$ is odd and the normalized offset is polynomial. In particular up to the first charge gap $\le\varepsilon\sqrt K$, all partial sums of parity-sign products on this pair are $o_{\Pr}(K)$ by the lattice estimate there. For clarity, at a gap $l>0$ after $s$ steps the offset is
$$
            F_2-3^l F_1+3^{q_2(s)}2^{-s}c,
$$
where $F_i$ are the affine intercepts. The last term is a deterministic translation at fixed counts. Thus the same counting of the first path's uniform word and the two next words applies. The normalized offsets are polynomially bounded simultaneously except on a set of probability $o(1)$ by the square-root contraction. When $G=0$ the two paths can be treated as coalesced in the limit by the pair bound, first using $O_C(\log K)$ steps to contract the offset.

For coordinates from different choices of index the corresponding partial sums of parity-sign products are $o_{\Pr}(K)$ through the entire time $t_0$. Here one must allow the two coordinates to have *different* starting strides. Fix the anchor. For the first $b$ steps each coordinate has a uniform parity word across its own index, since each list size is a multiple of $2^b$ and both strides are odd. Two choices are independent. Hence partial sums here are $o_{\Pr}(K)$ by the maximal inequality.

For the remainder set $r=\lfloor K^{3/4}\rfloor$. Use consecutive blocks of length $r$ beginning at $s=b,b+r,\ldots$ as long as
$$
                 ds\le W-r-1,\qquad s+2r\le t_0 .
$$
The terminal portion omitted is $O(r)$. For either coordinate the stride $R$ in its list is among $1,P,3^g,P3^g$. Its list size $M$ satisfies $\log_2(RM)=W$ or $W+\alpha g$. Thus $\log_2 R\le\alpha(p+g)<db$ for all sufficiently large $K$. At the first crossing of depth $ds$ by that coordinate, the [contracted-stride word estimate](CollatzProgressions.md) gives, for each prescribed crossing time and each prescribed next word of length $r$, an index fraction $O(K2^{-r})$ at this fixed anchor. Indeed, the crossing slope times stride $S$ is at most one and $SM>2^{W-ds-1}\ge2^r$. At fixed time the count is determined by the depth condition. The affine intercept is in $[0,t_0/2]$, so the span of the integer endpoints is $O(SM)$ and each has $O(K/S)$ preimages. The next word fixes one residue modulo $2^r$. Multiplying the two bounds for independent indices yields $O(K^2 2^{-2r})$ for specified times and words.

Over the full experiment, except on probability $o(1)$, all these crossings occur within $O(\sqrt K\log K)$ of the nominal start $s$, by the single-path binomial bounds. Their next words end by $t_0$. The overlap of the two actual word intervals with the nominal block loses $O(\sqrt K\log K)$ positions. For independent uniform words the aligned sign products on this overlap are independent signs, so the probability of an absolute sum above $\sqrt r\log K$ is at most $2\exp[-(\log K)^2/2]$. Use the preceding word bound **including** the selected times before conditioning on good crossings, and sum over the possible time pairs and blocks. This excludes all larger sums with probability $1-o(1)$. The omitted positions, all block errors and a final partial block total $o(K)$, proving the assertion for every cross-index pair.

These estimates give the martingale limit of [the critical rotation profile, §3](CollatzRotationProfile.md) with time divided by $K$, centered counts divided by $\sqrt K$, and no stagger. To specify its use, replace the increments of the second coordinate in a pair by independent signs of magnitude $1/2$ after its first gap $\le\varepsilon\sqrt K$. The diagonal predictable brackets of the scaled centered processes tend to time divided by four. The preceding estimates make every off-diagonal bracket $o_{\Pr}(1)$ uniformly, because the active sign products are predictable. The bounded-step martingale limit thus gives independent Brownian drivers. Follow the first coordinate in each pair after the indicated contact. For $G>0$ take $0<\varepsilon<G$ and use Brownian crossing continuity. In the actual pair over the next $\lfloor\varepsilon K\rfloor$ bits, the maximal change in its signed gap is $o_{\Pr}(\sqrt K)$ in the successive limits $K\to\infty$, $\varepsilon\downarrow0$. If this much time remains the failure of actual merger costs $O(\sqrt\varepsilon)+o_K(1)$ by the polynomial offset bound and fair pair estimate. The same argument starts at time zero for $G=0$. Thus (3) converges as claimed for one index and to independent copies for two. All coordinate marginals are continuous. First and second moments for the conditional mass of each rectangle now give the asserted convergence in probability.

### Matching

For each $i\bmod 2^{t_0}$ match indices of the two lists so that (3) lies in the same rectangle of a finite mesh as often as possible, splitting masses when necessary. This is a coupling of the two uniform lists. On a fixed bounded box the unmatched mass tends to zero in expectation by the preceding empirical convergence. The tails can be made arbitrarily small by enlarging the box. With mesh at most $\eta$, the two coordinatewise count discrepancies on the matched part are $\le\eta\sqrt K$.

At $t_0$ each corresponding pair of starts differs by at most $3^g PB$. Each depth exceeds $W+\alpha g$ with probability $1-o(1)$ by the single-coordinate binomial tails and the margin $K^{3/4}$. All intercepts are polynomial except with probability $o(1)$. These marginal facts also hold on the coupling, since each index has the uniform distribution for each prefix. On this event the normalized offset between corresponding states is polynomial by cancellation of the affine parts because the smaller slope times the start difference is at most one, and the two intercepts cost at most their sum. Spend $O(\log K)$ further bits reducing the square-root offset moments to constants. The expected count gap increases by $O(\sqrt{\log K})$ at most. The fair pair estimate through $n_0$ bounds the chance of failing to match either label by $O(\eta)+o(1)$ on the good matched prefixes, uniformly. Sending first $K$ to infinity, then the box size to infinity and $\eta$ to zero proves (2). The subsequence argument gives uniformity in all stated parameters.

## 2. Applying the comparison at a fixed fraction of the bits

Let $N=\lfloor\delta k\rfloor$ with fixed $0<\delta<0.005$. Use the low $N$ bits of $t$ and the charged pair defined in the introduction. If the charged states agree by $N$ then their labels agree. The survival probability is $O(N^{-1/2})$ by the fair pair estimate. The absolute gap is a submartingale, whose conditional mean increment is zero away from zero and is 1 at a zero gap with odd offset. The [bound on visits to zero, §2](CollatzFairPairProof.md) gives
$$
                1\le \mathbb E G_N\uparrow L<\infty .
$$
Moreover $\mathbb E G_N^3=O(N)$ since at a positive gap $v$ the mean cubic increment is at most $3v$ by the fair signed increments, and at zero it is at most one. The normalized offset has uniformly bounded square-root moment. We may ignore offsets above $k^{10}$ at cost $o(k^{-1/2})$.

After ordering by charge, the two states on the remaining binary suffix are
$$
            w=3^p Z+b,\qquad 3^{G_N}w+c,
$$
with $0\le p\le N+1$, $0\le b\ll 3^p$, and $|c|/3^{G_N}\le k^{10}$ on the retained prefixes. Here $Z$ runs over $H=2^{k-N}$ consecutive integers starting at $H$. For the intercept bound one can take the low-bit representative in $[1,2^N]$ for the octave $(2^k,2^{k+1}]$, so the first input at zero suffix is in that range and the second is in $[2,3\cdot2^N)$. The divided affine intercept contribution is bounded by one, giving the stated bound. Restrict for now to $G_N\le C\sqrt k$. The progression estimate of Section 1 applies since $p\le0.01\log_2 H$ for large $k$. The resulting consecutive interval may be shifted to $[Y,2Y)$ at cost $O(1/H)$, where
$$
                      Y=3^p H,\qquad y=\log_2 Y=k-N+\alpha p.
$$
Changing the orientation of the two coordinates if necessary, apply the finite-selection case of [the conditional critical sets comparison, §3, (5)](CollatzCriticalSets.md) to $w,3^{G_N}w+c$ on this full octave. The hypotheses hold because $G_N=O_C(\sqrt y)$ and $|c|\le\exp(O_C(\sqrt y))$. Brownian nonmeeting at separation $G_N/(d\sqrt y)$ has probability $\operatorname{erf}(\sqrt d\,G_N/\sqrt y)$. The two labels are independent Bernoulli with mean $h$ in case of nonmeeting and identical otherwise. Equivalently, subtract the joint zero probability from the appropriate one-coordinate zero probability. Therefore on every retained prefix the oriented mismatch probability is
$$
             h(1-h)\operatorname{erf}(\sqrt d\,G_N/\sqrt y)+o_C(1).
$$
If $h=0$ or $1$ this formula follows already from the two individual progression estimates and ordinary octave means.

The error is charged only on surviving prefixes and thus contributes $o_{C,\delta}(k^{-1/2})$. The omitted probability for $G_N>C\sqrt k$ is $O(\delta C^{-3}/\sqrt k)$ by the third moment. Sending $k$ to infinity and then $C$ to infinity proves, for each fixed $\delta$,
$$
 \Pr\{f(t)=1,f(3t-1)=0\}
   =h(1-h)\mathbb E\operatorname{erf}(\sqrt d\,G_N/\sqrt y)
                             +o_\delta(k^{-1/2}).
$$
Here $y$ is defined on all prefixes using the smaller charge. Since $y/k=1+O(\delta)$ uniformly for large $k$, expansion of the error function with an absolute cubic remainder gives
$$
 \sqrt k\,\mathbb E\operatorname{erf}(\sqrt d\,G_N/\sqrt y)
     =2\sqrt{d/\pi}\,\mathbb E G_N
       +O(\delta\mathbb E G_N+\mathbb E G_N^3/k)
     =2\sqrt{d/\pi}\,\mathbb E G_N+O(\delta).
$$
Take $k\to\infty$ and then $\delta\downarrow0$ for the exact-fate assertion.

## 3. Late deadlines

The difference between $U_k$ and the exact-fate event costs $o(k^{-1/2})$. Indeed take $N=\lfloor0.005k\rfloor$. When the pair merges by $N$, both shortcut first-hit clocks agree, since neither path reaches 1 before that time. The monotonicity of the deadlines excludes any loss on these prefixes. On surviving prefixes at least one finite clock must exceed its own deadline for the two tests to differ.

For either path, let $q$ count its odd inputs through $N$ steps and let $e$ be its initial charge, 0 or 1. Its conditional law at $N$ is on a progression of stride $3^{q+e}$ and length $H=2^{k-N}$. By [the progression estimate, §6](CollatzProgressions.md) and [the density and clock estimates, Theorem 2](CollatzDensityClocks.md), its finite remaining clock is tight on the scale $\sqrt k$ about $(k-N+\alpha(q+e))/d$, uniformly as a subprobability law. The total center is
$$
           N+(k-N+\alpha(q+e))/d=k/d+\alpha(q-N/2+e)/d .
$$
On $|q-N/2|\le B\sqrt k$ for fixed $B$, the conditional finite late probability is consequently $o_B(1)$, by either deadline since $D_{k+1}-1\ge D_k$. Multiply by survival probability $O(k^{-1/2})$. On the exceptional prefixes the estimate
$$
       \Pr\{\text{survival through }N,\ |q-N/2|>B\sqrt k\}
                          \ll k^{-1/2} e^{-c B^2}\qquad(B\ge1)
$$
holds by the dyadic splitting in [the local fractions note, (17)](CollatzLocalFractions.md). Both individual paths have fair fresh parities and the same survival estimate applies at each intermediate time. Sending $k$ to infinity and then $B$ to infinity proves the claim, and hence (1).

The coefficient $L$ also has an elementary convergent series representation. It is 1 plus the sum over depths $n\ge0$ of the probability of a zero gap with odd offset at depth $n$, by the conditional increment formula. Every summand is a finite binary count and convergence follows from the bound on visits to zero. The remainder satisfies $L-\mathbb E G_N=O(N^{-1/2})$. In fact by the bound on visits to zero applied at time $N$ it is at most a constant times the sum of the survival probability at $N$ and the expected square root of the normalized offset there. For the latter, condition at $m=\lfloor N/2\rfloor$. Absorption gives zero offset thereafter. On surviving prefixes apply the contraction over $N-m$ steps. Its additive term then costs $O(\Pr(\text{survival through }m))$ after averaging, and the starting moment is bounded and multiplied by an exponentially small factor. This proves the stated remainder. The factor $h(1-h)$ remains undetermined. The asymptotic formula alone gives no reason for its vanishing.

### A quantitative relaxation and a single-prefix test

Let $p_k=\Pr\{\tau(t)\le D_k\}$ under the same sampling as $U_k$. For the late deadlines, universal convergence is equivalent to
$$
          \liminf_{k\to\infty}
                \left(\sqrt k\,U_k-2p_k(1-p_k)\right)\le0 .           \tag{3a}
$$
In particular, it would suffice to prove $U_k\le 2p_k(1-p_k)/\sqrt k$ infinitely often. This comparison permits an allowance of order $1/\sqrt k$ whenever the certified and uncertified sets both have substantial mass. By the [clock law](CollatzDensityClocks.md), $p_k\to h$. The expression on the left before taking the liminf therefore tends to $(2\sqrt{d/\pi}\,L-2)h(1-h)$. The factor in parentheses is strictly positive, by the integer check below. The positive predecessor density theorem gives $h>0$ and $h<1$ in the event of a counterexample.

Here is the lower certificate $L\ge3.935937$. In the series for $L$ keep only the first 200 departure tests. Further discard a path as soon as it is absorbed, its gap $g$ exceeds 7 or its signed offset $c$ has $|c|>40\cdot3^g$. Every discarded term is nonnegative. Start at $(1,-1)$ with weight one. For each surviving state use the two equally likely transitions given by taking the lower input at 0 and 1, putting the upper input at $3^g$ times that input plus $c$, and reordering after the shortcut. These representatives compute the exact new gap and offset by cancellation. Let $A_n$ be the number of retained $n$-bit words ending at a zero gap with odd offset. With $S_0=1$, put $S_{n+1}=2(S_n+A_n)$. The [integer verifier](../checks/verify_pair_constant.py) gives
$$
     S_{200}=6324807852814359902864741869171230986492247440881407459155998,
     \qquad L\ge S_{200}/2^{200}>3.935937.
$$
The last rational bound gives $2\sqrt{d/\pi}\,L>2$ already from $3^{200}<2^{317}$ and $\pi<22/7$.

There is also a criterion requiring no decay rate on a single increasingly thin family of parents. Fix $A>0$ and set $j=\lfloor A\sqrt k\rfloor$. Then
$$
    \lim_{k\to\infty}\Pr\{\tau(t)\le D_k,\ \tau(3t-1)>D_{k+1}-1
                                     \mid 2^j\mid t\}
                    =h(1-h)\operatorname{erf}(\sqrt d\,A).           \tag{3b}
$$
Indeed write $t=2^j w$ with $w$ uniform in $(2^{k-j},2^{k-j+1}]$. The two states after $j$ steps are exactly $w,3^{j+1}w-1$, using $T(2z-1)=3z-1$ at each step on the second path. The same finite-selection comparison as in Section 2 gives the displayed probability for the exact fates. For either finite clock, the center including those $j$ steps is $k/d+O_A(\sqrt k)$ by the one-coordinate progression estimate and clock law. Hence finite lateness contributes $o(1)$ in this conditional sample. In particular a zero liminf in (3b) for any fixed $A>0$ would suffice for universal convergence.

## 4. The central deadline and a lower-bound criterion

Instead take $D_{k+1}\ge D_k+1$ with
$$
                D_k=k/d+\sigma z\sqrt k+o(\sqrt k),\qquad
                \sigma=\alpha/(2d^{3/2})
$$
for a fixed real $z$. Write $\phi$ and $\Phi$ for the standard normal density and distribution function. Then
$$
 \lim_{k\to\infty}\sqrt k\, U_k
    =2\sqrt d\left\{\frac{L+1}{2}\,h\phi(z)
       +Lh(1-h)\left(\frac{\Phi(\sqrt2 z)}{\sqrt\pi}
                              -\phi(z)\Phi(z)\right)\right\}.        \tag{4}
$$
The limit as $z\to+\infty$ agrees with (1). At $z=0$ the right side is strictly increasing in $h\in[0,1]$, since
$$
              0<\frac1{2\sqrt\pi}-\frac{\phi(0)}2<\frac{\phi(0)}2 .
$$
In particular for $D_k=\lfloor k/d\rfloor$, universal convergence is equivalent to
$$
          \limsup_{k\to\infty}\sqrt k\, U_k
                           \ge (L+1)\sqrt{d/(2\pi)}.                 \tag{5}
$$
Here we use the [positive predecessor density implication](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf) that a counterexample forces $h<1$. The central order of growth alone does not distinguish the two cases. The coefficient in (5) is independent of $h$.

### Joint clock limit for an affine pair

First, Section 1 also compares the joint laws of the two first-hit clocks in total variation when the list members and their affine companions start above $2^{n_0}$. Indeed the matching pairs coalesce coordinate by coordinate after equal elapsed shortcut times at most $n_0$, before any first hit. The matched clocks are exactly equal, even if infinite.

Take $Y=2^x$ with real $x\to\infty$, $w$ uniform on the integers in $[Y,2Y)$ and $a(w)=3^g w+c$ with $g/\sqrt x\to u\ge0$ and $|c|/3^g\le x^C$. The joint law of
$$
           \frac{1}{\sigma\sqrt x}
              \left(\tau(w)-x/d,\ \tau(a(w))-x/d\right)             \tag{6}
$$
has the following limit, allowing $+\infty$. Start standard Brownian motions at $0,2\sqrt d\,u$ and coalesce them on meeting. Read the two positions at time one. Keep each distinct position independently with probability $h$ and replace each discarded position by infinity. If the positions agree their marks also agree.

We justify this using repeated changes of scale. Fix $\gamma=1/200$ and start with $x_0=x$. At scale $x_i$ expose $r_i=\lfloor\gamma x_i\rfloor$ fresh bits of the lower input, preserving the order of the two original labels separately from any reordering by charge. Run both paths for $r_i$ steps. The prefix is uniform up to exponentially small error. Conditional on it, the lower-charge state runs over a progression of stride $3^p$ and length $2^{x_i-r_i}+O(1)$, where $p$ is the smaller of the two charges measured from the initial lower charge in this step. The charges are the initial relative charges 0 and $g_i$ plus the new odd counts. Thus $p\le r_i$. The other state is an affine companion with new gap $g_{i+1}$. The first progression point is $3^p(2^{x_i-r_i}+O(1))$ since the input residue contributes $O(1)$ after division by the stride, the initial normalized offset contributes $O(x_i^C2^{-r_i})$, and the divided affine intercept is bounded by one. All paths remain above 1 in this stage.

Except on a set of probability tending to zero, the new normalized offset is polynomially bounded by the square-root contraction. The new gap divided by $\sqrt{x_i}$ is tight by the individual binomial laws whenever the old scaled gap is tight. With gaps restricted to a fixed compact scaled range, the joint clock comparison applies uniformly and permits replacing the progression by a full octave at
$$
                    x_{i+1}=x_i-r_i+\alpha p .
$$
Its lower bound and that of the companion greatly exceed $2^{n_0}$ in the comparison. Rounding this new octave and shifting its left endpoint cost $O(2^{r_i-x_i})$. Accumulate $r_i$ shortcut steps for each clock. Each replacement compares the conditional remaining clock law before averaging. In the comparison process sample a fresh uniform input on the new octave. Iterating the triangle inequality therefore bounds the total discrepancy by the sum of the expected one-step total variation errors, without any requirement to preserve actual future parity prefixes. For any fixed number of stages this sum is $o(1)$, first making the compact truncation losses arbitrarily small by tightness. All statements can be taken uniformly at each fixed stage by subsequence selection.

Write $A_i=\sum_{j<i}r_j$ and let $R_i^1,R_i^2$ be the two cumulative charges in original coordinate order, starting at $0,g$. Directly,
$$
       x_i=x-A_i+\alpha\min(R_i^1,R_i^2),\qquad
       x_i/x\longrightarrow b^i,\quad A_i/x\longrightarrow (1-b^i)/d,
       \qquad b=1-d\gamma ,
$$
with the last two limits in probability by the binomial bounds. At each fixed stage the pair
$$
               Z_i^j=\frac{2\sqrt d}{\sqrt x}(R_i^j-A_i/2),
                           \qquad j=1,2,
$$
therefore converges to the specified coalescing Brownian pair at time $1-b^i$. Indeed each additional stage is exactly the one-index martingale limit in Section 1, with time horizon $r_i/x$ and variance rate $1/4$ before multiplying by $2\sqrt d$. That argument uses only that the initial slope is odd, the scaled charge gap is bounded and the normalized offset is polynomial. The limit applies conditionally on each incoming state, uniformly on compact scaled gaps by subsequence selection and continuity of coalescing Brownian motions in their starting positions. Iterating gives the assertion, with coincident limiting starts retained as one path.

At the end of stage $i$, conditional on the resulting octave and affine relation, the label law on the two coordinates is given up to $o(1)$ by [the conditional critical sets comparison, §3](CollatzCriticalSets.md). Indeed the gaps normalized by $\sqrt{x_i}$ are tight for each fixed $i$. For $h\in\{0,1\}$ the same assertion follows from the marginal laws by the progression estimate. The conditional probability of distinct Brownian survivors for assigning the two marks is
$$
     \operatorname{erf}(\sqrt d\,g_i/\sqrt{x_i})
       =\operatorname{erf}\!\left(\frac{|Z_i^1-Z_i^2|}{2\sqrt{x_i/x}}\right).
$$
This is exactly the Brownian nonmeeting probability over the remaining time in the limit. On each finite clock, (6) differs from the corresponding $Z_i^j$ by a quantity tight on scale $\sqrt{x_i/x}$, in the successive limits $x\to\infty$ then $i\to\infty$. More explicitly the remaining marginal first-hit clock is centered at $(x_i+\alpha(R_i^j-\min_l R_i^l))/d$ and has finite-mass fluctuations tight on scale $\sqrt{x_i}$ by [the density and clock estimates](CollatzDensityClocks.md). For the higher coordinate use the single progression comparison with stride $3^{g_i}$, which is permitted since $g_i=O(\sqrt{x_i})$ on each compact truncation. The limiting marginal Gaussian tail bound is independent of $i$. Adding $A_i$ and subtracting $x/d$ gives $\sigma\sqrt x\,Z_i^j$ exactly at the center.

Consequently, for fixed $i$, the limiting two positions at time $1-b^i$ with the correct final marks approximate (6) with errors tending to zero in probability as $i\to\infty$. They may be coupled with the Brownian experiment by using its actual time-one marks, since the conditional marking probabilities just proved depend only on current separation and remaining time. Brownian continuity finishes the proof of (6). This argument does not require independence of a terminal label and its residual clock fluctuation.

### Small separation and orientation

Return to a prefix of length $N=\lfloor\delta k\rfloor$ as in Section 2. Let $D$ now denote the signed charge of the second path minus that of the first at this time, so $|D|=G_N$. Its mean is 1 by the signed martingale. In particular
$$
            \mathbb E D_+=\tfrac12(\mathbb E G_N+1).
$$
With the same $y$ as in Section 2, apply the joint clock comparison and (6) to the remaining pair. The scaled Brownian starts are 0 and $v=2\sqrt d\,G_N/\sqrt y$. The two standardized thresholds, in parent and child order, are
$$
  z_1=\frac{D_k-N-y/d}{\sigma\sqrt y},\qquad
  z_2=\frac{D_{k+1}-1-N-y/d}{\sigma\sqrt y}.
$$
They satisfy $z_1\le z_2$. Thus a coalesced pair contributes zero to the loss probability. On surviving prefixes with both counts within $B\sqrt N$ of $N/2$, the thresholds and scaled gaps are bounded for fixed $B,\delta$. All limiting errors are uniform there by subsequence selection, since each limiting marginal clock has no finite atom. As before, omit large offsets, and charge the uniform $o(1)$ only on survival. For each coordinate count $q$, the splitting proof of (17) in [the local fractions note](CollatzLocalFractions.md) gives
$$
 \Pr\{\text{survival through }N,\ |q-N/2|>B\sqrt N\}
                         \ll e^{-cB^2}/\sqrt N
$$
with absolute constants, using $N$ as the initial length in that splitting. Send $B$ to infinity after $k$ for each fixed $\delta$. The total error in replacing the loss by its conditional Brownian probability is then $o_\delta(k^{-1/2})$.

For distinct survivors at ordered positions $s<t$, the killed two-particle density is
$$
      \phi(s)\phi(t-v)-\phi(t)\phi(s-v)
       =v(t-s)\phi(s)\phi(t)+O_{L^1}(v^2)
$$
by reflection and the integrable second derivative of $\phi$. In the linear term replace both thresholds by $z$. The error is $O(v(|z_1-z|+|z_2-z|))$, since both marginals of $(t-s)\phi(s)\phi(t)\mathbf1_{s<t}$ have bounded densities. For the lower charge $p$ defining $y$,
$$
      |z_1-z|+|z_2-z|
          \ll_z \delta+ |p-N/2|/\sqrt k + o(1).
$$
We have $\mathbb E G_N^2\ll\sqrt N$ by Cauchy–Schwarz from the first and third moments. Also $\mathbb E [(p-N/2)^2\mathbf1_{\{\text{survival}\}}]\ll\sqrt N$ by integration of the preceding tail bounds on the two counts and the bounded initial charges. Cauchy–Schwarz gives $\mathbb E[G_N|p-N/2|]\ll\sqrt N$. The quadratic remainder and the threshold replacements therefore cost $O_z(\sqrt\delta)+o_\delta(1)$ after multiplication by $\sqrt k$.

When $D>0$, the parent is the lower position, and its success with the upper child failing contributes the linear coefficient
$$
       h\int_{s\le z<t}(t-s)\phi(s)\phi(t)\,ds\,dt
         + h(1-h)\int_{s<t\le z}(t-s)\phi(s)\phi(t)\,ds\,dt .
$$
When $D<0$ only the second term applies. The first integral is $\phi(z)$ and the second is $\Phi(\sqrt2 z)/\sqrt\pi-\phi(z)\Phi(z)$ by integrating the Gaussian derivative. Multiply by $v$ and average, using $y/k=1+O(\delta)$, $\mathbb E G_N\to L$ and $\mathbb E D_+\to(L+1)/2$. Sending $k\to\infty$ and then $\delta\downarrow0$ yields (4).
