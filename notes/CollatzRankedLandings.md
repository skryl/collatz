# Ranked masses of exact first landings in power-width intervals

[Translation powers](CollatzTranslationPowers.md) · [Grouped clocks](CollatzGroupedClocks.md) · [Record runs](CollatzRecordRuns.md)

In a typical interval of power width, the distribution of the first landing site and the exact two costs is concentrated on a bounded number of triples, up to any fixed tolerance. We identify the limiting ranked masses and the joint sampling law of their clocks. The bounded-support approximation upgrades several comparisons to total variation even though the record alphabet grows. For complete critical runs it gives a lower bound uniform over all prescribed lists of offsets.

## 1. Results

Use the shortcut map $T$, $x=\log_2 X$, $\alpha=\log_2 3$, $d=1-\alpha/2$ and $\sigma_0^2=1/(4d^3)$. Fix
$$
       0<\lambda<1,\qquad 0<\rho<1-\lambda,\qquad
       H=X^{\lambda+o(1)},\qquad R=\lfloor X^\rho\rfloor ,
$$
where $X,H$ are integers. For a positive start let
$$
                  \mathcal R(n)=(y,L,Q)
$$
record its first landing site in $[1,R]$, number of shortcut steps to that landing, and number of odd inputs before it. A start in $[1,R]$ gets zero costs. Assign a separate common symbol to any path never entering. Write $\mathcal R(n;l,q)$ for the record with initial elapsed costs $l,q$ added, leaving that symbol fixed.

Choose a uniform integer $M\in[X,2X)$ and take the conditional distribution $\pi_M$ of $\mathcal R(M+n)$ for uniform integer $0\le n<H$. Let $p_X$ be its masses in decreasing order padded by zeros. Define
$$
                       s=1-\lambda-\rho>0 .
$$

Start a coalescing system on the real line with variance rate $\sigma_0^2$ and run it for time $s$. This gives a random nondecreasing map $F_s$ from initial to terminal positions. Push the centered Gaussian measure of variance $\lambda\sigma_0^2$ forward by $F_s$, independently of the system. Let $p$ be the ranked masses of that random measure. It is purely atomic almost surely, as detailed below.

**Ranked law.** In the norm topology of $\ell^1$,
$$
                         p_X\ \Longrightarrow\ p .                  \tag{1}
$$
In particular
$$
      \mathbb E_M \sum_z\pi_M(z)^2
                 \longrightarrow
                \frac2\pi\arcsin\sqrt{\frac{s}{1-\rho}} .           \tag{2}
$$

**Sampling law.** For any fixed number of samples from $\pi_M$, independent given $M$, the joint limit of their partition by **exact equality of records** and their normalized clocks
$$
             \left(\frac{L-(1-\rho)x/d}{\sqrt x},\
                   \frac{Q-(1-\rho)x/(2d)}{\sqrt x}\right)          \tag{3}
$$
is as follows. Start particles at independent $N(0,\lambda\sigma_0^2)$ positions and run one coalescing system for time $s$. Use the terminal equality partition and the pair $(\alpha w,w)$ at each terminal position $w$. Equivalently sample the positions independently given the random pushforward measure above. A sample of the extra symbol has probability tending to zero. The same partition law holds if using equality of just the elapsed steps, just the odd costs, or their sums.

The proofs use [Translation powers](CollatzTranslationPowers.md), TP, [Count reset](CollatzCountReset.md), CR, [Rotation profile](CollatzRotationProfile.md), RP, and the [fair pair estimates](CollatzFairPairProof.md).

## 2. Projecting to a common angular argument

Write $V$ for a cumulative integer depth, $j\ge0$ for an angular index, and
$$
   P(V,j)=V+\lfloor\alpha j\rfloor,\qquad b(V,j)=3^j2^{-P(V,j)},
   \qquad R_{V,j}(U)=\mathcal R(\lfloor b(V,j) U\rfloor;P(V,j),j).
$$
The scaled index is $(j-V/(2d))/\sqrt x$.

Fix $0<\tau<\lambda$ and take depth $V=\lfloor\tau x\rfloor$. By TP §§2,6 the conditional law $\pi_M$ is approximated by a mixture of the records
$$
                   R_{V,j}(M+t)
$$
with $t$ uniform real on $[0,H]$ independent of the index. The index law is a deterministic subprobability on finitely many bins. To be precise, choose the steps of TP §6.1 with $\epsilon=1-\lambda-\rho$. Use the scalar Gaussian transitions of TP (10), killing paths outside the meshes and taking the representative indices prescribed there. At fixed $\tau$ the approximation error in summed absolute masses tends uniformly in $M$ to zero in the successive limits $X\to\infty$, bin size to zero and box size to infinity. Indeed test any subset of records in the one-coordinate version of TP (8), starting at depth zero. The error on each stage is uniform over all such subsets and translations. The Gaussian probabilities can replace the one-site bin weights with vanishing error at each fixed mesh. Taking the supremum over subsets proves the assertion for the finite measures. The scaled index law converges in those limits to $N(0,\tau\sigma_0^2)$ by addition of the independent Gaussian increments and vanishing rounding and killing errors.

For $r$ samples take independent copies of these indices and shifts. The summed error increases by at most a factor $r$. Now change the shifts to a **single common** independent $t'$. At each fixed index TP (13) bounds the probability of record disagreement over $M,t,t'$ by
$$
               O\left(\sqrt{\frac{\lambda-\tau}{1-\lambda-\rho}}\right)+o(1).
                                                                    \tag{4}
$$
The proof there tests exact charged merger before either trajectory can reach $R$. The bounds are uniform in the bins. Thus the same estimate times $r$ suffices after averaging over the indices. Finally $U=M+t'$ may be replaced by a uniform real on $[X,2X]$ with $O(H/X)$ total variation error.

## 3. Stopping the angular descent above $R$

We record the needed angular claim. Suppose $U$ is uniform real on $[X,2X]$. Fix $0<\tau<1-\rho$ and let $V=\lfloor\tau x\rfloor$, with a fixed finite list of indices satisfying
$$
                  (j_i-V/(2d))/\sqrt x\longrightarrow a_i .
$$
For $R_{V,j_i}(U)$ the limit of the equality partition and (3) is given by one coalescing system from $a_i$ run for time $1-\rho-\tau$, with the same rule for the final clocks. We prove the claim without any assumption about the orbits continuing below $R$.

### 3.1. Intermediate projection

Fix $0<\beta<\min(1-\rho-\tau,d\rho/10)$. Stop at depth $V'=\lfloor(1-\rho-\beta)x\rfloor$ for the moment. Split $V'-V$ into a fixed number of approximately equal steps, with each decrement $v$ satisfying $v/d<\beta x/20$. On each step use the same upper mesh indices as in TP §2, and $T_*=\lfloor v/d\rfloor$.

In this calculation we use **unweighted full real intervals** with the same $U$ for all sites, and no spatial translations. TP (8) gives a one-step formula for the law of the record vector with error vanishing in the successive limits of §2. Indeed the CR (1) estimate holds at the current depth $W$ by TP §2.1 with $D_i=0$. The clocks through the comparisons in TP §2.2 remain above the threshold in the following sense. All states at the start of the step have size comparable to $2^{x-W}$, with $x-W\ge(\rho+\beta)x$. The comparison uses $T_*+o(x)$ steps and a further $\lfloor\beta x/10\rfloor$ fresh bits, so all inputs used stay above $R$ by $T(n)\ge n/2$. The charged mergers thus preserve the complete record vector. As in [Record runs](CollatzRecordRuns.md) (6), TP (8) applies to any joint event about these records with the same error. Even for equality events there is no loss depending on the alphabet size.

Here the transition probabilities at fixed bins can be replaced by the bin law of a **coalescing** Brownian step of duration $\lim v/x$. We specify why. Subtract the least current index $J$ from all indices and use the common real argument $b(W,J)U$. The relative delays are $p_i=P(W,j_i)-P(W,J)=\alpha(j_i-J)+O(1)$. At a common date the linear terms in the two states with charged gap $g$ cancel exactly after multiplying the smaller-charge state by $3^g$, up to the rounding terms, because all starts use one real argument. The argument has length $\asymp 2^{x-W}$ and thus supplies the necessary fair bits with exponentially small error. The initial $O(\sqrt x)$ delays, the lattice and short merger estimates and the driver construction are exactly those in RP §§2–3. The possible fractional phase of the common argument does not alter any of the fresh-bit or bounded rounding estimates.

In particular the one-copy conclusion there applies with $T_*/x\to(\lim v/x)/d$, giving variance $(\lim v/x)/(4d^3)$ over this step. Initially coincident limiting sites are covered by the same merger estimate, since after the delays their charged gap is $o_{\Pr}(\sqrt x)$ and the normalized offset is at most $\exp(O(\sqrt x))$. Restore the common initial translation in the scaled indices. Every coordinate has a continuous Gaussian marginal after the step, so bin boundaries have zero mass. This proves the stated replacement uniformly for bounded scaled indices by subsequences. The averaging translation in TP leaves the unweighted $U$ law unchanged up to $o(1)$ in total variation, so it makes no difference to these probabilities.

Apply this finitely many times. Up to vanishing summed absolute error the result is a mixture of the record vectors
$$
                     (R_{V',k_i}(U))_i ,
$$
using a fresh common $U$ independent of the entire bin history. In particular this independence does not require conditioning the original $U$ on any chosen count event. The mixture uses the rounded coalescing transitions and kills a history on leaving the boxes.

When the bins are refined and boxes enlarged, the scaled indices
$$
                  w_i=(k_i-V'/(2d))/\sqrt x
$$
and their partition by exact equality converge jointly to the positions and equality partition after time $1-\rho-\beta-\tau$ from $a_i$. For clarity, the finite-dimensional coalescing transition in positive time is continuous in the starting positions as in RP §5. Its equality partition can be included in this continuity. For each pair the meeting probability after time $t>0$ is
$$
                  \operatorname{erfc}\left(\frac{|u-v|}{2\sigma_0\sqrt t}\right)
$$
from initial positions $u,v$. In a joint subsequential limit equality recorded before passage to the limit implies equality of the limiting positions. The reflection formula gives convergence of the equality probabilities to the exact limiting ones, so there are no missing identifications.

Rounding two distinct coordinates to a common bin adds vanishing probability by the same argument and the shrinking mesh. At fixed mesh and box size take $X\to\infty$ first, so each deterministic representative converges to the upper bin endpoint in scaled coordinates. The assertion follows by finite iteration, using the Gaussian tails for the boxes.

### 3.2. The remaining descent

For one terminal index $k_i$ put $n=\lfloor b(V',k_i) U\rfloor$. Uniformly in the index,
$$
                       \log_2(n/R)=\beta x+O(1).
$$
The marginal law permits the use of $\lfloor 2\beta x/d\rfloor$ fair parity bits up to an exponentially small error by the choice of $\beta$. In fact $b(V',k_i)U$ is uniform on an interval with length comparable to $2^{(\rho+\beta)x}$, so incomplete periods cost exponentially little. Up to this date $q_t-t/2$ is $O_{\Pr}(\sqrt{\beta x})$ simultaneously in $t$, by the maximal inequality for the centered binomial walk. The intercept in $T^t n=3^{q_t}2^{-t}n+F_t$ is at most $x^{10}$ throughout except with probability $o(1)$ by the square-root moment contraction in CR §3.2. This is negligible compared with $R$.

Consequently with probability tending to one there is a first hit of $[1,R]$ by the indicated date. Its additional costs are
$$
       \frac{\beta x}{d}+O_{\Pr}(\sqrt{\beta x}),\qquad
       \frac{\beta x}{2d}+O_{\Pr}(\sqrt{\beta x}) .
$$
Indeed the depth $t-\alpha q_t$ differs from $dt$ by $O_{\Pr}(\sqrt{\beta x})$ and crossing the landing threshold is sandwiched between depth levels $\beta x+O(1)$. The tightness constants here can be taken independent of $\beta$ in the successive limits by the maximal inequality.

Adding $P(V',k_i),k_i$ gives the normalized pair (3) within $O_{\Pr}(\sqrt\beta)+O(x^{-1/2})$ of $(\alpha w_i,w_i)$, using $1+\alpha/(2d)=1/d$. Equal terminal indices give exactly the same records. If two terminal indices differ but the records or any one of the three costs agree, their scaled positions must differ by at most $O_{\Pr}(\sqrt\beta)+O(x^{-1/2})$. To see that this costs vanishing probability, first fix a small distance $\zeta>0$. The probability that the clock errors exceed $\zeta$ tends to zero in the successive limits including $\beta\downarrow0$. The limiting probability of two distinct terminal positions at distance at most $C\zeta$ vanishes as $\zeta\downarrow0$, by §3.1 with the partition included and the positive limiting duration. This excludes extra identifications and proves the angular claim.

### 3.3. Back to the samples

The angular claim is uniform on compacts of scaled initial positions in bounded continuous tests of clocks and the finite partition. Indeed the proof works for every convergent sequence of such positions and the limit is continuous there. Apply it to the mixtures in §2. After refining the first projection and enlarging its boxes, we obtain independent Gaussian starting positions of variance $\tau\sigma_0^2$ followed by a single coalescing system of duration $1-\rho-\tau$. The discrepancy in bounded tests is at most a constant times (4) in the limsup. Let $\tau\uparrow\lambda$ to prove the sampling law.

## 4. From sampling to a ranked mass vector

Construct the limiting map $F_s$ first on rational starting positions by consistency of the coalescing systems and preservation of order. On any rational interval $[a,b]$, the number of distinct terminal points from a finite ordered subset has expectation bounded by
$$
                            1+\frac{b-a}{\sigma_0\sqrt{\pi s}},
$$
by summing adjacent nonmeeting probabilities. Increasing these subsets to all rational positions shows that their terminal set is almost surely finite on each bounded interval. Use the right limits to extend $F_s$ to the line. This gives a measurable nondecreasing map, almost surely with countable range. At each fixed finite list of inputs the joint coalescing law, including the equality partition, follows by right approximation and the continuity in §3.1. Thus the Gaussian pushforward is purely atomic, and independent samples from it give the asserted limiting partition.

For a decreasing nonnegative sequence $p'$ with sum at most one write $s_k(p')=\sum_j (p'_j)^k$. These functions for $k\ge2$ are continuous for coordinatewise convergence on this compact set, by $p'_j\le 1/j$. The probability that each of several disjoint batches of samples is internally equal, leaving their cross relations unrestricted, is the expectation of the corresponding product of $s_k$ functions. Hence the sampling law gives convergence of all their joint moments. The $s_k$ separate points, since they determine the measure $\sum_j (p'_j)^2\delta_{p'_j}$ by compact moment determinacy and hence all positive entries with their multiplicities. This proves convergence in distribution for coordinatewise convergence. Since the limit has sum one almost surely, the expected tails vanish in the successive limits by convergence of each finite partial sum. Truncating the sequences in bounded Lipschitz tests proves (1).

For two sampled positions the reflection formula integrates to
$$
       \Pr(\sqrt s\,|G_1|\ge\sqrt\lambda\,|G_2|)
                =\frac2\pi\arctan\sqrt{s/\lambda}
$$
for independent standard normals $G_1,G_2$, by rotational symmetry. Since $s+\lambda=1-\rho$, this proves (2).

## 5. Consequences

### 5.1. Total variation for whole groups

Use [Grouped clocks](CollatzGroupedClocks.md) with $\epsilon=1-\lambda-\rho$, retaining all its hypotheses and allowing the choices inside its supremum. Denote the group of complete records sampled with the common $\mathbf n$ by
$$
       Z_i=\big(\mathcal R(a_{ij}+b_i+A_i(\mathbf n))\big)_j .
$$
Let $Z_i^*$ use $\mathcal R(a_{ij}+t_i)$ with independent uniform integers $0\le t_i<H$ across groups and the same $t_i$ for all sites of each group. Then for their conditional laws at fixed anchor data one has
$$
        \mathbb E_{\mathbf a}\sup_{A,b}
          \big\|\mathcal L((Z_i)_i\mid\mathbf a)
                  -\mathcal L((Z_i^*)_i\mid\mathbf a)\big\|_{\rm TV}
                        \longrightarrow0 .                          \tag{5}
$$
This holds also with the simultaneous $O(H)$ changes to anchors allowed there, and hence for any statistic of all these records.

To justify the tightness needed at the chosen anchors, write $T_K(\pi)$ for mass outside the $K$ largest atoms. It is Lipschitz with constant one in total variation since it is the minimum mass outside any set of cardinality at most $K$. Equation (1) implies
$$
           \lim_{K\to\infty}\limsup_X\mathbb E_M T_K(\pi_M)=0 .     \tag{6}
$$

This remains true if $M$ instead has atom bound $O(1/X)$ on $[cX,CX]$ for fixed $0<c<C$, by covering the range with finitely many comparable octaves. In doing so one may keep the same threshold since the argument used only $\log_2 R=\rho x+O(1)$, and one may decrease $\epsilon$ slightly wherever an upper bound on $R$ is needed. The same reasoning applies to TP (14) for variation under shifts of size $O(H)$.

For an anchor satisfying Grouped clocks (1), add a fresh independent uniform integer in $[0,H)$. The resulting location has the required atom bound. TP (14), applied there with the supremum over all shifts of the allowed size, transfers (6) to the original anchor and simultaneously to all its $O(H)$ neighbors. Indeed, total variation between complete record laws is a supremum over admissible subset tests. The indicator for such a test at an intermediate record simply uses the additional initial charges.

At each site choose the $K$ most frequent records under its comparison law. The expected total probability outside the resulting product set for the $Z_i^*$ is small by the preceding bound and a union bound. On that set at most $K^m$ atoms occur for $m$ sites in total. Each atom probability discrepancy is bounded by the supremum in Grouped clocks (3), since it is a product of group tests. Sum over these atoms at fixed $K$. The probability outside for the $Z_i$ is bounded by the outside probability for the comparison law plus the summed discrepancy. Letting $K\to\infty$ proves (5).

### 5.2. Sharp equality at prescribed shifts

Fix a positive integer $r$. For integer offsets $\mathbf D$ put
$$
   C(M,\mathbf D)=
     \Pr_{0\le n<H}\{\mathcal R(M+n+D_i)
                                    \text{ are all equal}\}.
$$
Then
$$
   \mathbb E_M\left|
       \min_{0=D_1<\cdots<D_r<H} C(M,\mathbf D)
                         -\sum_z \pi_M(z)^r\right|\longrightarrow0. \tag{7}
$$
For a lower bound use the $K$ most frequent records. TP (11) for each singleton subset bounds its simultaneous occurrence below by the $r$th power of its mass up to an error vanishing in mean uniformly in the data, even with the shifts and the choice of record in the supremum. These events are disjoint. Pay the error $K$ times, then use (6). For the upper bound, set $D_1=0$ and take the remaining shifts independently uniform on $[0,H)$. For each $n$ the other records are independently sampled from $\pi_{M+n}$. Replacing these laws by $\pi_M$ costs a vanishing error in mean by TP (14), since $r$ is fixed. Averaging over $n$ gives the desired sum. Conditioning on distinct offsets costs $O_r(1/H)$ and sorting preserves the test. This proves (7).

Thus the minimum converges in distribution to $\sum_j p_j^r$, which is strictly positive almost surely. For pairs its limiting mean is (2).

### 5.3. Which records occur on complete critical runs?

Fix $A,C>0$, $r\ge1$, and any $\eta_X\downarrow0$. Call a record $z$ frequent on runs if for **every** integer list $|D_i|\le CH$, at least $\eta_X H$ choices of $0\le n<H$ satisfy
$$
        \mathcal R(M+n+D_i+j)=z
          \quad\big(1\le i\le r,\quad 0\le j<\lceil2^{A\sqrt x}\rceil\big).
$$
Then
$$
          \mathbb E_M\,\pi_M\{z:\ z\text{ is frequent on runs}\}
                                    \longrightarrow1 .             \tag{8}
$$
Indeed for every fixed $\delta>0$ the [record runs theorem](CollatzRecordRuns.md) applies simultaneously to every singleton of mass at least $\delta$, since eventually $\eta_X$ is below its fixed positive lower density. The exceptional mass of smaller atoms is bounded by $T_K(\pi_M)+K\delta$. Take $K$ large using (6), then $\delta$ small.

Consequently a record sampled from almost any such interval can usually be reproduced on entire critical runs at all prescribed spacings, even with all the records of all runs required to be identical. This preserves exact subsequent fates and clocks. It does not determine which records lead to convergence. The assertion gives a lower bound for groups of critical misses when their record set has positive mass, without an estimate forcing that mass to vanish.
