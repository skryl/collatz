# Finite deadlines at the critical Collatz window width

Use the shortcut map $T$ which halves an even input and takes an odd input $n$ to $(3n+1)/2$. Let $L(n)$ be its first visit time to 1, including time zero, and $P(n)$ the number of odd inputs before this visit. Write $\dagger$ for failure, which misses every deadline. Let $h$ be the density of successful starts. With $(a,b)=(1,1),(1,0),(0,1)$ the cost $\tau=aL+bP$ on success measures ordinary time, shortcut time or the odd count, respectively. Put
$$
 \alpha=\log_2 3,\qquad d=1-\alpha/2,\qquad
 c=\frac{a+b/2}{d},\qquad \chi=a\alpha+b,\qquad
 \sigma_0=\frac1{2d^{3/2}},\quad \sigma=\chi\sigma_0 .
$$
Other logarithms are natural. These are the centers and standard deviations per square root of rank in the [single-start law](CollatzGaussianClocks.md). For integer $X\to\infty$ write $x=\log_2 X$. Replacing $x$ by $1+\lfloor\log_2 X\rfloor$ has no effect on any limit.

Choose $n$ uniformly from $1,\ldots,X$. The window contains $n+i$ for $0\le i<D$, even if some members exceed $X$. A miss means that none reaches 1 by deadline $k$. Write $M_X^{[k]}(D)$ for its probability.

## 1. The profile

Let $\kappa$ denote the inverse cost in the [early count range theorem](CollatzEarlyRange.md). Assume
$$
         \frac{\log_2 D}{\sqrt x}\to A\in[0,\infty),\qquad
         \frac{k-cx}{\sqrt x}\to t\in[-\infty,\infty].
$$

**Theorem 1.** Form the interval
$$
     I_A=\left[-\frac{A}{2d},\ \frac{A}{\kappa-\alpha}-\frac{A}{2d}\right].
$$
Start coalescing Brownian motions of variance rate $\sigma_0^2$ from this interval. They move independently up to meeting, then stay together. Let $N_u$ count the distinct time-one positions at or below $u$, with $N_{-\infty}=0$ and $N_{+\infty}$ counting all survivors. Then
$$
       \boxed{\displaystyle
           M_X^{[k]}(D)\longrightarrow
           \mathbb E(1-h)^{N_{t/\chi}} .}                           \tag{1}
$$
Here $0^0=1$. One can equivalently start from finite dyadic grids including the endpoints and take their increasing limit. Each distinct survivor receives an independent success mark with probability $h$. A successful survivor at position $v$ has centered cost $\chi v$ in the limit. There is no further independent Gaussian time for that survivor.

There is also a simple deterministic choice in the original window. Put $r=\lfloor\log_2 D\rfloor$ and $m_*=2^r\lceil n/2^r\rceil$. With probability tending to one, **if $m_*$ reaches 1, it is among the earliest arrivals for all three clocks simultaneously**. This assertion uses the exact integer clocks and allows ties.

The proof uses [the rotation profile](CollatzRotationProfile.md) and [the critical sets argument](CollatzCriticalSets.md), with extra clock bookkeeping at every merger and change of scale. These are paper inputs beyond the [Lean window theorem](CollatzWindowClocks.md). The corollaries in §§5–6 give comparison tests for $h=1$. Determining $h$ remains open.

## 2. Keeping the clocks through angular descent

For $s\in[0,1)$ and any integer $j$ put
$$
 U_{x,j}=2^{x+\{s+\alpha j\}},\quad z_{x,j}=\lfloor U_{x,j}\rfloor,
 \quad p_j(s)=\lfloor s+\alpha j\rfloor .
$$
Consider at index $j$ the exact pair
$$
       (p_j(s)+L(z_{x,j}),\ j+P(z_{x,j})),                         \tag{2}
$$
or $\dagger$ on failure. In every list of pairs below, remember the success flags, the equality partition of the successful **pairs**, and the centered second coordinates divided by the stated scale. Failure is an isolated symbol. One may compactify real coordinates by $\arctan$ and test by bounded continuous functions on this compact space, keeping both ends distinct from failure. The limiting successful coordinates are finite.

**Angular lemma.** For a fixed finite list $j_i/\sqrt x\to u_i$, subtract $x/(2d)$ from the successful second coordinates of (2) and divide by $\sqrt x$. Under uniform angle the recorded data converge jointly to the Brownian rule of §1 started at $u_i$. A successful second coordinate is the corresponding time-one position. Successful pairs are equal precisely within the same surviving class in the limiting partition. This also holds with angular density $(\log 2)2^s$.

### 2.1 Exact comparisons

We specify how to strengthen the label comparisons of the rotation profile. Give a state initial elapsed shortcut cost $l$ and odd charge $j$. If two states thereafter take the same number of steps to a common state with equal accumulated charge, their final charged pairs agree provided the initial elapsed costs agreed and neither visited 1 earlier. In the applications the starts have size $2^{x+O(\sqrt x)}$ and comparisons use fewer than $x/2$ steps per start, so the proviso follows from $Tn\ge n/2$. We may also spend steps to align initially unequal elapsed costs before applying the [fair pair bound](CollatzFairPairProof.md).

Adjacent indices in (2) agree exactly except with probability $O(x^{-1/2})$. Indeed if $p_{j+1}-p_j=e\in\{1,2\}$, apply $e$ steps at the lower index. For a fixed residue of $z_{x,j}\bmod 2^e$ the resulting state and $z_{x,j+1}$ have odd strides $3^b,3$ on the remaining bits, where $b$ is the count of odd steps in those $e$ steps. Their charge difference is $b-1$. The corresponding affine offset after ordering the charges is bounded since $U_{x,j+1}=3\cdot2^{-e}U_{x,j}$. Use the pair bound on $\lfloor x/4\rfloor$ further bits, with bounded density relative to a linear octave. For this calculation reveal the fractional part of $U_{x,j}$ and allow both choices of $e$ before restricting to the angular piece. Thus moving a fixed number of indices by $o(\sqrt x)$ costs $o(1)$ in probability even for the exact pairs.

Increasing all indices by an integer $J$ is equivalent to changing $s$ to $\{s+\alpha J\}$ and adding the common pair $(p_J(s),J)$. This preserves the equality partition. In particular shifting the angle by $\alpha$ changes any bounded Lipschitz test of the recorded data in $L^1$ by $o(1)$, using the adjacent-index bound and the common normalized shift $1/\sqrt x$. Every fixed nonconstant Fourier coefficient tends to zero by irrationality of $\alpha$. Trigonometric approximation in $L^1$ gives the weighted version of the angular lemma once the uniform version is proved.

### 2.2 One descent

We use §§2–4 of the rotation profile including (6) and (7) there. We first have distinct nonnegative limiting coordinates with the least equal to zero, subtracting the least index and shifting angle as above. Common shifts of the second coordinate must be restored when adding back that least index. Repeated limiting positions can be merged by the adjacent-index estimate.

Put $\theta=1/100$, $v=\lfloor\theta x\rfloor$, $T_*=\lfloor v/d\rfloor$, $y=x-v$. At a given index $j$ let $q(t)$ be the number of odd inputs in $t$ steps from $z_{x,j}$. Stop when $t-\alpha q(t)\ge v$ for the first time and put $q=q(t)$. For $l\ge q$ use
$$
          t_l=\lceil v+\alpha l\rceil,\qquad
          w_l=\lfloor 3^l2^{-t_l} U_{x,j}\rfloor.
$$
We have $t=t_q$. Discard crossings later than $T_*+\lceil x^{3/5}\rceil$ at cost $o(1)$. With initial pair $(p_j(s)+t_l,j+l)$ at $w_l$, its final charged pair agrees with (2) simultaneously for
$$
                q\le l\le q+\lceil\Delta\sqrt x+3x^{0.45}\rceil
$$
except on probability $O(\Delta)+o(1)$, for any fixed small $\Delta>0$.

Indeed at $l=q$ the difference from the actual crossing state is $O(x)$ at equal charges, by the record intercept estimate. Section 4 of the rotation profile applies the zero-gap pair bound at cost $O(\sqrt{\log x/x})$. Between $l$ and $l+1$ spend $t_{l+1}-t_l$ steps from $w_l$ to equalize elapsed costs. The charge difference is now $b-1$ where $b$ is the odd count in those steps, exactly the difference of exponents of the odd strides on the common suffix. The bounded offset costs $O(x^{-1/2})$ per comparison. These are the same stopped-prefix and progression estimates there, summed over all the indicated $l$ without conditioning on a count bin.

For the octave adjustment put $\delta=p_j(s)+t_l-v-p_{j+l}(s)\in\{0,1\}$. If $\delta=0$ then $w_l=z_{y,j+l}$. If $\delta=1$ the latter equals $2w_l+e$ with $e\in\{0,1\}$. In that case apply one shortcut step at the latter state, obtaining $w_l$ or $3w_l+2$ with added odd charge zero or one, respectively. The same odd-stride pair bound costs $O(x^{-1/2})$ per comparison, allowing both remainders. Thus the original pair is equal, except for the stated errors, to
$$
          (v,0)+\big(p_{j+l}(s)+L(z_{y,j+l}),\
                          j+l+P(z_{y,j+l})\big),                   \tag{3}
$$
with additions fixing failure. The extra $v$ in the first coordinate is common to every index.

For clarity, let $B_i$ denote Brownian paths started at $u_i$. The rotation profile uses the vector
$$
        V_i=\frac{j_i}{\sqrt x}
                     +\frac{q_i(T_*)-T_*/2}{d\sqrt x}
$$
and obtains $j_i+q_i(t)=T_*/2+\sqrt x\,V_i+O_{\Pr}(x^{2/5})$ at the individual crossings. Partition a large fixed box in the $V$ variables at mesh $\Delta$. For upper endpoints $b_i$ of one bin use
$$
           k_i=\lceil T_*/2+\sqrt x\, b_i+x^{0.45}\rceil .
$$
On that bin, except for the preceding errors, $l=k_i-j_i$ is in the comparison range. Thus one may use (3) at lower indices $k_i$.

The empirical comparison (6) of the rotation profile replaces the bin indicators, in these expectations, by the bin probabilities of $B(\theta)$. Indeed the lower test for a fixed bin is bounded and constant between the breakpoints of the lower floors and their octave wraps. There are $O(2^y+1)$ breakpoints for a fixed list. Freezing the test under the common translations of size $2^{v-(\log x)^2}$ therefore costs $o(1)$, exactly as in §4 there. This also applies to tests of the discrete equality partition. At fixed $\Delta$ and fixed box only finitely many bins are needed.

Subtract a common integer $J$ nearest to $v/(2d)$ from the lower indices, translating the uniform angle. The common first-coordinate change does not affect any test. The successful second coordinates relative to $x/(2d)$ are now the new lower second coordinates relative to $y/(2d)$, plus $J-v/(2d)=O(1)$. The adjustment of the lower indices from $k_i-J$ to $\lfloor\sqrt x\,B_i(\theta)\rfloor$ costs $O(\Delta)+o(1)$ in exact pairs by adjacency. Taking $x\to\infty$, refining the bins and removing the box cutoff gives the transition. In this transition the new centered values are still divided by $\sqrt x$. Equivalently one multiplies the normalized lower scores by $\sqrt{y/x}$.

### 2.3 End of the descent

The transition is uniform on compact sets of starting points by the same subsequence and Brownian continuity argument as §5 of the rotation profile. In particular nearly equal starts merge with probability tending to one before a fixed positive Brownian time by reflection. For the discrete partitions, use the same priorities in the independent driver construction. Contact times of distinct surviving paths have no atom at the observation time, and there are almost surely no competing simultaneous contacts. Thus both the attachment pattern and the positions converge under perturbations in this coupling.

Iterate for a fixed number $N$ of descents, $x_0=x$ and $x_{i+1}=x_i-\lfloor\theta x_i\rfloor$. By Brownian scaling and the Markov property we get the angular data at rank $x_N$ with indices $\lfloor\sqrt x B_i(t_N)\rfloor$, where
$$
               t_N=1-(1-\theta)^N,\qquad x_N/x\to1-t_N .
$$
Successful lower pairs have second coordinate centered at $x_N/(2d)$ and divided by $\sqrt x$. Rounding at intermediate steps is harmless by adjacency. For each fixed $N$ use compact cutoffs on the scaled positions and then tightness to remove them, as in (8) of the rotation profile.

In successive limits $x\to\infty$ and $N\to\infty$, the remaining contribution
$$
       \frac{P(z_{x_N,j})-x_N/(2d)}{\sqrt x}
$$
on success tends to zero in probability for every terminal index. Indeed $j$ is independent of the terminal uniform angle, and the one-start law gives tightness on the scale $\sqrt{x_N}$ on success. The angular weights are bounded by a constant times the uniform octave weights. Therefore the scores of distinct surviving successful paths agree with their Brownian positions up to vanishing errors. Distinct survivor positions are almost surely distinct at time one, and no merger takes place exactly at time one. Thus the probability of an extra equality between successful pairs from distinct survivors tends to zero. Paths already together have identical lower indices, hence exactly equal pairs.

Finally the successes of the surviving paths become independent Bernoulli marks of parameter $h$, jointly with their positions and partition. For each fixed attachment pattern the survivor position subprobability density at $t_N$ tends in $L^1$ to that at time one, as proved in §5 of the rotation profile. Test against any bounded continuous function of those positions by incorporating it into the limiting density. Approximate in $L^1$ by finite linear combinations of indicators of product boxes. On each box the angular integral for specified successes or failures factors at fixed angle into rotation averages for the success indicator or its complement. A side of length $b>0$ uses $b\sqrt x+O(1)$ consecutive rotations, with the two partial end weights negligible. The ratio to $\sqrt{x_N}$ tends to infinity in the successive limits. The [long-rotation estimate](CollatzRotation.md) thus gives the required means in $L^2$, as in (9) of the rotation profile. No random clock correction remains in this step. This proves the angular lemma.

## 3. A charged family on a common binary suffix

Let $Z$ be uniform among integers of $[2^y,2^{y+1})$ and take
$$
         w_i=3^{g_i}Z+b_i,\qquad
         0\le g_i\le C\sqrt y,\qquad |b_i|\le e^{C\sqrt y},          \tag{4}
$$
with integer data. Record the exact successful pairs
$$
                  (L(w_i),\,g_i+P(w_i)),                           \tag{5}
$$
or $\dagger$. The centered score is $(g_i+P(w_i)-y/(2d))/\sqrt y$.

**Theorem 2.** For a fixed finite list with $g_i/(d\sqrt y)\to u_i$, the scores, success flags and equality partition of (5) converge jointly to the marked Brownian rule from $u_i$. One may include simultaneously the discrete equality partitions of each of the two coordinates and of their sum. In the limit all these partitions on the successes are the same. In fact, except with probability $o(1)$, all three give the same weak ordering on those successes.

**Proof.** Use $j_i=\lfloor g_i/d\rfloor$, $p_i=\lfloor\alpha j_i\rfloor$, and first compare with $\tilde z_i=\lfloor3^{j_i}2^{-p_i}Z\rfloor$. Spend $p_i$ steps from $w_i$ and give $\tilde z_i$ initial costs $(p_i,j_i)$. As in [critical sets, §3](CollatzCriticalSets.md), the charges now differ by $g_i+q_i-j_i$, where $q_i$ is binomial with parameters $p_i,1/2$ under fair bits. This has bounded mean and expected absolute value $O_C(1+y^{1/4})$. The states on the remaining suffix have strides $3^{g_i+q_i},3^{j_i}$ and normalized offset at most $e^{O_C(\sqrt y)}$. A further $C'\sqrt y$ bits contract the square-root offset moment to $O(1)$ and increase the expected absolute charge difference by at most $O_C(y^{1/4})$. On another $\lfloor y/8\rfloor$ bits the fair pair estimate makes the final charged pairs equal except with probability $o(1)$. The period errors are exponentially small.

Take a uniform real point of the octave with integer part $Z$ up to negligible end errors, and let $s$ be its angle. The charged pairs at $\tilde z_i$ agree with (2) at rank $y$ except with probability $o(1)$. Indeed the angular floor, doubled if $p_{j_i}(s)=p_i+1$, differs from $\tilde z_i$ by a bounded amount. Doubling adds one shortcut step with no odd charge, exactly restoring the elapsed cost of (2) at a wrap. Use the fixed-shift pair estimate as the map from $Z$ to $\tilde z_i$ is injective and its range has length $O(2^y)$. The angular density is $(\log2)2^s$, so §2 gives the joint assertion for (5).

For any successful integer $w$ one has
$$
 L(w)=\log_2 w+\alpha P(w)+E(w),\qquad
       0\le E(w)=\sum_{\rm odd\ inputs\ } \log_2(1+1/(3v))
                    \ll\log(P(w)+2).                               \tag{6}
$$
Here $v$ denotes the current odd input. Multiply the successive ratios to obtain the identity. The inputs are distinct before a first hit, giving the bound. In (4), $\log_2 w_i=y+\alpha g_i+O(1)$. On success the odd counts are $O_{\Pr}(y)$ by the score convergence. Thus on the scale $\sqrt y$ the first coordinate in (5) centered at $y/d$ is $\alpha$ times the centered score up to $o_{\Pr}(1)$. The same holds for the sum centered at $3y/(2d)$ with multiplier $1+\alpha$. Different successful Brownian survivors are separated almost surely, and matching pairs give exact ties for every clock. This proves the ordering and partition assertions. All finite-list approximations are uniform on the displayed compact ranges by subsequences.

### A finite selection for growing families

Allow at most $Cy$ states in (4). Partition the bounded range of $g_i/(d\sqrt y)$ into cells of width at most $\xi$ with $O_C(1/\xi)$ cells, $0<\xi<1$. Keep one index of least and one of greatest charge in every occupied cell. Then, with probability at least $1-O_C(\xi^2)-o(1)$, **each state has the same final charged pair as a retained state of its cell**, allowing failure as a common symbol.

Indeed the proof of [critical sets, §3, equations (6)–(7)](CollatzCriticalSets.md) uses only the common suffix up to this last conclusion. After $\lfloor\eta y\rfloor$ steps the number of classes is at most $\eta^{-2}$ and the centered changes of all charges are at most $C_2\eta^{1/4}\sqrt y$ outside an event whose probability vanishes as first $y\to\infty$ and then $\eta\downarrow0$. Normalized offsets are polynomially bounded. After another $\lfloor y/8\rfloor$ steps the conditional expected number of classes in a cell containing neither retained representative is
$$
                 O_C(\xi^3+\eta^{1/4})+o_{y\to\infty}(1).
$$
This is the adjacent-gap sum minus the retained-pair survival probability there, using the uniform error-function estimate of [the rotation profile, (11)](CollatzRotationProfile.md). The elapsed cost is common, and the class test is equality of both state and accumulated charge before any possible visit. Sum over the cells and let $\eta\downarrow0$ to get the assertion. Here and below a bound with $o(1)$ after fixing $\xi$ can equivalently be read as a limsup bound.

For Brownian paths the analogous approximation holds simultaneously for every finite refinement. In a cell of occupied span $l$ the expected number of survivors not represented by its extremes is at most
$$
                 2d^{3/2}l/\sqrt\pi-\operatorname{erf}(d^{3/2}l)
                         =O(l^3)
$$
by order, consistency under restriction and reflection. These two estimates justify the use of the finite-list law without any union bound over the full family in (4).

## 4. Arbitrary sets of offsets and individual deadlines

Assume $\log_2 D=O(\sqrt x)$. Set $m=\lceil44\log D\rceil$ and let $q_i$ count odd inputs through $m$ shortcut steps from $n+i$, $0\le i<D$. On knowing just $n\bmod2^m$ choose **any** subset $\mathcal I$ of these offsets, with a clock $(a_i,b_i)$ and deadline $k_i$ for each. Allow $k_i=+\infty$ to test eventual success, or $-\infty$ to ignore an index. For each index set
$$
        u_i=\frac{q_i-m/2}{d\sqrt x},\qquad
        z_i=\frac{k_i-c_i x}{\chi_i\sqrt x}.                        \tag{7}
$$
Use the corresponding $c_i,\chi_i$ from the introduction.

**Theorem 3.** In the independent Brownian experiment of §1 start paths at the $u_i$ and retain their starting labels $i$. Call a survivor eligible if its time-one position is at most the greatest $z_i$ in its cluster. Write $N$ for the number eligible. Then
$$
 \Pr\{\text{every selected deadline is missed}\mid n\bmod2^m\}
                  =\mathbb E_B (1-h)^N+o_{L^1}(1),                 \tag{8}
$$
uniformly over the choices. The expectation integrates only the Brownian motions. The error is averaged in absolute value over anchor residues. Ties at equal starting locations use one path, so only the largest threshold there matters. Multiple tests at an index may likewise be included by duplicating that index. In particular (8) yields joint laws of window misses at different finite deadlines.

For a common threshold $z_i=z$ the right side extends continuously to arbitrary nonempty compact starting sets in a fixed bounded interval under Hausdorff distance, jointly in $z\in[-\infty,\infty]$. Thus any distributional limit of the random sets in (7) gives the corresponding mixture of Brownian probabilities unconditionally. For empty sets use probability one.

### 4.1 Reduction to the charged family

First sample on an octave $[2^{x'},2^{x'+1})$ with $x'=x+O(1)$ and put $y=x'-m$. The first $m$ steps of each start are above the target. The low bits specify the counts and intercepts on the common suffix $Z=\lfloor n/2^m\rfloor$. Up to negligible boundary errors this suffix is uniform on its octave. We obtain the states (4) with $g_i=q_i$ and
$$
                (L(n+i),P(n+i))=(m+L(w_i),q_i+P(w_i))              \tag{9}
$$
on success, and the same failure flag as at $w_i$. As in [critical sets, §4](CollatzCriticalSets.md) there are $O(1+m^2)=O(y)$ distinct charged states with probability tending to one, and the offsets are $e^{O(\sqrt y)}$ in absolute value. This follows by stopping the slopes at $1/D$, grouping by the crossing time and using the bounded span of the intercepts there. For bounded $D$ the class estimate holds directly. For multiple representatives of one class the actual pairs and initial locations are identical.

For a fixed number of selected representatives apply Theorem 2 conditionally on the low bits. At the odd count the change of centering from the suffix rank to $x$ is
$$
 \frac{P(n+i)-x/(2d)}{\sqrt x}
 = \sqrt{y/x}\,\frac{q_i+P(w_i)-y/(2d)}{\sqrt y}
      -\frac{m}{2d\sqrt x}+O(x^{-1/2}).
$$
Hence the Brownian starts shift from $q_i/(d\sqrt y)$ to $u_i$ up to $o(1)$. The scale factor tends to one. The translation $-m/(2d\sqrt x)$ accounts for the change of rank together with the initial odd count. At a successful start (6) also gives
$$
  \frac{\tau(n+i)-cx}{\sqrt x}
       =\chi\frac{P(n+i)-x/(2d)}{\sqrt x}+o_{\Pr}(1),               \tag{10}
$$
since $\log_2(n+i)=x+O(1)$ uniformly. The common elapsed shortcut time $m$ preserves all the exact ties of (5). Equations (9)–(10) prove (8) for a bounded number of representatives. The comparison is uniform, including thresholds tending to either infinity, by subsequences, tightness on success and continuity of each Brownian marginal. The discrete partitions and ordering on successful starts also converge in this comparison.

### 4.2 Uniformity in the number of tests

First allow only a bounded number of distinct thresholds in (7). Apply the mesh construction of §3 separately to each clock and threshold group, keeping the two charge extremes of each occupied cell. Every successful charged pair within a group is then represented, with error tending to zero as first $x\to\infty$ and then $\xi\downarrow0$. The Brownian comparison in §3 has the same property. Apply the finite-list result to the union of the selected representatives. This proves (8) for these groups, including real-valued deadlines. Applying the mesh just once to all the starts simultaneously also shows that the weak ordering on successful starts is the same for all three clocks with probability tending to one.

Here is a uniform continuity bound to permit arbitrarily many distinct thresholds. Keep all $u_i$ in $[-C,C]$. At every time $s\in[1/2,1]$ the expected number of surviving Brownian paths is at most $1+O_C(1)$ by the adjacent-gap reflection formula
$$
        1+\sum_{\rm adjacent}\operatorname{erf}
                (d^{3/2}(u_{i+1}-u_i)/\sqrt s)
$$
for sorted initial points. The probability of any merger after $1-\delta$ is $O_C(\delta)$ for $0<\delta<1/2$ by subtracting the two expectations, since each summand has derivative bounded by a constant times its initial gap. Freeze the clusters at $1-\delta$ and ignore further meetings. Each cluster maximum threshold is now fixed given the past, while its terminal position has conditional density bounded by $O(\delta^{-1/2})$. Changing every finite threshold by at most $\epsilon$ therefore changes the miss probability by
$$
                         O_C(\delta+\epsilon/\sqrt\delta).
$$
Thresholds outside $[-R,R]$ can first be replaced by the corresponding infinities at a cost tending uniformly to zero as $R\to\infty$. Indeed all positions lie between the two extreme paths, each with a Gaussian marginal. Round the remaining thresholds up and down at fixed mesh $\epsilon$, using inward and outward rounding at the two tails as well. These tests sandwich the actual miss event. The bounded-group comparison just proved applies on both sides. Send $R\to\infty$ and $\epsilon,\delta\downarrow0$ with $\epsilon/\sqrt\delta\to0$. This proves (8) on each octave.

For the full prefix through $X$, take finitely many consecutive dyadic octaves ending at $X$ up to endpoint errors. The same right side of (8) applies in each. The mean conditional mass of the remaining initial segment equals its unconditional mass, which can be taken arbitrarily small. The triangle inequality gives the stated $L^1$ error.

For continuity on compact starting sets one can use the two-extreme selection in each cell as in [critical sets, §2](CollatzCriticalSets.md), defining the common-threshold probability by infimum over finite subsets. For two sets within Hausdorff distance $\epsilon$, take nearby partners of the selected points in the other set. By consistency and the pair nonmeeting bound their changed positions cost $O_C(\epsilon/\xi)$ in probability, since meeting makes both terminal position and mark identical. Interchange the sets, use the $O_C(\xi^2)$ mesh error, and let $\epsilon$ and then $\xi$ decrease. The threshold continuity just proved is uniform. This proves the last assertion of Theorem 3.

### 4.3 The full interval and the distinguished start

Write $w=\log_2 D$. When $w\to\infty$, [critical sets, §5](CollatzCriticalSets.md) gives convergence in Hausdorff probability of
$$
        \left\{\frac{q_i-(m-w)/2}{w}:0\le i<D\right\}
               \longrightarrow [0,d/(\kappa-\alpha)] .
$$
This statement concerns only the prefix counts and is independent of $h$. Translating and scaling as in (7) gives exactly $I_A$. If $A=0$ the whole set tends to $\{0\}$ already by $m=o(\sqrt x)$. Thus (8) proves (1), including the two infinite time limits.

To locate $m_*$, its first $r$ steps are even. Conditional on $n\bmod2^r$ the integer $\lceil n/2^r\rceil$ has fair low bits up to $m-r$ with negligible period error. Hence the charge of $m_*$ is
$$
              (m-r)/2+O_{\Pr}(1+\sqrt m).
$$
Its initial location in (7) is therefore within $o_{\Pr}(1)$ of the least starting location. Add it to the finite mesh of §3. For fixed mesh size it and a least-charge representative have the same charged pair with probability tending to one, by the coincident-start case of Theorem 2. Brownian paths preserve order, so if that representative succeeds it is earliest among all successful representatives. The finite-list convergence of the discrete ordering and the mesh bound transfer the conclusion to all starts. This finishes Theorem 1.

## 5. Boundary checks and two arithmetic tests

Write $Q$ for the limit in (1), $\Phi$ for the standard normal distribution function and
$$
        z=\frac{t/\chi+A/(2d)}{\sigma_0}.
$$
At $A=0$ there is one starting point, giving $Q=1-h\Phi(t/\sigma)$. At $t=-\infty$ the limit is one. At $t=+\infty$ it is exactly the [unlimited miss profile](CollatzOverview.md), $\Psi_h(A/(\kappa-\alpha))$, using $\Psi_1=0$. At finite $t$ the first Brownian path from the left gives
$$
             1-\Phi(z)\le Q\le 1-h\Phi(z).                         \tag{11}
$$
If $h=1$ both are equalities. If $0<h<1$ the first inequality is strict, since the left path is eligible with positive probability and there are almost surely only finitely many survivors, who can all fail. If also $A>0$, the second inequality is strict. The two extreme paths have positive probability to remain distinct and both be below the threshold, by the positive density of nonmeeting Brownian pairs on the ordered region. Then the left one may fail and the right one succeed. Refining the starting set preserves this event by consistency.

The known [density implication](CollatzFormalReduction.md) gives $h>0$ and identifies $h=1$ with convergence to 1 for all positive integers. Here are consequences which avoid any Brownian quantity in the proposed arithmetic estimates.

* For $X=2^s$ take $r=\lfloor\sqrt s\rfloor$, $D=2^r$ and odd budget $k=\lfloor(s-r)/(2d)\rfloor$. Form gaps $g_i$ between starts through $X+D-1$ certified by that budget, including sentinels $0$ and $X+D$. Then
$$
       \text{Collatz}\quad\Longleftrightarrow\quad
       \liminf_{s\to\infty}\frac1X\sum_i(g_i-D)_+\le\frac12 .      \tag{12}
$$
Indeed the [gap identity](CollatzWindowClocks.md) gives the missed fraction exactly. Here $A=1$, $t=-1/(2d)$ and $z=0$. Thus one half is the smallest possible limit. For the other clocks the same comparison uses $k=\lfloor c s-\chi r/(2d)\rfloor$.
* For any $A>0$ and finite $t$ as in Theorem 1, let $R_X$ count anchors at which the window contains a hit by the deadline but the single dyadic multiple $m_*$ misses that deadline. Then
$$
          \text{Collatz}\quad\Longleftrightarrow\quad
                      \liminf_{X\to\infty} R_X/X=0.                \tag{13}
$$
Indeed $\lceil n/2^r\rceil$ is uniform up to a negligible end error through $X/2^r$, and the first $r$ even steps from $m_*$ cost $ar$, apart from a negligible initial segment. Since $c-a=\chi/(2d)$ the single-start law gives $\Pr(\tau(m_*)\le k)\to h\Phi(z)$. Consequently $R_X/X\to1-h\Phi(z)-Q$, and (11) with its strictness gives (13). Under universal convergence the earliest-arrival assertion of Theorem 1 gives this vanishing simultaneously for every choice of deadline.

Both tests concern the ordinary integer trajectories. The proof establishes the limiting comparison under either possible value regime of $h$. The estimates on the right of (12) and (13) are open.

## 6. A two-start test on one progression

There is a version of (13) using just two adjacent integers in each test. Let $s$ tend to infinity through positive integers, $r=\lfloor\sqrt s\rfloor$, $K=\lfloor s/(2d)\rfloor$. In comparisons, assign failures infinite cost. For $2^s\le Z<2^{s+1}$ test
$$
         P(2^r Z-1)\le K < P(2^r Z).
$$
Equivalently test $r+P(3^r Z-1)\le K<P(Z)$. Indeed the two starts take respectively $r$ odd and $r$ even shortcut steps to $3^rZ-1$ and $Z$. Let $B_s$ count the tests which hold. Then
$$
 \frac{B_s}{2^s}\longrightarrow h(1-h)C,\qquad
 C=\int_{v<w\le0}\big(f_0(v) f_{1/d}(w)-f_{1/d}(v)f_0(w)\big)\,dv\,dw>0, \tag{14}
$$
where $f_u$ is the Gaussian density of mean $u$ and variance $\sigma_0^2$. In particular
$$
           \text{Collatz}\quad\Longleftrightarrow\quad
                         \liminf_s B_s/2^s=0.                      \tag{15}
$$

To prove (14) use Theorem 2 at rank $s$ with charges $0,r$ and offsets $0,-1$. The left Brownian path starts at zero and represents the **even** integer, the right one at $1/d$ represents the odd integer. If they meet, the charged outcomes agree in the limit. Otherwise order is preserved, so a successful right path at or below zero beats the deadline while the left misses only if the left fails. The marks then give the factor $h(1-h)$. Reflection across the diagonal gives the displayed density for the nonmeeting pair, strictly positive on $v<w$ by the increasing ratio $f_{1/d}/f_0$. Each marginal has zero probability exactly on the threshold. This proves (14), and $h>0$ gives (15). The same limit holds for the other clocks on replacing $K$ by $\lfloor cs+ar\rfloor$, using the common elapsed cost $ar$ and the charges of (5).

Thus (15) asks for a one-sided bound on finite tests on a specified sparse progression. Its right-hand side remains unproved. The profile alone gives no such estimate.

## 7. Exact clock sets for translated windows

Write $\mathcal R(I)$ for the set of distinct records of $n+i$, $i\in I$. A record consists of the three exact clocks or one failure symbol. Ignore multiplicity. Under the same outer bound $\log_2D=O(\sqrt x)$, the following transfer holds for any two nonempty selections made from the low bits as in §4. Put $U(I)=\{u_i:i\in I\}$ as in (7). Then
$$
   \max_{v\in U(I)}\operatorname{dist}(v,U(J))\to0
         \ \text{in probability}
   \quad\Longrightarrow\quad
       \Pr\{\mathcal R(I)\subseteq\mathcal R(J)\}\to1.             \tag{16}
$$
Indeed retain the cell extremes for $I$ using §3. Pair each with a nearest partner in $J$, chosen using the prefix. For each fixed mesh size there are boundedly many comparisons. After removing the common elapsed time the initial distances on the suffix scale also tend to zero in probability. Uniform Theorem 2 gives exact agreement in every selected pair except with probability tending to zero. Every record on the left is covered by these comparisons with limiting error $O_C(\xi^2)$. Send $\xi$ to zero and transfer from octaves to the full range as in §4.

**Translated intervals.** Take any fixed finite number of deterministic subintervals $I_j$ of $\{0,\ldots,D-1\}$ of positive lengths $D_j$ with $\log_2 D_j/\sqrt x\to A_j$. With probability tending to one, simultaneously,
$$
             A_i\le A_j\quad\Longrightarrow\quad
                  \mathcal R(I_i)\subseteq\mathcal R(I_j).          \tag{17}
$$
In particular two disjoint intervals of the same limiting width have the same set of exact records with high probability. Thus their miss tests agree for *all* common deadlines and all three clocks on a single event of probability tending to one.

To see this, take the prefix $m_j=\lceil44\log D_j\rceil$ first for interval $I_j$. Translating the uniform anchor to its left endpoint costs $O(D/X)$ in total variation. Hence §4.3 applies to the initial locations using $m_j$. With probability tending to one there are at most $O(1+m_j^2)$ distinct charged states at that time by §4.1. Conditional on the prefix, for each such state the extra $m-m_j$ bits yield a binomial count of mean $(m-m_j)/2$ up to negligible period errors. Indeed each state has odd stride on the suffix. With probability tending to one all the extra counts differ from that mean by $o(\sqrt x)$, by the binomial tails and $m=O(\sqrt x)$. Thus $U(I_j)$ converges in Hausdorff probability to $I_{A_j}$ even at the common prefix. These limiting intervals are nested since they scale linearly and contain zero, the latter also following from the anchor count $u_0\to0$ in probability. Apply (16).

**Sparse deterministic tests.** Let $I$ be any deterministic nonempty selection with $\log |I|=o(\sqrt x)$. Then with probability tending to one every one of its records equals the anchor record, even if its diameter is comparable with $D$. Indeed a union bound over the marginal binomial tails at time $m$ gives $\max_{i\in I}|u_i|\to0$ in probability. Use (16) with $J=\{0\}$. In particular its limiting miss probability at a common finite scaled deadline is $1-h\Phi(t/\sigma)$. Prefix-dependent choices such as $m_*$ can behave differently.
