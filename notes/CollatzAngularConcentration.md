# Concentration in the angular descent for Collatz windows

Write $T$ for the shortcut map, $\alpha=\log_2 3$, $d=1-\alpha/2$. Other logarithms are natural. Let $0\le f\le1$ on the positive integers satisfy $f(Tn)=f(n)$. With $s$ uniform on the unit circle define
$$
 g_y(s)=f(\lfloor2^{y+\{s\}}\rfloor),\qquad
 V_y(s)=\frac1J\sum_{j=0}^{J-1}g_y(s+j\alpha)
$$
for integer $J\ge1$, real $y\ge1$. We prove the following estimate with absolute positive $c,c_0,\delta$, uniformly for $y$ sufficiently large and $J\ge\sqrt y$:
$$
 V_y-\int V_y=P+L,\quad \|P\|_\infty\ll(\log y)^{-c},\qquad
\|L\|_1\ll (\sqrt y/J)^{1/2}+
                  \exp(-c_0(\log y)^\delta).                        \tag{1}
$$
For a binary label of natural mean $0<h<1$ this implies the following upper bound on the proportion $M_X(D)$ of integer anchors through $X$ missing success on the first $D$ offsets. Put $x=\log_2 X$ and $A=\log_2 D/\sqrt x$. There is an absolute $\delta'>0$ such that
$$
               M_X(D)\ll_f\exp(-c_h\min(A,(\log x)^{\delta'})).   \tag{2}
$$
We do not conclude that the missed proportion vanishes at a fixed critical width. The [multiscale refinement](CollatzAngularLayers.md) improves the admissible range of widths.

We use [the rotation estimate](CollatzRotation.md), R, [the critical rotation profile](CollatzRotationProfile.md), RP, [the mildly supercritical theorem](CollatzSupercritical.md), SC, and their cited pair and progression estimates. Sections 1–4 prove (1). The key tools are a four-path estimate for most fixed displacements, multiplication of such estimates using disjoint intervals of binary digits, and a martingale sum over angular resolutions.

## 1. Four counts for most fixed pairs of shifts

For large integer $k$ put $H=2^{dk-k^{.8}}$ and let $z,z'$ be independent continuous uniforms in $[0,H]$. Let $\beta\in[1/2,2]$ and
$$
 k^{.58}\le j\le k^{.7},\qquad p\ge0,\qquad
                     \gamma=3^j2^{-p}\in[1/4,4]
$$
for integers $j,p$. For a real $u$ define four initial states by taking integer parts of
$$
       u+\beta z,\quad \gamma(u+\beta z),\quad
       u+\beta z',\quad \gamma(u+\beta z').
$$
Write $Q_k(n)$ for the number of odd inputs among $k$ steps from $n$ (allow zero). On a real variable $u$, take the complete-period average over $[0,2^{k+p})$. We claim that except on a set of pairs $(z,z')$ of probability $\ll \exp(-k^{.01})$, the joint law of the four counts differs on every product of intervals from four independent $\mathrm{Bin}(k,1/2)$ variables by $O(k^{-.01})$. The implied constants are absolute.

### 1.1 Sign products

For fixed shifts and fractional part of $u$, the binary digits of $\lfloor u\rfloor$ are fair. At the common binary clock the first and third paths start at time zero, the others at $p$. Their active parity signs are martingale differences of magnitude one until $k$ steps, with the signs at each step determined up to the same fresh fair sign. Indeed each initial floor of slope $3^j2^{-p}$ has odd stride $3^j$ on the fresh tail after revealing $p$ digits. Subsequent strides are multiplied by three at odd departures. Thus the predictable cross bracket equals the sum of aligned sign products over active overlaps. We show that all these sums are at most $k^{.9}$ in magnitude except on joint probability $\ll \exp(-k^{.02})$, initially including the randomness of the shifts.

For two paths with the same shift use the lattice argument of RP §2.1. Put $B=2^{k^{.04}}$. The slopes and intercepts of both trajectories are bounded by $B$ and the centered counts by $k^{.55}$ simultaneously except with probability $\ll e^{-k^{.025}}$. This uses their individual binomial laws and the square-root moment contraction of the affine recursion. At a common active time $l$ their charge gap $g=j+Q_{l-p}^{(2)}-Q_l^{(1)}$ is $dj+O(k^{.55})$. In particular from $l\ge k^{.76}$ onward,
$$
                2^{\lfloor k^{.4}\rfloor}\le3^g\le2^l
$$
on these bounds. With $b=\lfloor k^{.4}\rfloor$ use consecutive blocks of $b$ steps from that time, losing at most one final partial block. At a block start with fixed counts and good bounds the second state minus $3^g$ times the first is an integer $a$ in a range $O(B3^g)$. Prescribing it restricts the first intercept to an interval of length $O(B3^{-g})$ by proportionality of the initial real arguments, as in RP §2.1. The first words have equal masses $2^{-l}$, and at fixed count their intercepts are distinct on a mesh $2^{-l}$. Hence a prescribed residue $a\bmod2^b$ together with these restrictions costs $O(B^2 2^{-b})$. The first state has a fresh uniform residue modulo $2^b$, so a specified pair of next words with these restrictions costs $O(k^2B^2 2^{-2b})$ after summing over counts. Hoeffding thus bounds the absolute sign-product sum over each such block by $k^{.28}$ outside total probability $\ll e^{-k^{.025}}$, proving the within-shift assertion.

For two different shifts use RP §2.2. Given $u$ the starts are independent on intervals of length $O(H)$ with atoms $O(1/H)$. At a first crossing of positive depth $w$ (time minus $\alpha$ times odd count), a specified next $b=\lfloor k^{.73}\rfloor$ bits and a specified crossing time through $k$ cost $O(k2^{-b})$ whenever $w\le\log_2 H-b-1$. Indeed the count is fixed by that time, the intercept lies between 0 and $k/2$, and there are $O(k2^w)$ preimages per endpoint. The endpoint lies in an interval of length $O(H2^{-w})$ and its word specifies a residue modulo $2^b$.

Drop $O(k^{.8})$ initial and final times and use full common blocks of length $b$. At nominal start $l$ prescribe per path depth $w=d(l-p_i)$ with $p_i=0$ or $p$. Take the absolute constant in the omissions large enough for the displayed condition. By the full marginal binomial estimates both crossings occur within $O(k^{.55})$ of the nominal times with the previous tail bound. For fixed actual crossing times, count both words before restricting to this event. On their common overlap with the nominal block the aligned sign products of independent words are independent signs. Thus by the preceding word probabilities and Hoeffding, after summing over times and blocks all overlap sums are at most $k^{.43}$ in magnitude outside total probability $\ll e^{-k^{.025}}$. The omissions in each block cost $O(k^{.55})$, proving the required bound.

### 1.2 Normal comparison

Discard a set of pairs $(z,z')$ of probability $\ll e^{-k^{.01}}$ so that the conditional bracket failure probability is at most $e^{-k^{.01}}$, by Markov. The conditional probability now includes the fractional part of $u$, which may be revealed initially. Normalize the sums of signs by $\sqrt k$. The final predictable covariance has identity diagonal and off-diagonal entries $O(k^{-.1})$ except for that failure.

Here is an elementary smoothing justification. Stop just before the predictable covariance would exceed $(1+10k^{-.1})I$ in the positive-semidefinite order. This changes the terminal vector only on the exceptional event, by monotonicity of covariance sums. For a smooth test bounded by one with derivatives of orders $a=1,2,3$ bounded by $O(k^{.01a})$, compare after each step the expectation of the test of the current vector plus a centered Gaussian with covariance equal to the unused budget. This Gaussian is taken inside the evaluation at the given vector and budget. The budget after a step is predictable. Taylor expansion conditional on the past compares the step to an independent centered Gaussian of the step covariance with first two terms matching and error $O(k^{-1.5+.03})$ from the third absolute moments. Gaussian addition then gives the previous evaluation. There are $O(k)$ steps. At the end removing the unused Gaussian costs $O(k^{.01-.05})$ plus the exceptional probability, and replacing the initial Gaussian by the standard one costs less. Sandwich each box by smooth majorants and minorants with transition width $k^{-.01}$, using bounded marginal Gaussian densities. Comparison also to the four independent binomials by the same argument proves the claim.

## 2. Independent digit ranges for many groups

Put
$$
 \eta=10^{-5},\quad k=\lfloor y^{1-\eta}\rfloor,\quad
 \epsilon=10^{-3},\quad S=\lfloor k^{.7}\rfloor .
$$
Define a partition into consecutive bins $I_b$ of the integer counts with $|q-k/2|\le\sqrt k\log k$, each bin of at most $\lfloor k^{1/2-\epsilon}\rfloor$ consecutive counts. Use the least number of bins and put $q_b=\max I_b$. Write
$$
 p_b=\Pr(\mathrm{Bin}(k,1/2)\in I_b),\qquad
 M_b(u)=\mathbf1_{\{Q_k(\lfloor u\rfloor)\in I_b\}}-p_b.
$$
The number of bins is at most $k^{.0011}$ for large $y$. Each $M_b$ is periodic on the real line of period $2^k$, using periodic continuation.

Use $u_j=2^{y+\{s+j\alpha\}}$ and the centered errors
$$
 Z_j(s)=\sum_b M_b(u_j)\,g_{y-k+\alpha q_b}(s+j\alpha).
$$
They have absolute value at most one by interpreting the positive and negative contributions as bounded averages. We first consider indices $0\le j<L$ with $.005 y\le L\le .02 y$. Given $m\le y^{2\eta}$ groups $B_1,\ldots,B_m$ of $S$ consecutive indices in this range, with any two groups separated by at least $50k$ indices, we claim
$$
      \int \prod_{a=1}^m \left(\frac1S\sum_{j\in B_a}Z_j(s)\right)^2 ds
                               \le k^{-.002 m}.                  \tag{3}
$$

### 2.1 Multiplying mask estimates

Expand the squared averages, choosing two indices per group and one bin per occurrence. Call a group far if its chosen indices differ by at least $k^{.58}$. Fix the choices temporarily. Divide the circle into $O(L)$ intervals on which all $p_j'=\lfloor s+j\alpha\rfloor$ are constant for $0\le j<L$. In the variable $u=2^{y+s}$ we have
$u_j=\beta_j u$ with $\beta_j=3^j2^{-p_j'}\in[1/2,2]$. Consider just the mask product
$$
                P(u)=\prod M_b(\beta_j u)
$$
over the $2m$ chosen occurrences. On one interval, temporarily extending these formulas beyond it, average $P(u+z)$ over $0\le z\le H$ of §1. We claim that on a complete period in $u$,
$$
     \mathbb E_u|\mathbb E_z P(u+z)|^2
          \le (C_0 k^{-.01})^{m_*}+O(e^{-k^{.009}}),             \tag{4}
$$
where $m_*$ is the number of far groups and $C_0$ an absolute constant.

Expand using $z,z'$ as in §1. A group with chosen indices $i\le i'$ has product of four masks at the arguments of that section, with real input $\beta_i u$, $\beta=\beta_i$, $\gamma=\beta_{i'}/\beta_i$, $p=p_{i'}'-p_i'$ and lag $i'-i$. Its period in this input can be taken to be $2^{k+p}$. For a far group the complete-period average is $O(k^{-.01})$ off the exceptional set of pairs in §1, by expanding the centered masks and using the vanishing independent product. For the other groups use the bound one.

To multiply these averages, take $u$ uniform on the full interval $[0,2^{k+\max_j p_j'})$, where the maximum ranges over $0\le j<L$. Reveal the fractional part and then digits of its integer part in increasing order of significance. For a group with smaller chosen index $i$, let $p_0$ be zero if it is the first group, and otherwise the number of digits through the preceding group, namely $k+p_{i'_{\rm prev}}'$. The previous product is determined by these digits. In every group except the first, $p_i'-p_0\ge k$ by the separation assumption. On revealing through $k+p_{i'}'$ digits, the value of $\beta_i u$ modulo $2^{k+p}$ is uniform on a shifted mesh of spacing $2^{p_0-p_i'}$ conditional on the revealed fractional part and first $p_0$ digits. This follows by the odd numerator of $\beta_i$. The average over this mesh is within $O(2^{-k})$ of the continuous average because the product has $O(1)$ jumps per unit interval, by the bounded slopes in §1. The first group has the exact continuous average after integrating the initial fractional part. Therefore, integrating from last group back to first, the product average differs from the product of continuous averages by $O(m2^{-k})$. This is an additive estimate valid also for the signed products. Averaging over the shifts and using a union bound over groups proves (4).

### 2.2 Freezing the lower labels

In each expanded integral replace $P(u)$ by $\mathbb E_z P(u+z)$, keeping the product of lower labels at $u$. The total error for these fixed choices over the angular intervals is $\ll e^{-k^{.7}}$. Indeed translate the full integrand by $z$, paying $O((L+1)H2^{-y})$ overall at interval endpoints and in the logarithmic weight. Each lower argument before taking integer part has slope $\beta_j 3^{q_b}2^{-k}$ on its interval. Thus translating the lower factors back costs
$$
       O\big(m H 2^{-dk+O(\sqrt k\log k)}+m L H 2^{-y}\big)
$$
by summing lengths of neighborhoods of their jumps. Cauchy–Schwarz now removes the bounded lower product. The period in (4) is at most $2^{y/2}$ for large $y$. Cover each angular interval in $u$ by complete periods with at most two extra periods, estimating the weight from above by $2^{-y}/\log2$. Summed over intervals, (4) gives the bound
$$
               O(1)(C_0 k^{-.01})^{m_*/2}+O(e^{-k^{.008}})
$$
for the original fixed-choice integral in absolute value.

Each group has a fraction $O(k^{-.12})$ of pairs which are not far. Average the last bound over all pairs and sum over at most $k^{.0022m}$ choices of bins. Since $m\le y^{2\eta}$ this gives (3).

### 2.3 Many separated groups force concentration

Put $a=3\eta/4$ and $b_0=\eta/10$. Then
$$
 \Pr_s\left\{\left|\frac1L\sum_{j<L}Z_j(s)\right|>4 y^{-a}\right\}
                                   \ll \exp(-y^{b_0}).            \tag{5}
$$
Partition the indices into consecutive groups of $S$ positions, discarding a remainder of relative size $O(S/L)=o(y^{-a})$. Sort the groups by their ordinal number modulo $\lceil 60 k/S\rceil$. Each resulting family consists of $R\asymp y/k$ separated groups.
Within a family, the chance that $m=\lceil y^{-a}R\rceil$ or more group averages have absolute value above $y^{-a}$ is at most
$$
            \binom{R}{m} y^{2am} k^{-.002 m}
               \le (e y^{3a} k^{-.002})^m
$$
by (3). Here $m\asymp y^{\eta-a}$, so the union over the polynomially many families gives (5), since other group averages are bounded by one.

## 3. Replacing the bin approximations

Let $q$ be an independent $\mathrm{Bin}(k,1/2)$ variable. Define
$$
             E_y= V_y-\mathbb E_q V_{y-k+\alpha q}.
$$
For $J\ge y/100$ we prove
$$
                 \Pr_s\{|E_y(s)|>20 y^{-a}\}\ll e^{-y^{b_0}/2}. \tag{6}
$$

### 3.1 Tests on one input

On a positive real $u$ compare
$$
 f(\lfloor u\rfloor),\qquad
 \sum_b \mathbf1_{\{Q_k(\lfloor u\rfloor)\in I_b\}}\,
                      f(\lfloor 3^{q_b}2^{-k}u\rfloor).          \tag{7}
$$
Except on a set detected by the fractional part and first $2k$ integer digits and of probability $O(k^{-\epsilon})$ when those digits are fair, they agree. This assertion is uniform for every fixed fractional part. Here and below we can set $f(0)=0$.

Indeed the count is outside the central bins with super-polynomially small probability. Conditional on the first $k$ digits when the count is $p\in I_b$, the two states
$$
         T^k\lfloor u\rfloor,\qquad \lfloor 3^{q_b}2^{-k}u\rfloor
$$
have strides $3^p$ and $3^{q_b}$ on the remaining bits. Their charge gap is $q_b-p\le k^{1/2-\epsilon}$. Their raw difference after multiplying the first state by $3^{q_b-p}$ has normalized magnitude at most the first intercept plus three.
This uses $3^p2^{-k}\le1$ throughout the central range. By the square-root moment contraction the intercept exceeds $k^{10}$ with probability $O(k^{-5})$. Otherwise [the fair pair bound](CollatzFairPairProof.md) over the next $k$ digits gives failure of balanced merger with probability
$O((k^{1/2-\epsilon}+\sqrt{\log k})/\sqrt k)=O(k^{-\epsilon})$.
The initial odd stride permits the fair pair calculation conditionally, and the merger decision uses just those digits. Equality of labels follows by invariance.

The same assertion applies to the comparison of
$f(\lfloor 3^p2^{-k}u\rfloor)$ with
$f(\lfloor 3^{q_b}2^{-k}u\rfloor)$ for **fixed** $p\in I_b$.
The normalized offset is then at most two, without any intercept test. In both comparisons, in the full $2k$ digits the exceptional indicator is independent of the still higher digits, since the charges are included in the merger test.

### 3.2 Occurrence across many angles

For the same index range $0\le j<L$ as in §2, each exceptional indicator in §3.1 evaluated at $u_j$ occupies at most a fraction $y^{-a}$ of the indices except with probability $\ll e^{-2 y^{b_0}}$. To prove this, divide into the intervals of constant $p_j'$ used above and consider complete periods $[0,2^{2k+\max p_j'})$ in $u$. Sort the indices by residue modulo $\lceil 5k\rceil$. In each family there are $R\asymp y^\eta$ indices. Reveal digits in increasing order as in §2. Given the fractional part of $u$ and its first $p_j'$ digits (which determine all preceding indicators within the family), the fractional part of $u_j$ is fixed and its first $2k$ integer digits are fair. Thus the conditional chance of each exception is $\ll k^{-\epsilon}$. The same binomial union bound as in §2.3, now for $m=\lceil y^{-a}R\rceil$ specified exceptions, proves the claim by covering each interval by periods as before.

Take the union of these conclusions over the polynomially many fixed counts, and use (5). The omitted binomial tail is negligible. We obtain (6) with threshold $8y^{-a}$ and exceptional probability $\ll e^{-y^{b_0}}$ for a single chunk of length $L$. For general $J\ge y/100$ split into chunks of lengths between $.005 y$ and $.02 y$. Translate $s$ for each chunk. By Markov the total relative length of bad chunks is at most $y^{-a}$ except with probability $\ll y^a e^{-y^{b_0}}$. Since $|E_y|\le1$, this proves (6).

## 4. Summing the errors on many scales

Write $\mathcal F_r$ for the dyadic angular partition into lengths $2^{-r}$, and use conditional expectation with respect to normalized Lebesgue measure. We need two additional estimates, with
$$
       r_-(y)=\lfloor y-100k\rfloor,\qquad r_+(y)=\lceil y+2k\rceil .
$$
First
$$
 \|E_y-\mathbb E[E_y\mid\mathcal F_{r_+(y)}]\|_1\ll 2^{-k}.
$$
This follows by counting jumps of each summand separately and averaging, since all heights in the definition of $E_y$ are at most $y+k$. Second,
$$
      |\mathbb E[E_y\mid\mathcal F_{r_-(y)}]|
                         \ll k^{-1/4}\log k                         \tag{8}
$$
except on a set of measure $\ll e^{-c y}$. For a single summand in the rotation average, a cell of that partition either contains the wraparound of its angular argument, or is covered by the proof of R (3). Indeed in the linear variable it is an interval of length comparable to $2^{100k}$, with relative weight variation $O(2^{-r_-(y)})$. The initial $k$-step binary split leaves each odd-stride progression with length comparable to $2^{99k}$ and ternary exponent at most $k$.
Thus the uniform progression estimate used there applies, with error $O(k^{-1/4}\log k)$ including endpoint changes. The fraction of wraparound terms per cell has expectation at most $2^{-r_-(y)}$, so Markov proves (8).

On the finer partition clip $\mathbb E[E_y\mid\mathcal F_{r_+(y)}]$ to $[-20y^{-a},20y^{-a}]$, obtaining $D_y$. Then (6) and the fine partition bound give
$$
       \|E_y-D_y\|_1\ll e^{-c y^{b_0}} .
$$
Consequently $E_y$ can be replaced by the bounded difference
$$
      Z_y^*=D_y-\mathbb E[D_y\mid\mathcal F_{r_-(y)}]
$$
with a pointwise error $O(k^{-1/4}\log k)$ except on measure $\ll e^{-c' y^{b_0}}$, by (8), the last estimate and Markov. All bounds so far are uniform in $J\ge y/100$.

Start at height $Y$ and iterate the definition of $E_y$ until the height first drops to at most $Y/2$. At each step take $q$ in the central range, conditioning its binomial law on this range. This alters the average by $O_A(Y^{-A})$ for every fixed $A$. Each resulting path of heights
$$
                 y_0=Y,\qquad y_{i+1}=y_i-k_i+\alpha q_i ,
        \qquad k_i=\lfloor y_i^{1-\eta}\rfloor
$$
has $O(Y^\eta)$ steps, since each decrement lies between $.1 k_i$ and $.4k_i$. For $J\ge Y/100$ we therefore have
$$
           V_Y(s)=\mathbb E_{\rm path}
              \left[V_{y_{\rm end}}(s)+\sum_i E_{y_i}(s)\right]
                                      +O_A(Y^{-A}).
$$

For each fixed path, split the sum of $Z_{y_i}^*$ into classes of $i$ modulo $5000$. Within each class the finer level at a later height lies below the coarser level at the preceding height, since $k_i$ lies between $.49Y^{1-\eta}$ and $Y^{1-\eta}$. Hence these are martingale differences when read in reverse order. They are bounded by $O(Y^{-a})$ and the sum of squared bounds is $O(Y^{\eta-2a})$. Azuma's inequality shows
$$
          \left|\sum_i E_{y_i}(s)\right|\ll Y^{-\eta/8}
            \quad\text{except on measure}\quad \ll e^{-c Y^{b_0}}. \tag{9}
$$
Indeed $2a-\eta-\eta/4=\eta/4>b_0$, the union over classes costs only a fixed factor, and all replacements above together cost $O(Y^\eta Y^{-(1-\eta)/4}\log Y)$ off a similarly small exception.

Take expectations over paths. The sum is bounded absolutely by $O(Y^\eta)$ even on bad pairs $(s,\text{path})$. Thus, writing $W_y=V_y-\int V_y$, there is a decomposition
$$
 W_Y=\mathbb E_{\rm path}W_{y_{\rm end}}+P_Y+L_Y,\qquad
       \|P_Y\|_\infty\ll Y^{-\eta/8},\quad
       \|L_Y\|_1\ll e^{-c'Y^{b_0}} .                               \tag{10}
$$
Here one simply splits the sum in (9) at its threshold, averages the two parts and centers each separately. This avoids any union bound over paths.

### 4.1 Completing the angular estimate

For $J\ge Y/100$, iterate (10) until the height first falls below $\xi\log J$ for a sufficiently small absolute $\xi>0$. Each new height is between one third and one half of its predecessor. Thus, as long as $Y\ge \xi\log J$, the total uniform errors are $O((\log J)^{-\eta/8})$ and the total $L^1$ errors are $O(\exp(-c''(\log J)^{b_0}))$ by monotone geometric summation along each path. At terminal heights the centered averages are uniformly $O(J^{-c_1})$. Indeed $\|q\alpha\|\gg q^{-C}$ for some finite $C$ by the logarithmic forms estimate cited in SC §3.2. Consequently the interval discrepancy of the first $J$ rotations is $O(J^{-c_2})$ by Erdős–Turán, and one can choose $\xi$ so that $2^{\xi\log J}J^{-c_2}\ll J^{-c_1}$ to sum over all constant pieces. This proves (1) in the range $J\ge y/100$, including when the initial height is already below the cutoff.

To pass to full heights use the individual estimates behind R (4)–(5). At a current height $y>100J$, let $A_y$ denote the angular smoothing in R (3). The lag estimate of R §3 gives
$$
 \|(I-A_y)V_y\|_2^2\ll y^{-1/400}+\sqrt y/J
$$
up to an absolute constant. To see this from the stated energy bound, the multiplier of a forward interval average at a frequency is $m(u)=e^{iu}\sin(u)/u$ for some real $u$. We have $|1-m(u)|^2\ll1-|m(u)|^2$ by Taylor expansion near zero and continuity and decay elsewhere. Apply Parseval.
R (3), after rotating and centering, therefore represents $W_y$ by an average of $A_y W_{y'}$ at heights $y'\in[c_3 y,c_4 y]$, $0<c_3<c_4<1$, up to $L^1$ error $\ll y^{-1/800}+(\sqrt y/J)^{1/2}$. Exponentially small binomial exceptions can be discarded and the remaining weights normalized. Iterate to the first height below $100J$. Geometric summation costs $O(J^{-1/800}+(\sqrt y/J)^{1/2})$ overall. Both norms in (10) are contracted by angular averaging. This gives (1) in general, with any sufficiently small absolute $c>0$ and $\delta=b_0$.

## 5. A fine grid from short marginals

We now assume $f$ binary with natural mean $0<h<1$. We prove the sharper statement
$$
 -\log M_X(D)\sim\frac{\rho_h}{\kappa-\alpha} A
    \quad\text{whenever}\quad
       A\to\infty,\quad A\le(\log x)^{10^{-8}}.                    \tag{11}
$$
Here $\rho_h$ is the positive Brownian rate in RP §7.1 and $\kappa$ the inverse cost in SC. This extends SC (1), whose admissible upper endpoint for $A$ was $c_h\log\log x$. It implies (2) by monotonicity in the width. We use two ideas. The early descent boxes can be much narrower while still costing only a small power of the height. Also the entire fine grid is compared by counting changes of label. Its marginals need approximation only through small orders even when the probability of no changes is small.

Put $B=(\log y)^{10^{-8}}$ for large real $y$. We will use (1) with $c=10^{-6}$ and $\delta=10^{-6}$, which is permitted by §4. In particular $\eta/8>10^{-6}$. We use $B$ only as a slowly growing parameter, separate from physical interval lengths.

### 5.1 A consistent law for small selections

Take as in SC §4 a uniform integer $Z$ on $[2^y,2^{y+1})$ and a nonempty family
$$
 w_i=3^{k_i} Z+b_i,\qquad
 0\le k_i\le\sqrt y\log y,\qquad |b_i|\le e^{y^{.53}},\qquad
 \#\{i\}\le y^2,
$$
where the charges $k_i$ have diameter at most $C\sqrt y\,B$ for fixed $C$. Put $z_i=k_i/(d\sqrt y)$.

Use the descent in SC §3.2 with initial height $y$, thus $y_0=y$, $y_{l+1}=y_l-\lfloor y_l/100\rfloor$ until the first $y_N\le y^{.97}$. Run coalescing Brownian motions $X_i$ from $z_i$ with variance rate $1/(4d^3)$. Set $t_N=1-y_N/y$. Independently take $s$ uniform on the circle. Define the common comparison labels
$$
             L_i=g_{y_N}\left(s+\alpha\lfloor\sqrt y X_i(t_N)\rfloor
                            \right).                               \tag{12}
$$
This is a consistent joint law on the entire initial list, since coalescing Brownian motions are consistent on restrictions. We claim that on **every** selection of at most $5 B^2$ indices the joint law of the $f(w_i)$ differs in total variation from the corresponding marginal of (12) by at most $\exp(-B^6)$.

Here are the quantitative details from SC up to the preterminal formula (7) there. For any sublist consider its all-zero probability. The finite selection comparison at the start of SC §4 replaces its states by angular indices $j_i=\lfloor k_i/d\rfloor$ at error $O(B^2y^{-.23})$. Replacing the angular weight by one costs a power of $y$ times $O(1+B^2)$ with a negative exponent by the final paragraph of SC §3.2. To ensure a sufficiently small error in SC (6), use in its §3.1 bins of width at most
$\Delta=\exp(-B^8)$ instead of the log-power width. At every step, the number of boxes is
$$
         \exp\big(O(B^2(\log\log y+B^8))\big)=y^{o(1)}.
$$
The power saving per box from SC (3) is uniform at this finer resolution because the face bound uses only one-dimensional Gaussian densities. The replacements of labels and the integer rounding over all boxes together cost $O(B^2(\Delta+y^{-c_5}))$ for an absolute $c_5>0$, by the same sum over intervening indices as in SC §3.1. Thus the total error through $O(\log y)$ steps, including the telescoping rounding errors of SC §3.2, is at most $\exp(-B^7)$ for large $y$. There is room for the full diameter at each step, since the initial diameter in integer indices is $O(\sqrt y B)$ and the permitted diameter is $y_l^{.55}$. The common integer subtraction used there is legitimate by angular translation invariance. Replacing $j_i/\sqrt y$ by $z_i$ changes the terminal law by $O(B^2/\sqrt y)$ by running the union of the two systems and applying the pair meeting probability at $t_N$. This proves the all-zero comparison. Inclusion-exclusion for assignments of the other label and summation over all assignments cost at most $4^{5B^2}$, proving the total variation claim. No terminal-angle smoothing was made separately on the sublists.

### 5.2 Truncating the number of label changes

Choose a sublist of at most $\exp(2B^2)$ states in increasing charge order, allowing ties. For the corresponding vector of binary labels let $R$ be the number of edges between consecutive indices where the labels differ. The indicator that the first label is zero and $R=0$ tests exactly an all-zero list. Take $m=\lfloor B^2\rfloor$. Use
$$
 \left|\mathbf1_{\{R=0\}}-\sum_{l=0}^{m-1}(-1)^l\binom{R}{l}\right|
                    \le \binom{R}{m}.
$$
This inequality remains valid on multiplying both the difference and bound by the indicator that the first label is zero. Each product term after expansion uses at most $2m+1$ indices. Including the remainder bound, all such expectations can be transferred by §5.1 at a summed cost $\le\exp(O(B^4)-B^6)$.

Under (12), $R$ is at most the number $S$ of consecutive gaps still positive at $t_N$, since equal positions receive equal labels. By [negative association of surviving gaps](CollatzNegativeGaps.md), (3), and the reflection bound,
$$
       \mathbb E\binom{S}{m}
             \le\frac{(\mathbb E S)^m}{m!}
             \le (C_1 B/m)^m .
$$
Here $\mathbb E S\ll_C B$ by summing the individual nonmeeting bounds and $t_N\ge1/2$. Consequently the arithmetic and (12) all-zero probabilities on this entire sublist differ by at most $\exp(-B^2)$ for large $y$. In this step the small size of the exponent in (11) lets the order of the marginal grow faster than the expected number of surviving edges.

### 5.3 Returning to independent colors

For the sublist above freeze the Brownian partition at $t'=1-y^{-.005}$ as in SC §3.2. The probability of any further merger before time one is
$O(\exp(4B^2)y^{-.005})$ by the uniform time-derivative bound for the pair meeting probability. Thus one may continue the distinct survivors independently from $t'$ to $t_N$, with this error in the all-zero probability. The number $K$ of survivors at $t'$ exceeds $m$ with probability at most $(C_2 B/m)^m$ by the same factorial-moment argument with $K-1$.

Conditional on the positions and partition at $t'$ each surviving factor is an angular translate average of $1-g_{y_N}$, using the floor of a normal variable of arbitrary center and standard deviation comparable to $y^{(1-.005)/2}$. As in SC §3.2, inserting an additional uniform average of $J=\lfloor y^{.49}\rfloor$ consecutive angular shifts costs $O(y^{-.0075})$ uniformly. Apply (1) at $y_N\asymp y^{.97}$ and use [the octave mean estimate](CollatzDensityClocks.md), (1). Each factor therefore differs from $1-h$ by the sum of a uniform $O_f(B^{-100})$ error and an $L^1$ error at most $\exp(-B^6)$.
The bounds are uniform over centers since translations and averages contract both norms.

Clip each factor to the interval $[1-h-O_f(B^{-100}),1-h+O_f(B^{-100})]$ about $1-h$, taking a sufficiently large implied constant. This costs at most $K\exp(-B^6)$ after integration by telescoping the bounded products. For $K\le m$ the clipped product is $(1+o_f(1))(1-h)^K$ uniformly. The discarded exceptional probabilities are negligible relative to this expectation, since
$$
       Q_h(\{z_i\})\ge(1-h)^{1+O_C(B)}
$$
for the all-zero Brownian probability on any sublist, by Jensen and the reflection bound. Thus §5.2 yields
$$
 \Pr\{f(w_i)=0\text{ on the sublist}\}
                       =(1+o_{f,C}(1))Q_h(\{z_i\text{ on that sublist}\}).
                                                                    \tag{13}
$$
The error is uniform in the choice and size of the sublist.

### 5.4 Filling the mesh and concluding

For the whole family choose a mesh width $\xi=\exp(-B^2)$ in the scaled coordinates $z_i$. Retain in each occupied cell a minimal and maximal index in charge order. There are at most $O_C((1+B)/\xi)\le\exp(2B^2)$ retained, as required by (13). The arithmetic probability lost in this selection is
$$
                        O_C((1+B)\xi^2)+O_C(y^{-c_6})
$$
for an absolute $c_6>0$. Indeed use exactly the common-prefix compression and extra-class argument of SC §4, starting at its paragraph on the mesh step. The initial diameter $O_C(\sqrt y B)$ lies within $O_C(\sqrt y\log y)$ used for that compression. Each cell costs $O(\xi^3+y^{-\epsilon_0/3}+y^{\epsilon_0-c_7})$, with the fixed $\epsilon_0$ chosen in SC §4 and $c_7$ from its (4). The number of cells is $y^{o(1)}$.
The Brownian probability changes by $O_C((1+B)\xi^2)$ by RP §7.1, and both errors are negligible relative to $Q_h$. Therefore (13) applies to the full collection.

For the final passage use SC §5 with (13) replacing SC (8). We detail the changes in scale. On an octave $[2^x,2^{x+1})$ round $D$ to powers of two from either side, so write $a=\log_2 D$ integral. Allow $A=a/\sqrt x\to\infty$ through $A\le 2(\log x)^{10^{-8}}$. The prefix length $m=\lceil44 a\log2\rceil$ is $o(x)$, so $y=x-m\sim x$. The probability of a bad stopping prefix is $\le e^{-c_8 a}$ and the $O(m^2)$ remaining states on a good prefix satisfy the charge and offset hypotheses of §5.1. They have diameter at most $m$, and the proof needs fewer than $y^2$ states. Put $\Lambda=1/(\kappa-\alpha)$. For fixed small $\zeta>0$, the exterior bound of [the early range theorem](CollatzEarlyRange.md) places their scaled coordinates in an interval of length $(\Lambda+\zeta) A$ with probability $1-o(1)$. By (13) and monotonicity this gives the octave lower bound
$$
                     (1-o(1))\Psi_h((\Lambda+\zeta)A).
$$
The qualitative exceptional probability here costs only a multiplicative loss.

For the upper bound use the inner mesh construction in SC §5 with width $\xi=\exp(-B^2)$ as above on $[0,(\Lambda-\zeta)A]$. There are $O_\zeta(1+A/\xi)$ mesh points. The positive unscaled count indices used there are $\gg \xi\sqrt x$, even after rounding down to multiples of the fixed block length. The first-step existence failures of size $O_\zeta(\exp(-c_\zeta \xi\sqrt x))$ and the centered-count exceptions of size $O(\exp(-x^{.08}))$ thus have total probability smaller than any power of $x^{-1}$.
As there, replacing the scaled selected charges by this mesh up to translation costs $O_\zeta((1+A/\xi)x^{-.2})$ by the pair reflection formula. The height factor changes by $O(A^2/\sqrt x)$ in these coordinates, absorbed in that cost. Refining to the whole interval costs $O_\zeta(A\xi^2)$. Both errors are $o(\exp(-C_2 B))$ for every fixed $C_2$. Thus (13) gives the octave upper bound
$$
                  (1+o(1))\Psi_h((\Lambda-\zeta)A).
$$
This comparison is relative by Jensen's lower bound as in §5.3.

Split the prefix through $X$ into successive dyadic octaves down to an initial segment of relative length $O(2^{-\lceil\log x\rceil})$. Its contribution is likewise negligible in relative terms. The retained octave heights are all $x+O(\log x)$, so the bound with factor two on $A$ accommodates these changes and rounding $D$ either way. The resulting uniform octave estimates, the interval rate of RP §7.1, and then $\zeta\downarrow0$ prove (11). In (2) one can therefore take $\delta'=10^{-8}$ and any fixed positive $c_h<\rho_h/(\kappa-\alpha)$.
