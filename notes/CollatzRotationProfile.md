# The critical rotation profile of invariant Collatz labels

Use the shortcut map $T$ that halves an even input and takes an odd input $n$ to $(3n+1)/2$. Put $\alpha=\log_2 3$, $d=1-\alpha/2$. Let $f:\mathbb N_{>0}\to\{0,1\}$ satisfy $f(Tn)=f(n)$. Write $h$ for its natural mean, whose existence follows from the [density and clock estimates, Theorem 1](CollatzDensityClocks.md). Define the circle functions
$$
 g_x(s)=f(\lfloor 2^{x+\{s\}}\rfloor),\qquad
 R_x(j)=\int_0^1g_x(s)g_x(s+j\alpha)\,ds .
$$
Braces denote fractional part. In this note $x$ is real and tends to infinity. Integrals on the circle use its probability measure. Unmarked logarithms are natural.

## The result

For every sequence of integers with $j/\sqrt x\to a$,
$$
             R_x(j)\ \longrightarrow\
     h^2+h(1-h)\operatorname{erfc}(d^{3/2}|a|).                         \tag{1}
$$
More generally, sample the labels $g_x(s+j_i\alpha)$ at a fixed finite list of indices with $j_i/\sqrt x\to a_i$. Their joint limit is the following distribution.

* Start independent Brownian motions from the $a_i$, each of variance $1/(4d^3)$ per unit of time. Upon meeting they move together thereafter. Initially equal starting points use one motion.
* At time 1 assign an independent Bernoulli label of mean $h$ to each distinct survivor. Read these labels back at the starting points.

Thus for $J/\sqrt x\to A\in(0,\infty)$ the variance of the consecutive $J$-rotation average tends to
$$
      \frac{2h(1-h)}{A^2}\int_0^A(A-t)\operatorname{erfc}(d^{3/2}t)\,dt. \tag{2}
$$
The full limit of the probability that *all* the $J$ grid labels are zero is derived below. The proof uses the long-rotation estimate (3) and the fair pair and block bounds. They do not determine the numerical value of $h$.

## 1. Assumptions and elementary comparisons

We use the [rotation-average estimate](CollatzRotation.md) with $U_J$ denoting the mean of shifts by $0,\alpha,\ldots,(J-1)\alpha$. Its conclusion is
$$
          \|U_Jg_x-\textstyle\int g_x\|_2=o(1)
                            \quad (J/\sqrt x\to\infty).                \tag{3}
$$
We also use the [fair pair and block bounds](CollatzFairPairProof.md). In particular, for starts $n,3^k n+c$ over a uniform binary source $n$, the chance of failing to have equal states and equal odd counts including the initial gap $k$ by time $t$ is at most $C(1+k+\sqrt{|c|/3^k})/\sqrt t$. For $k=0$ the stronger bound $C\sqrt{(1+\log(1+|c|))/t}$ holds. For a consecutive block of size $D$ the expected number of distinct state-count classes minus one is $\ll(1+\log D)/\sqrt t$ when $t\ge C(1+\log D)$.

Natural density and partial summation give $\int g_x\to h$. The one-rotation estimate
$$
          \int|g_x(s+\alpha)-g_x(s)|\,ds\ll x^{-1/2}                 \tag{4}
$$
follows directly from the pair bound. Before octave reduction the new floor is $3n+e$ with $e\in\{0,1,2\}$ for $n=\lfloor 2^{x+s}\rfloor$. Multiplying the reduced floor by 2 or 4 preserves its label and brings it within a bounded distance of $3n$. Apply the bound through $\lfloor x/2\rfloor$ bits for each bounded offset and use that each $n$ has angular mass $O(2^{-x})$. In particular, moving finitely many rotation indices by $o(\sqrt x)$ changes joint moments by $o(1)$, uniformly. This uses telescoping in (4).

Our main step is a one-scale transition. Fix $\theta=1/100$, $v=\lfloor\theta x\rfloor$, $T_*=\lfloor v/d\rfloor$, $y=x-v$. For a vector of integer indices $j=(j_1,\ldots,j_m)$ define the product moment
$$
          F_x(j)=\int_0^1\prod_{i=1}^m g_x(s+j_i\alpha)\,ds.
$$
Write $B_i(t)$ for the coalescing Brownian motions specified above. For $j_i/\sqrt x\to a_i$ we will prove
$$
        F_x(j)=\mathbb E F_y\big((\lfloor\sqrt x\, B_i(\theta)\rfloor)_i\big)
                              +o(1).                               \tag{5}
$$
Common translation of the indices on either side has no effect. We prove the transition for distinct $a_i$, after sorting and subtracting the first index so $0=j_1<\cdots<j_m$. Repeated limiting points can be merged by (4) and the indicator property. The general claim follows by translation invariance and the fact that rounding introduces differences of at most one.

## 2. Staggered clocks

On any one of the at most $m+1$ pieces in $s\in[0,1)$ cut out by the octave boundaries, put
$$
 u=2^{x+s},\quad p_i=\lfloor s+\alpha j_i\rfloor,\quad
 \beta_i=3^{j_i}2^{-p_i},\quad p_*=\max p_i .
$$
The $p_i$ are constant on this piece, $p_i=\alpha j_i+O(1)$ and $1/2\le\beta_i\le2$. The starts with these indices are $\lfloor\beta_i u\rfloor$. For averaging, allow one or two independent shifts $z,z'$ uniform on $[0,H]$, with
$$
                  H=2^{v-(\log x)^2}.
$$
In a given copy use the *same* shift at all indices, $n_i=\lfloor\beta_i(u+z)\rfloor$. Let $u$ be uniform on a length-$2^{x/2}$ interval within the piece in the real coordinate. The conclusions in this section are uniform in that interval and piece. We may discard incomplete periods for $\lfloor u\rfloor$ modulo $2^{p_*+T_*}$ at exponentially small cost. Reveal the shifts and the fractional part of $u$ first, then the binary digits of $\lfloor u\rfloor$ from least significant upward.

Let $q_i(t)$ denote the number of odd inputs of $n_i$ in its first $t$ steps. At common time $l$ the $i$-th path has taken $(l-p_i)_+$ steps. As soon as $l\ge p_i$ its state is an affine function of the remaining binary suffix with multiplier
$$
                   3^{Q_i(l)},\qquad Q_i(l)=j_i+q_i(l-p_i).
$$
Its next parity is fair. All active signs $2e-1$ flip simultaneously with the new bit. For $l\ge p_*$ all paths are active. Each process $Q_i(l)-l/2$ is now a martingale with increment $\pm1/2$. Its value at $p_*$ is $dj_i+o_{\Pr}(\sqrt x)$ by the single-path binomial law and $p_*=O(\sqrt x)$.

We establish two properties of the products of active signs. For distinct paths in **one copy**, until their gap first drops below $\varepsilon\sqrt x$ for fixed $\varepsilon>0$, every partial sum of their sign products after $p_*$ is $o_{\Pr}(x)$. For **different copies**, this holds over the entire common time interval $[p_*,T_*]$, even at identical indices.

### 2.1 Within one copy

This uses the lattice argument of the [lag lemma](CollatzRotationOverlap.md), with the additional stopping condition. Fix $i<i'$. At time $l\ge p_*$ let $k=Q_{i'}(l)-Q_i(l)$. Write $F_i,F_{i'}$ for the two intercepts, so for $t_i=l-p_i$,
$$
             T^{t_i}(n_i)=3^{q_i(t_i)}2^{-t_i}n_i+F_i .
$$
Uniformly through the observation horizon, with probability $1-o(1)$ all intercepts and all multiplier slopes are bounded by $x^{10}$, and $|k|\le C\sqrt x\log x$. This follows by the contraction of the square-root moments and the binomial maximal bound as in the lag lemma. Restrict each estimate at an individual time only to conditions measurable at that time.

For $k\ge\varepsilon\sqrt x$, the integer
$$
            c=T^{t_{i'}}(n_{i'})-3^kT^{t_i}(n_i)
$$
satisfies $c=F_{i'}-3^k F_i+O(x^{10})$. Indeed the two real input arguments are exactly proportional. Since $\beta_{i'}/\beta_i\in[1/4,4]$, the two slope factors obey $3^k3^{q_i(t_i)}2^{-t_i}=(\beta_{i'}/\beta_i)3^{q_{i'}(t_{i'})}2^{-t_{i'}}$. Hence the error from the two floors is $O(x^{10})$.

Omit $l\le x^{2/3}$ at total cost $o(x)$ in the bracket. Then $2^{t_i}\ge3^k$ for large $x$. For fixed counts, $c$ lies in an interval of length $O(x^{10}3^k)$, and prescribing $c$ restricts $F_i$ to width $O(x^{10}3^{-k})$. The words on the first path are uniform, with distinct intercepts at fixed count and mesh $2^{-t_i}$ as in the lag lemma. Set $b=\lfloor x^{1/3}\rfloor$. Since $3^k\ge2^b$, the probability of any specified residue $c\bmod2^b$ together with these counts and good bounds is at most $x^{O(1)}2^{-b}$. Conditional on the prefix the first state modulo $2^b$ is uniform on the next $b$ bits, so any specified pair of next words together with these conditions costs at most $x^{O(1)}2^{-2b}$ after summing over count pairs. Thus the sum of aligned sign products in a full block has magnitude $\le\sqrt b\log x$ except on probability $o(x^{-3})$, by Hoeffding. Use fixed consecutive blocks until the first small gap and bound the single partial block by $b$. This proves the required $o_{\Pr}(x)$ uniformly for all partial sums.

### 2.2 Between copies

At fixed $u$ the two shifted inputs for a given pair from different copies are independent, each supported on $O(H)$ consecutive integers, with every atom $O(1/H)$. Use the record argument of [the four-path proof, Section 1](CollatzFourPaths.md). We give details since the two paths may start at different common times.

For a path write $D(t)=t-\alpha q(t)$. At its first crossing of a prescribed positive depth $w$ the depth lies in $[w,w+1)$, the count is determined by the time, and the affine intercept lies in $[0,t/2]$ by the record property. At fixed crossing time $t\le T_*$, a prescribed next $b$-bit word has probability, including that crossing, $O(x2^{-b})$ under the shifted source provided $w\le\log_2 H-b-1$ and $b$ grows faster than $\log x$. Indeed the integer endpoints span length $O(H2^{-w})$, each value has $O(x2^w)$ preimages, and the word fixes a single residue modulo $2^b$. The same bound holds starting at depth zero and time zero.

Choose $b=\lfloor x^{3/4}\rfloor$. Discard initial and final $O(b)$ common times and divide the rest into successive blocks of length $b$. For a block starting at $l$, use for each member the depth $w=d(l-p_i)$. Discard enough final blocks to ensure $w\le\log_2 H-b-1$ and $l+2b\le T_*$. This costs $O(b)$ since $dT_*=v+O(1)$. With probability $1-o(1)$ the two crossings occur within $O(\sqrt x\log x)$ of the corresponding times $l-p_i$, by binomial concentration on the full experiment. All crossings in this range and their next $b$ steps fall within the horizon. Count words at the possible crossings *before* conditioning on this event. Given $u$, for any two prescribed crossing times and words the bound is $O(x^2 2^{-2b})$ by independence of the shifts. The overlap of the actual word ranges and nominal block loses $O(\sqrt x\log x)$ steps. For independent uniform words the aligned products on the overlap are independent signs. A union bound over times and blocks excludes absolute sums above $\sqrt b\log x$ on these overlaps, by Hoeffding and the word bound. The total omitted contribution, including partial blocks, is $o(x)$. This proves the cross-copy assertion.

## 3. The Brownian limit and its empirical form

Over common times $p_*\le l\le T_*$ use the rescaling
$$
       Z_i^{(x)}(d(l-p_*)/x)
                    =\frac{Q_i(l)-l/2}{d\sqrt x}.
$$
Interpolate linearly, extending to $\theta$ by the last value. In one copy these processes converge jointly to the coalescing Brownian motions $B_i$ on $[0,\theta]$. In two copies the limiting systems are independent.

Here are details of the convergence. Fix $\varepsilon>0$ smaller than one third of the least starting separation in rescaled units when there are distinct starting points. Within each copy keep all indices active until two rescaled paths are within $\varepsilon$ of one another. Retain the driver with priority according to a fixed ordering of the original coordinate labels, independent of the spatial order. Resolve multiple ties by a fixed rule. Continue this removal procedure among surviving paths. In the vector of martingales used for the limit theorem replace each removed coordinate's future centered increments by fresh independent fair increments. This replacement does not affect any other coordinates. Two coordinates that are both still active in one copy were separated by more than $\varepsilon$ at every previous retained time. The probability that their order was wrong initially tends to zero. The bounded steps prevent a crossing without a removal. Section 2.1, applied with charge threshold $d\varepsilon\sqrt x$, therefore makes their scaled off-diagonal predictable bracket $o_{\Pr}(1)$ uniformly in time. Section 2.2 gives the same assertion for paths in different copies. After a removal involving either path their future conditional covariance is zero. Each diagonal bracket tends uniformly to $t/(4d^3)$, because there are $x/d$ steps per unit time and the scaled increments have size $1/(2d\sqrt x)$.

These bracket estimates give independent driving Brownian motions, with the indicated starting points and variance. We include the martingale limit argument. Test any fixed linear combination of scaled increments on successive disjoint time intervals, writing $U_l$ for its contribution at step $l$ and $v_l$ for its conditional variance given the preceding history. The increments have conditional mean zero and magnitude $O(x^{-1/2})$. By Taylor expansion the conditional expectation of $\exp(iU_l+v_l/2)$ equals $1+O(x^{-3/2})$. All partial products have bounded magnitude since $\sum_l v_l=O(1)$. Telescoping expectations gives $\mathbb E\exp(i\sum_l U_l+\tfrac12\sum_l v_l)=1+o(1)$. Since the summed variance converges in probability to the deterministic Gaussian variance prescribed by the brackets, this proves the finite-dimensional convergence by characteristic functions. Tightness follows from the fourth-moment bound $O(k^2)$ for the sum of $k$ unscaled fair increments of any individual coordinate, or from the ordinary walk invariance principle on each coordinate. For fixed $\varepsilon$ the procedure of removing at distance $\varepsilon$ and making a removed path follow its survivor is continuous at almost every tuple of these Brownian paths, in the sense of convergence of the terminal positions and of removal times. Indeed there is almost surely no tie between competing contacts, no first contact exactly at the horizon and no tangency without crossing. For competing contacts of distinct pairs this uses that two linearly independent Brownian differences form a nonsingular planar Brownian motion, which almost surely misses a specified point. Ordinary one-dimensional Brownian regularity gives immediate crossing. Apply these facts after each of finitely many removals.

We must control the error from following the survivor after each removal. At a removal the actual states of the two paths have a normalized offset $O(x^{10})$ with probability $1-o(1)$ by the intercept and slope bounds of Section 2.1. This holds even at a random removal time since the bounds there were simultaneous. Until merger their signed charge difference is a martingale with increments of magnitude at most one. Over the next $\lfloor\varepsilon x\rfloor$ steps, or up to the horizon if sooner, its maximum change divided by $\sqrt x$ is $o_{\Pr}(1)$ as $\varepsilon\downarrow0$ uniformly in large $x$, by the maximal inequality. If this much time remains, the pair estimate gives failure to merge by then with probability $O(\sqrt\varepsilon)+o_x(1)$. Spend $C\log x$ fresh steps first to reduce the square-root offset moment to a constant and use expected absolute gap at most $d\varepsilon\sqrt x+O(\sqrt{\log x})$. These estimates are conditional only on the prefix at removal. There are finitely many removed coordinates, so the replacement changes the rescaled paths by a quantity tending to zero in probability in the successive limits $x\to\infty$, $\varepsilon\downarrow0$. Finally the Brownian removal operation at distance $\varepsilon$ tends to true coalescence by the same continuity argument at the first meeting, followed by induction. This proves the convergence, including independence of copies.

To pass from the common horizon to the individual time $T_*$, observe that the missing $p_i=O(\sqrt x)$ increments of each path have centered sum $o_{\Pr}(\sqrt x)$. Since $j_i-p_i/2=dj_i+O(1)$, define
$$
                 V_i(u+z)=
          \frac{j_i}{\sqrt x}+\frac{q_i(T_*)-T_*/2}{d\sqrt x}.
$$
The vector $V(u+z)$ tends in law to $B(\theta)$, and the version for two shifts tends to independent copies. Each coordinate of $B(\theta)$ has a continuous normal distribution. For any fixed rectangular box $I$ with coordinate faces and $u$ uniform on a piece of length $2^{x/2}$ as in Section 2, it follows that
$$
 \mathbb E_u\left|
      \Pr_z\{V(u+z)\in I\}-\Pr\{B(\theta)\in I\}\right|^2=o(1).         \tag{6}
$$
The first moment follows from one shift and the second from the two independent shifts given $u$. Uniformity follows by allowing any sequence of the specified intervals and octave pieces.

## 4. From counts to labels

Return now to the unshifted starts $n_i=\lfloor\beta_i u\rfloor$. For each individual start stop at the first time $t$ when $t-\alpha q_i(t)\ge v$ and write $q=q_i(t)$. Uniformly for a random angle in the octave,
$$
     t=\lceil v+\alpha q\rceil,\qquad
     q=\frac{T_*}{2}+\frac{q_i(T_*)-T_*/2}{d}+O_{\Pr}(x^{2/5}).         \tag{7}
$$
Indeed the first crossing lies within $O(x^{3/5})$ of $T_*$ with probability tending to one by the binomial maximal bound. The centered count on the extra or omitted interval is $O(x^{2/5})$ except on probability tending to zero. Substitute in $t-\alpha q=v+O(1)$. Binary word probabilities may be used with a bounded density factor since $T_*+O(x^{3/5})<x/2$, and $2^{x+\{s+j_i\alpha\}}$ has a bounded multiple of normalized linear density in its octave.

In the following comparisons retain only stopped prefixes with $t\le T_*+\lceil x^{3/5}\rceil$. The discarded probability is $o(1)$ unconditionally by the same binomial bound at that time. We impose no future count condition when estimating the pairs.

Partition a fixed bounded box in the $V$ coordinates into finitely many boxes of mesh $\Delta>0$. For upper coordinate endpoint $b_i$ put
$$
       k_i=\left\lceil T_*/2+\sqrt x\, b_i+x^{0.45}\right\rceil .
$$
By (7), on its box $0\le k_i-j_i-q\le\Delta\sqrt x+O(x^{0.45})$ except on a set of measure $o(1)$. For all these boxes together,
$$
        g_x(s+j_i\alpha)=g_y(s+k_i\alpha)
$$
except on a subset of their union of measure $O(\Delta)+o(1)$. We justify the assertion to avoid conditioning on the eventual count bin.

Let $U=2^{x+\{s+j_i\alpha\}}$, so the input is $\lfloor U\rfloor$. At the crossing the integer $T^t(\lfloor U\rfloor)$ differs by $O(x)$ from $3^q2^{-t}U$, by the record bound. For $l\ge q$ put $t_l=\lceil v+\alpha l\rceil$ and $w_l=\lfloor3^l2^{-t_l}U\rfloor$. The integer defining $g_y(s+(j_i+l)\alpha)$ equals $w_l$ or $2w_l+e$ with $e\in\{0,1\}$, since octave normalization uses $t_l$ or $t_l-1$. Reveal the fractional part of $U$ and the stopped prefix of length $t$. With a uniform integer source on this octave the two integers at $l=q$, the actual state and $w_q$, vary on a progression of odd stride $3^q$ and have a fixed difference $O(x)$. Thus the pair bound gives failure of equality of labels with probability $O(\sqrt{\log x/x})$. Changing from linear to logarithmic weighting costs at most an absolute factor.

For each $q\le l\le q+\lceil \Delta\sqrt x+3x^{0.45}\rceil$ reveal additional digits through $t_{l+1}$. All these indices are considered, without conditioning on which will be used. On this residue $w_l$ has step $2^a3^l$ and $w_{l+1}$ step $3^{l+1}$, where $a=t_{l+1}-t_l\in\{1,2\}$. Apply $a$ shortcut steps to $w_l$, using $b\le a$ odd steps fixed on this prefix. The result and $w_{l+1}$ have respective odd strides $3^{l+b},3^{l+1}$, and after ordering the second affine state equals $3^{|b-1|}$ times the first plus a bounded integer. This follows by applying the affine formula to the two unrounded arguments. The pair bound therefore costs $O(x^{-1/2})$ for each comparison. The label comparison of $w_l$ and $2w_l+1$ costs the same. Indeed after one step from $2w_l+1$ the state is $3w_l+2$, which can be compared directly with $w_l$ on the odd-stride progression before revealing extra digits beyond $t_l$. In each case the remaining progression has length $\gg2^{x/2}$ and can use $\lfloor x/4\rfloor$ bits. Sum over this range of $l$ and then over stopped prefixes. This proves the assertion with no factor for the number of boxes.

For the label product, ignore the part outside the bounded box for now. In each retained box the approximation gives a product of $g_y(s+k_i\alpha)$ with fixed $k_i$. To remove the condition on the box, average the original integrand in the real coordinate $u$ over translations $u\mapsto u+z$, $0\le z\le H$. On each octave piece this changes the integral by $O(H/2^x)$ by the weight $du/(u\log2)$ and endpoint translations. The lower profiles in the product can be frozen at $u$ with total error $o(1)$ for each fixed box. Indeed they have $O_m(2^y+1)$ breakpoints in the octave and each shift moves the angle by $O(H/2^x)$, giving $O_m(H2^{-v})$. The box test now averages as in (6). Subdivide the real-coordinate pieces into intervals of length $2^{x/2}$ and discard a bounded number of remainders of negligible mass. Use (6) and Cauchy–Schwarz, retaining the bounded lower product as weight. This replaces each box test by its limiting probability in the integral.

The resulting expression is the average of $F_y((k_i)_i)$ with the box probabilities of $B(\theta)$. Subtract the common integer part of $T_*/2+x^{0.45}$ from the indices. By (4) replacing the resulting indices by $\lfloor\sqrt x\,B_i(\theta)\rfloor$ within each box costs $O_m(\Delta)+o(1)$. The tails outside the bounded box have arbitrarily small probability by the one-copy limit, or simply by the binomial tails. Taking $x\to\infty$ first, then $\Delta\downarrow0$ and the box to all of $\mathbb R^m$ proves (5).

## 5. Iteration and the limiting colors

The one-step approximation is uniform over rescaled inputs in any fixed compact set. Otherwise pass to a violating subsequence with convergent rescaled coordinates. The argument for (5), including (4), applies there. The coalescing Brownian system also varies continuously in probability under a perturbation of its initial coordinates, using the same independent drivers and fixed priorities irrespective of how the starting positions are sorted. For initially equal points perturbed by $o(1)$, the time to meet tends to zero in probability by reflection, and the maximal discrepancy up to meeting tends to zero in probability by the stopped difference martingale. Thus (4) allows comparison with Brownian motions started at the actual rescaled coordinates.

Iterate with deterministic scales $x_0=x$, $x_{l+1}=x_l-\lfloor\theta x_l\rfloor$. For each fixed $n$, Brownian scaling and its Markov property give
$$
       F_x(j)=\mathbb E F_{x_n}
            \left((\lfloor\sqrt x\,B_i(t_n)\rfloor)_i\right)+o(1),
       \qquad t_n=1-(1-\theta)^n .                                  \tag{8}
$$
Indeed $x_n/x\to1-t_n$ and each time increment in the original units is $\theta(1-t_l)$. The rounding at any intermediate step costs $o(1)$ by (4) and the continuity just described. At each of the finitely many steps restrict first to a large compact box for the rescaled inputs, then discard its tail by tightness.

For $t\in[1/2,1]$, partition the indices by the survivor to which each has attached at time $t$. For a fixed attachment pattern with $k$ distinct survivors its subprobability law on the $k$ surviving positions has an $L^1$ density. Indeed one may use independent driving Brownian paths and always retain the driver with the higher fixed priority at a merger. The survivor positions are then the positions of $k$ specified independent paths on an event. Moreover the densities at $t_n$ tend in $L^1$ to those at 1. To see this, first fix $t_0<1$. Except with probability tending to zero as $t_0\uparrow1$, no merger occurs after $t_0$, since there are only finitely many mergers and none occurs at 1 almost surely. Freezing the pattern at $t_0$ and ignoring further collisions gives the convolution of its subprobability law with independent Gaussian increments, continuous in $L^1$ near time 1. The ignored paths cost at most twice the probability of a further merger in total variation norm, proving the assertion.

For each pattern replace its time-$t_n$ density by the time-1 density up to this $L^1$ error. Approximate that fixed density in $L^1(\mathbb R^k)$ by finite linear combinations of indicators of products of bounded intervals of positive length. Since the label is binary, a repeated index contributes just one factor to the product. On a product box the conditional integration in positions factors, for every fixed angle, into $k$ averages of $g_{x_n}$ over consecutive rotations. For each fixed interval of length $b>0$ there are $b\sqrt x+O(1)$ such rotations and only two partial endpoint weights, with total normalized error $O_b(1/\sqrt x)$. In the successive limits $x\to\infty$ and $n\to\infty$,
$$
       \frac{b\sqrt x}{\sqrt{x_n}}\ \longrightarrow\ \infty .
$$
By (3) every average tends in $L^2$ to $h$ in these successive limits. This follows also by diagonal selection if needed. The starting index only translates the function, preserving the norm. Boundedness implies that the integrated product tends to $h^k$. Sending the density approximation error to zero yields
$$
              \lim_{x\to\infty} F_x(j)=\mathbb E h^{K(1)},             \tag{9}
$$
where $K(1)$ counts distinct survivors among the specified starting points. Applying this to each subcollection determines the joint law of the binary variables by inclusion and exclusion. The law agrees with independent assignment of colors of mean $h$ to distinct survivors.

For a pair at separation $|a|$ the Brownian difference has variance rate $1/(2d^3)$ until it reaches zero. The reflection principle gives meeting probability $\operatorname{erfc}(d^{3/2}|a|)$ by time one, proving (1). The triangular average of this pair formula gives (2), by bounded convergence for the associated step functions.

## 6. The complete critical grid

For fixed $A>0$, the preceding finite-dimensional statement implies
$$
 \lim_{x\to\infty}\Pr_s\{g_x(s+j\alpha)=0
                      \text{ for all }0\le j\le\lfloor A\sqrt x\rfloor\}
               =\lim_{m\to\infty}\mathbb E(1-h)^{K_m},              \tag{10}
$$
where $K_m$ counts distinct Brownian survivors at time one from the $2^m+1$ equally spaced points of $[0,A]$. The right side is strictly positive if $h<1$. We give the extra tightness argument because finite-dimensional convergence alone could miss exceptional isolated labels.

### 6.1 Fair pair survival without stationary classification

Suppose that two current states at a binary prefix have the form $z,3^k z+c$, where $z$ has fresh odd slope in the common binary suffix, $0\le k\le C\sqrt n$ and $|c|/3^k\le n^C$. The probability of remaining distinct as charged state-count classes after $n$ more bits is
$$
                       \operatorname{erf}(k/\sqrt n)+o_C(1).        \tag{11}
$$
This is the two-representative case of the [critical fusion law](CollatzCriticalLaw.md). Here is a direct proof using Section 2.1 and the fair pair estimate.

Write $D_l=k+q_2(l)-q_1(l)$ for the signed gap. For $D_l\ge0$ the current affine relation between the states has offset
$$
             c_l=F_2(l)-3^{D_l}F_1(l)+3^{q_2(l)}2^{-l}c ,
$$
where $F_i(l)$ are the two path intercepts relative to their respective starts. Both are at most $n^{10}$ throughout, and $|D_l|\le C'\sqrt n\log n$ throughout, with probability $1-o(1)$ by square-root moment contraction and binomial maximal bounds. For fixed counts the last term in $c_l$ is a deterministic translation. Thus on these bounds at time $l$, the possible $c_l$ lie in an interval of length $O(n^{10}3^{D_l})$, and fixing $c_l$ restricts $F_1(l)$ to an interval of length $O(n^{10}3^{-D_l})$.

Fix $\varepsilon>0$ and stop at the first $D_l\le\varepsilon\sqrt n$. Omit the first $\lceil n^{2/3}\rceil$ steps from all bracket estimates. For later block starts preceding the stop and satisfying the good bounds there,
$$
           2^l\ge3^{D_l}\ge2^{\lfloor n^{1/3}\rfloor}
$$
for all sufficiently large $n$. Section 2.1 therefore applies with $b=\lfloor n^{1/3}\rfloor$ and gives a uniform $o_{\Pr}(n)$ bound on the partial sums of the two parity-sign products up to the stop or horizon. In particular no estimate requiring $2^l\ge3^{D_l}$ is used during the initial steps. One may use the marginal uniform words from $z$ because its multiplier on the fresh binary source is odd. The affine relation fixes the required residue of $c_l$ modulo $2^b$ for each prescribed pair of next words once the counts are fixed.

Pass to a sequence with $k/\sqrt n\to a>0$ and choose $\varepsilon<a$. Replace the two signs after stopping by independent fresh signs. The signed gap martingale, scaled by $\sqrt n$ with time divided by $n$, converges to Brownian motion started at $a$ with variance rate $1/2$. Indeed its conditional variance per step before scaling is one half minus half the parity-sign product, and it is $1/2$ after the replacement. The bracket estimate and the bounded steps suffice as in Section 3. Thus the chance of avoiding the stop through $\lfloor tn\rfloor$ tends to $\operatorname{erf}((a-\varepsilon)/\sqrt t)$ for $0<t\le1$, by reflection. Avoidance through $n$ implies survival.

For the other direction the normalized offset remains bounded by $n^{C'}$ for all steps except on probability $o(1)$, increasing $C'$ if necessary. Indeed with the smaller charge taken first, its square-root moment contracts at each step up to an additive constant, starting at most $n^{C/2}$. Markov's inequality and a union bound prove the claim. If the stop occurs by $(1-\delta)n$, $0<\delta<1$, use $O_C(\log n)$ further fair steps to reduce this moment to a constant and then the pair estimate. Conditional on each such stopped prefix with a good current offset, failure of merger by $n$ has probability at most
$$
              O_C\big((\varepsilon\sqrt n+\sqrt{\log n})/\sqrt{\delta n}\big),
$$
by the signed martingale gap bound during the extra steps. Send $\varepsilon\downarrow0$ and then $\delta\downarrow0$. If $a=0$, the same last estimate starting at time zero with $k=o(\sqrt n)$ gives survival probability $o(1)$. This proves (11), with uniformity by subsequence selection.

The argument also gives an alternative proof of the full conditional critical fusion formula in that note. After its Section 2 the residual horizon is $n=N-o(N)$ and there are $m=O((\log n)^2)$ classes, all with polynomial normalized offsets and total charge range $g=O(\sqrt n)$. Sort these representatives by initial charge, with a fixed order at ties. With probability $1-o(1)$, throughout the remaining steps no earlier representative exceeds any later one in charge by more than $n^{3/8}$. To prove this, note first that all normalized offsets stay polynomial simultaneously by the moment estimate above. For each pair consider its first tie. Over the next $\lceil\sqrt n\rceil$ steps, truncated at the horizon if necessary, the signed gap from the tie stays within $n^{3/8}$ except with exponentially small probability by the maximal inequality. If all these steps are available the pair merges by their end except with probability $O(n^{-1/4}\sqrt{\log n})$ by the equal-charge pair estimate. At most $m^2$ comparisons are needed. This proves the order assertion.

If the original extreme representatives have merged by $\lfloor(1-\delta)n\rfloor$, every remaining pair has gap at most $2n^{3/8}$ there, outside the preceding exceptional event. With polynomial offsets at that time, a further $O(\log n)$ steps of moment contraction and the fair pair bound give failure of full fusion by $n$ with probability $o(1)$ after summing over the $m$ representatives. These conditional estimates require only the gap and offset bounds at that deterministic time. Conversely full fusion implies merger of the original extremes by $n$. Apply (11) to those extremes at the two horizons and let $\delta\downarrow0$ to obtain fusion probability $\operatorname{erfc}(g/\sqrt n)+o(1)$. This recovers the critical formula using only the elementary preparation in that note and the fair pair bounds. It makes no claim here about the moderate-deviation regime.

### 6.2 From a finite mesh to all indices

We compare all indices within a small interval of the grid with its two endpoints. To handle wraps without conditioning the random bits on the angular piece, set $Y=2^x$, $n=\lfloor2^{x+s}\rfloor$, and use the candidate starts
$$
 z_{j,e}=\lfloor 3^j2^{-p_j} n\rfloor+e,\qquad
 p_j=\lfloor j\alpha\rfloor,\qquad -1\le e\le2,\quad e\in\mathbb Z .
$$
The actual label is among these four, since doubling the wrapped integer floor changes the unwrapped floor by at most one. As reference for each endpoint index use $e=0$. The finitely many endpoint references agree with the actual sampled labels with probability tending to one by the fixed-shift pair bound and the bounded density of $\lfloor 3^j 2^{-p_j}n\rfloor$ on an interval of length $O(Y)$ (the map of $n$ is injective).

For each candidate define the common clock after $p_*+r$ bits of $n$, where $p_*=\max_jp_j$. Its elapsed time is $p_*-p_j+r$, and its charge $Q_{j,e}(r)$ is $j$ plus its odd count. All states have the form $3^{Q_{j,e}(r)}Z+c_{j,e}$ on the common fresh binary suffix $Z$. Work first with uniform binary digits. All eventual tests below concern prefixes of length $\le p_*+x/4$, for which the actual angular mass is bounded by an absolute multiple of the fair-bit mass.

For $r_0=\lfloor\eta x\rfloor$ and fixed $0<\eta<1/20$ we claim
$$
 \begin{split}
 &\mathbb E_2 K_{r_0}\ll_A 1+\eta^{-1/2},\\
 &\max_{j,e}|Q_{j,e}(r_0)-(p_*+r_0)/2-dj|
                        \le C_A\eta^{1/4}\sqrt x
 \end{split}\tag{12}
$$
where $K_r$ counts all charged classes. The second assertion has exceptional probability tending to zero as first $x\to\infty$ and then $\eta\downarrow0$. All normalized offsets at $r_0$ are also $\le x^{20}$ except on probability $o(1)$.

For details, begin with $O_A(\sqrt x)$ candidates whose initial charge range is $O_A(\sqrt x)$. In their affine formulas on the original $n$ the leading term is $3^Q2^{-p_*-r}n$, and each initial error is at most $4(3/2)^{p_*}$. After $s=\lceil C_A'\sqrt x\rceil$ fair steps all square-root error moments are bounded, by choosing $C_A'$ sufficiently large for the contraction with coefficient $(1/\sqrt2+\sqrt{3/2})/2<1$. This persists, giving the normalized offset bound by cancellation and a union bound. At $s$ sort all the candidates by charge. The sum of adjacent gaps is $O_A(\sqrt x)$, and the normalized offset of adjacent states is bounded by the sum of the two absolute errors. The conditional pair estimate summed over adjacent edges gives $\mathbb E_2 K_r\ll_A 1+\sqrt{x/r}$ for $r\ge2s$.

At $2s$ the centered charges agree with $dj$ up to $o_{\Pr}(\sqrt x)$ uniformly by binomial tails and a union bound, including the $p_*-p_j$ initial steps. Double the common time from $2s$ to $r_0$ with a final shorter step as necessary. For an increment of length at most $r$ beginning at $r$ use one member per current class. The probability that any centered increment has magnitude $>v\sqrt{r_0}(r/r_0)^{1/4}$ is at most
$$
       2\,\mathbb E_2K_r\exp(-2v^2\sqrt{r_0/r}).
$$
Summing over doubling times gives $O_A((1+\eta^{-1/2})e^{-c v^2})$ for $v\ge1$. The thresholds sum to $O(v\sqrt{r_0})$. Taking $v=\eta^{-1/4}$ proves (12).

Now fix a subdivision into $2^m$ segments of scaled length $\Delta=A/2^m$, rounding the endpoints down to integer indices. On (12) discard prefixes with $K_{r_0}>\eta^{-2}$ at cost $O_A(\eta^{3/2})$. In each segment sort the distinct classes at $r_0$ by charge, including all four offsets. Follow for another $t=\lfloor x/8\rfloor$ steps. Let $K'$ be the resulting class count of that segment and $I'$ the indicator that the two endpoint references are still distinct classes. Then $K'-1-I'\ge0$, and it is at least one if a class survives which contains neither endpoint reference.

The expected value of $K'-1$ is at most the sum of the adjacent nonmerger probabilities. By (11) each is $\operatorname{erf}(g/\sqrt t)+o(1)$ for the corresponding initial gap $g$. Their sum of gaps is at most $(d\Delta+O_A(\eta^{1/4}))\sqrt x+O(1)$. The expectation of $I'$ is $\operatorname{erf}(g_*/\sqrt t)+o(1)$ with $g_*=(d\Delta+O_A(\eta^{1/4}))\sqrt x+O(1)$. The errors are uniform and there are at most $\eta^{-2}$ classes for fixed $\eta$. Using $\operatorname{erf}(v)\le 2v/\sqrt\pi$ and its cubic remainder at zero gives
$$
        \mathbb E_2(K'-1-I'\mid\text{prefix})
                    \ll_A \Delta^3+\eta^{1/4}+o_{x\to\infty}(1).
$$
If all chosen endpoints have label zero but any other actual grid point is labeled one, such an extra class must survive somewhere, except for an endpoint-reference disagreement. Sum over the segments, convert the prefix bound to angular mass and take first $x\to\infty$ and then $\eta\downarrow0$ at fixed $m$. The missed discrepancy is $O_A(2^m\Delta^3)$, which tends to zero. The finite-dimensional law applied to $1-f$ proves (10).

Finally by ordering and reflection,
$$
     \mathbb E K_m=1+2^m\operatorname{erf}(d^{3/2}A/2^m)
                       \le1+2d^{3/2}A/\sqrt\pi .
$$
The finite distributions of coalescing Brownian paths are consistent under restriction to subsets, by the usual independent-path construction (choose retained indices first). Jensen's inequality gives the lower bound $(1-h)^{1+2d^{3/2}A/\sqrt\pi}$ in (10) for $h<1$. The limit also follows directly from the preceding discrepancy estimate and does not require constructing an uncountable starting family.

## 7. Transfer to actual intervals

Set
$$
          \Psi_h(B)=\lim_{m\to\infty}\mathbb E(1-h)^{K_m(B)}
$$
with $K_m(B)$ the dyadic survivor count of (10) on $[0,B]$. Write $M_X(D)$ for the fraction of integer anchors $1\le n\le X$ with all $D$ labels $f(n),\ldots,f(n+D-1)$ zero. If $L=\log_2X$ and $\log_2 D/\sqrt L\to A\in(0,\infty)$, then
$$
 \Psi_h(\Gamma A/d)
      \le \liminf M_X(D)\le\limsup M_X(D)
      \le\Psi_h(A/d),                                                \tag{13}
$$
where $\Gamma=3.65146\ldots$ is the binomial upper constant in Section 5 of the [critical fusion law](CollatzCriticalLaw.md). In particular
$$
             \liminf M_X(D)
                \ge (1-h)^{1+2\Gamma\sqrt d\,A/\sqrt\pi}.              \tag{14}
$$
This exponential-in-$A$ lower bound improves the quadratic dependence in the exponent from applying simultaneous merger alone. All limits in (13) hold at fixed $A$. For $0<h<1$ there is in fact a constant $0<\rho_h<\infty$ such that
$$
    \Psi_h(B)=\exp(-\rho_h B+o(B))\qquad (B\to\infty).
$$
Consequently as $A\to\infty$ the left and right bounds in (13) have exponents $-(\Gamma\rho_h/d+o(1))A$ and $-(\rho_h/d+o(1))A$ respectively. With the additional 3-adic input of the [early count range theorem](CollatzEarlyRange.md), the same grid arguments give the exact limit $M_X(D)\to\Psi_h(A/(\kappa-\alpha))$, where $\kappa$ is the Haar-optimal inverse cost per odd step. We give the elementary two-sided bounds (13) here separately from that input.

### 7.1 The Brownian exponential rate

All finite grids containing the endpoints of $[0,B]$ give the same limit for the probability of all labels being zero as the mesh tends to zero. To see this, insert additional points in the grid and couple by restriction. By ordering, the expected increase in survivor count over a segment of length $u$ is at most
$$
                 2d^{3/2}u/\sqrt\pi-\operatorname{erf}(d^{3/2}u)
                    =O(u^3).
$$
Indeed the expected count minus one is the sum of adjacent nonmeeting probabilities. Thus the overall increase is $O(B\,\mathrm{mesh}^2)$, which also bounds the change in the all-zero probability. Compare any two grids via their union.

Fix a large spacing $R$. Retain only the $r=1+\lfloor B/R\rfloor$ points $0,R,\ldots,(r-1)R$ in a refinement. Let $K$ be their survivor count. Build the coalescing system by using independent continuous Brownian drivers, keeping one driver upon each contact. Write $W_i$ for the largest absolute displacement from its start of the $i$-th independent driver through time one. Each cluster of initial points has its span covered by the ranges of its own drivers, since every merger joins two intersecting ranges. Its span is at least $R$ times its size minus $R$. Hence
$$
               (r-K)R\le 2\sum_{i=1}^r W_i .
$$
The $W_i$ are independent with a finite exponential moment by reflection. Choose $R>4\mathbb E W_1$. An exponential Markov bound at a sufficiently small positive parameter gives $\Pr(K<r/2)\le e^{-c r}$ for some $c>0$. Thus
$$
              \Psi_h(B)\le e^{-cr}+(1-h)^{r/2}.
$$

For completeness $\Psi_h(B+C)\ge\Psi_h(B)\Psi_h(C)$. On adjacent finite grids first run the two systems independently, giving every driver of the right grid priority over all drivers strictly to its left within that grid. For their union retain these priorities inside the right grid but give every left-grid driver higher priority than every right-grid driver. Use the same independent drivers in the two constructions. A duplicate at the shared boundary is discarded from the right grid in the union at time zero. The left-grid paths are unaffected. At each time the active right-grid drivers in the union are a suffix, possibly empty, of those active in the independent right system. Indeed a contact with the left removes the leftmost remaining right driver. A contact within the suffix has the same effect in both systems. A contact in the independent right system of a driver outside the suffix with one inside preserves the latter by priority. These facts prove the assertion by induction over the finitely many contacts. The union survivor count is therefore at most the sum of the two independent counts. Taking expectations of $(1-h)$ raised to these counts and then refining proves the inequality.

The function $-\log\Psi_h$ is subadditive and bounded on bounded intervals by Section 6. Splitting $B$ into pieces of fixed length and a remainder gives
$$
              \rho_h=\lim_{B\to\infty}-B^{-1}\log\Psi_h(B)
                    =\inf_{B>0}-B^{-1}\log\Psi_h(B).
$$
The separated-driver estimate makes this limit positive when $0<h<1$. With further results on coalescing Brownian systems, the [local fractions note](CollatzLocalFractions.md) gives the explicit value of $\rho_h=2d^{3/2}\chi(1-h)$ in its notation.

### 7.2 Comparing the grid with the original labels

We record two technical extensions used in the transfer.

* The angular distribution in (9) and (10) may be replaced by the ordinary uniform distribution in the real octave. More generally a bounded fixed piecewise Lipschitz density on the circle, or any translate thereof, gives the same limit. To check this, carry the density as a test factor through (5). In the averaging by $z$ its $L^1$ translation error is $O(H/2^x)$ uniformly over translates. The common shift of indices in (5) now translates the test by a deterministic angle (the removed common integer times $\alpha$). Start with the least index zero and keep the same common shift for all boxes before rounding. At each further iteration, sorting and subtracting the least input index may depend on the previous steps. Equivalently, use (5) without subtracting the least index on the right. Translating to make the initial indices nonnegative and translating back at the end cancel exactly, since the Brownian starts translate by the same amount. For actual input integers $j_i$, Brownian starts $j_i/\sqrt x$ and outputs rounded by $\lfloor\sqrt x B_i(\theta)\rfloor$, this cancellation is exact, up to harmless unit rounding. The remaining shift is always the common deterministic $\lfloor T_*/2+x^{0.45}\rfloor$ and is independent of the Brownian realization. Thus in (8) the accumulated test translation is deterministic. In Section 5 the box averages converge in $L^2$, so any uniformly bounded test of integral one, including this translated density, gives the claimed limit. The error control in Section 6 only requires a bounded density.
* Section 6 permits any fixed polynomial in $x$ in place of the four-offset range, for the assertion that an extra label is missed by the finite mesh with probability $O_A(2^m\Delta^3)$ in the limit. At $r=\lceil\sqrt x\rceil$ the expected number of classes for a fixed $j$ is $O(1)$ by the block estimate on this polynomial length, since the first candidate is uniform modulo $2^{p_*-p_j+r}$ by first revealing $p_j$ bits. Keep one per class and spend another $C_A\sqrt x$ bits contracting their errors before sorting. Their expected total square-root error is then $O_A(\sqrt x)$, since at selection the errors are at most a fixed polynomial times $(3/2)^{O_A(\sqrt x)}$. The initial concentration over polynomially many paths still costs $o(\sqrt x)$ by binomial tails. The rest of (12) and the adjacent edge argument are unchanged. The endpoint references remain the same. Consequently the probability of label zero simultaneously on **all** these candidate starts has the limit $\Psi_h(B)$.

Work on an octave $Z\le n<2Z$ and write $l=\log_2 Z$, with $\log_2 D/\sqrt l\to A$. For the lower estimate put $a=\lceil\log_2 D\rceil$, $Y=Z/2^a$, $y=\log_2 Y$ and $n_0=\lfloor n/2^a\rfloor$. Stop each member of the block when its slope first falls to $\le2^{-a}$. With probability $1-o(1)$ all stops have occurred by $\lceil s a\log 2\rceil$ for any fixed $s>s_*$ sufficiently close to $s_*$. Here $s_*$ is the root between 41 and 42 of
$$
      s_* I\left(\frac{s_*\log2-1}{s_*\log3}\right)=1,\qquad
      I(v)=v\log(2v)+(1-v)\log(2(1-v)).
$$
Indeed the probability of a single path missing the crossing is at most $\exp[-(s I((s\log2-1)/(s\log3))+o(1))a\log2]$ by the binomial tail, and there are at most $2^a$ paths. Binary period errors are exponentially small in $l$ since all times are $O(\sqrt l)$.

At a crossing with $j$ odd inputs, the time is $a+\lceil\alpha j\rceil$, hence
$$
                j\le \frac{s\log2-1}{\alpha}a+O(1).
$$
The integer endpoint differs from $3^j2^{-\lceil\alpha j\rceil}n_0$ by $O(\sqrt l)$ by the record intercept bound, since the block member differs from $2^a n_0$ by at most $2^{a+1}$. Doubling the endpoint if necessary, its label is that of a candidate
$$
           \lfloor 3^j2^{-\lfloor\alpha j\rfloor} n_0\rfloor+e,
                             \qquad |e|\le C\sqrt l .                 \tag{15}
$$
The law of $n_0$ is uniform on the octave at height $Y$ up to negligible rounding at the ends. Apply the two extensions to (10). Sending $s\downarrow s_*$ gives the lower estimate in (13) since $\Gamma=d(s_*\log2-1)/\alpha$. The function $\Psi_h$ is continuous. Adding an interval of length $\xi$ to the Brownian grid can change the all-zero event only if the two endpoints of that interval remain distinct, of probability $\operatorname{erf}(d^{3/2}\xi)$ by ordering. This bound follows first for finite grids containing the two endpoints, then by taking dense refinements. Alternatively the uniform mesh approximation of Section 6 on bounded lengths gives continuity. By monotonicity and continuity, (10) therefore holds for every sequence of grid lengths with $J/\sqrt x\to A$.

For the upper estimate put $a=\lfloor\log_2 D\rfloor$ and again set $Y=Z/2^a$, $y=\log_2 Y$, $n_0=\lfloor n/2^a\rfloor$. Choose a fixed finite grid of indices $j/\sqrt y$ in $[0,B]$ with $B<A/d$. For each $j$ put $k=\lfloor dj\rfloor\le a$. The first $2^a$ members of the block realize all binary parity words of length $a$. Choose a fixed one of odd count $k$, taking its unique representative in that subblock. The state after these steps is
$$
                            w=3^k n_0+b,\qquad 0\le b\le3\cdot3^k.
$$
The offset depends only on the low $a$ bits of $n$ and the prescribed word. Compare with the reference $z_j=\lfloor3^j2^{-p_j}n_0\rfloor$, $p_j=\lfloor\alpha j\rfloor$.

Conditional on the low $a$ bits, $n_0$ is still uniform on its octave up to boundary errors. Run $w$ for $p_j$ steps, revealing the low $p_j$ bits of $n_0$. Its charged slope on the remaining suffix is $3^{k+q}$ with $q$ binomial $(p_j,1/2)$ up to negligible period error. The reference has slope $3^j$. The charge gap is $|k+q-j|=o_{\Pr}(\sqrt l)$ since $k+p_j/2=j+O(1)$ and $p_j=O(\sqrt l)$. The normalized offset is at most $\exp(O_A(\sqrt l))$ deterministically, by cancellation of the common suffix and the affine bounds. Use $C_A\sqrt l$ more fair steps to contract the square-root offset moment to a constant. The expected gap increases by at most $O_A(l^{1/4})$ by the martingale bound. Thus the pair estimate over another $\lfloor l/8\rfloor$ steps gives equality of labels except on probability $o(1)$. The full number of bits used is less than $l/3$, so the binary comparison is valid on the actual octave. For finitely many selected indices all label agreements hold simultaneously up to $o(1)$. The fixed references agree with the corresponding exact angular floors up to a negligible set by the bounded-shift comparison in Section 6. If the block has no one, neither does this finite grid. Refine the grid, then take $B\uparrow A/d$ to obtain the upper estimate.

Finally partition $1\le n\le X$ into a fixed number of consecutive dyadic octaves counted downward from $X$ and a remaining initial segment. On each retained octave $l=L+O(1)$ and the parameter $A$ is unchanged. Taking the number of octaves arbitrarily large proves (13) for the prefix.

For the basin indicator, the lower estimate (14) also applies to the normalized exact gap sum for any odd-step budget, because removing successful starts can only increase the missed fraction. In particular, under the predecessor-density implication that a counterexample forces $h<1$, the following would suffice for full convergence. For a sequence of fixed coefficients $A\to\infty$, show
$$
       -A^{-1}\log\left(\liminf_{X\to\infty}
                   M_X(\lfloor2^{A\sqrt{\log_2X}}\rfloor)\right)
                           \longrightarrow\infty .
$$
The required superexponential decay is open. The long-rotation estimate alone gives no such rate.

## 8. The entrance parameter for the basin of 1

For the particular indicator of reaching 1, there is an exact expression for $h$ in terms of the geometric inverse letters. Put $\lambda=\log(4/3)=2d\log2$. Let $e_i$ be independent with $\Pr(e_i=k)=2^{-k}$ for positive integers $k$, and write
$$
             S_i=\sum_{l\le i}e_l,\qquad
             \beta_N=\sum_{i=1}^N3^{i-1}2^{-S_i}.
$$
Use this rational number both in the reals and modulo $3^N$, with powers of two inverted modulo $3^N$. Then
$$
 h=\lim_{N\to\infty}\frac{2\cdot3^N}{\lambda N}
          \mathbb E\!\left[\frac{\mathbf1_{\{\beta_N\equiv1\bmod3^N\}}}
                                  {1-\beta_N}\right].               \tag{16}
$$
The integrand is defined to be zero off the indicated event. On the event its denominator is positive. This is a reweighting of the inverse-word representation in [Valbuena, Sections 9–10](https://raw.githubusercontent.com/x1xhlol/collatz-two-coordinate-obstruction/v2026.09.28.5/paper/tao-basin-densities.pdf). His Theorem 14 treats Cesàro averages of *unweighted* ternary cylinder densities and identifies a corresponding weighted basin limit.

For an odd positive integer $n$ let $p(n)$ count odd inputs before reaching 1, with $p(n)=\infty$ on failure. There is the exact identity
$$
           3^N\mathbb E\!\left[
               \frac{\mathbf1_{\{\beta_N\equiv1\bmod3^N\}}}{1-\beta_N}
                         \right]
               =\sum_{\substack{n\ \mathrm{odd}\\p(n)\le N}}\frac1n . \tag{17}
$$
Indeed the congruence permits the $N$ successive inverse steps $w_i=(2^{e_i}w_{i-1}-1)/3$ starting at $w_0=1$. At each step reduce modulo 3 and then divide the remaining congruence by 3. Each state is a positive odd integer and $w_N=2^{S_N}3^{-N}(1-\beta_N)$. The first-hit path reversed, preceded by $N-p(n)$ copies of the loop of exponent two at 1, is the unique such word for each eligible $n$. Forward odd-to-odd iteration determines every exponent. Multiplying the word's mass $2^{-S_N}$ by $3^N/(1-\beta_N)$ gives precisely $1/n$.

For completeness the right side equals $\lambda hN/2+o(N)$. The [first-hit clock estimate, Theorem 2](CollatzDensityClocks.md) gives $\tau_T(n)/\log_2 n\to1/d$ on the basin in the sense of natural density, where $\tau_T$ counts shortcut steps. This implies that outside a set of natural density zero among all starts,
$$
            (1-\varepsilon)\log n/\lambda\le p(n)
                         \le(1+\varepsilon)\log n/\lambda
$$
on the basin, for each fixed $0<\varepsilon<1$. Indeed $\tau_T(n)=\log_2 n+\alpha p(n)+O(\log(p(n)+2))$ by multiplying step ratios and using distinctness of the inputs before a first hit. Since $p(n)\le\tau_T(n)$, the error is $o(\log n)$ on the retained starts, and $(1/d-1)/(\alpha\log2)=1/\lambda$. The basin has natural density $h$ and its odd part has density $h/2$ by the doubling property. A density-zero exceptional set contributes $o(N)$ to the reciprocal sum through $2^{8N}$ by partial summation.

The part of (17) above $2^{8N}$ is exponentially small. Use the unpadded first-hit words of lengths $p\le N$. For such a word
$$
          \frac1{1-\beta_p}
                 =\prod_{i=1}^p\left(1+\frac1{3w_i}\right)
                 \ll (N+1)^{1/3}
$$
by distinctness of the $w_i$. A height above $2^{8N}$ requires $S_p>8N$, so after discarding the integrality constraint its reciprocal contribution is bounded by
$$
     C(N+1)^{1/3}\sum_{p\le N}3^p\Pr(S_p>8N)
              \ll (N+1)^{4/3}\,[9(2/3)^8]^N ,
$$
using $\mathbb E(3/2)^{e_i}=3$. Now squeeze the harmonic mass between the odd basin sums through $\exp(\lambda N/(1+\varepsilon))$ and $\exp(\lambda N/(1-\varepsilon))$, with $\varepsilon$ small. Partial summation and then $\varepsilon\downarrow0$ prove (16).

The factor $(1-\beta_N)^{-1}$ in (16) is essential. In particular, prepending a loop replaces a real offset $\beta$ by $(1+3\beta)/4$ and multiplies this factor by $4/3$. The resulting gain cancels the loop's factor $3/4$ in the normalized geometric mass. Bounds for the unweighted ternary law alone do not control this singular weight. The angular evolution carries this parameter as the mean of the terminal colors. A proof that the right side of (16) is one would still be needed to settle convergence in this way.
