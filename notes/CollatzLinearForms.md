# Independence for systems of linear forms in Collatz labels

Put $T(n)=n/2$ on even integers and $(3n+1)/2$ on odd integers. A label is a bounded function with $f(Tn)=f(n)$ for positive inputs. Write $h(f)$ for its natural mean by [Density and clocks](CollatzDensityClocks.md), Theorem 1. No assumption on absence of extra components is made.

**Linear forms theorem.** Let $B$ be a bounded Jordan measurable subset of $\mathbb R^r$ of positive volume, and choose $\mathbf n$ uniformly among the integer points of $XB$. Let $A_1,\ldots,A_m$ be fixed nonzero integer linear forms positive almost everywhere on $B$, and let $b_i$ be integer offsets with $\log(2+|b_i|)=o(\log X)$. Suppose that for $i\ne j$
$$
                 A_i\ne 2^u3^v A_j
                     \qquad (u,v\in\mathbb Z).                     \tag{1}
$$
For any bounded labels $f_i$,
$$
             \mathbb E \prod_{i=1}^m f_i(A_i(\mathbf n)+b_i)
                        \ \longrightarrow\ \prod_{i=1}^m h(f_i).     \tag{2}
$$
Values on nonpositive inputs can be assigned arbitrarily in a common bounded range. The joint law for finite-valued labels follows by taking indicators. Within a class of forms related by $2^u3^v$ the joint law is instead the law of the labels evaluated at the same start, in the natural density limit. Different classes give independent samples.

For instance, the labels at $n,5n,7n,11n$ become independent, and the same holds along every fixed finite arithmetic progression with a random common difference of order $X$. The centered indicator of any union of components has vanishing Gowers norms of all fixed orders and is orthogonal to every bounded multiplicative function, uniformly over those of modulus at most one. None of these conclusions by itself forces a binary label to be constant.

In fact (2) holds for varying integer forms of coefficient magnitude $\exp(o(\sqrt{\log X}))$ under (1), still with positivity almost everywhere and with fixed labels and fixed $B$. The extension to repeated classes uses the corresponding equivalence relation at each $X$. We use the descent, notation and Brownian comparison of [Rotation profile](CollatzRotationProfile.md), RP. The additional input for proportional forms is a bound on the total time spent at small odd-count differences when a rational slope ratio prevents absorption. For nonproportional forms the bracket calculation is simpler.

## 1. Continuous inputs and angular positions

It suffices to prove (2) for binary labels by approximating bounded labels with simple functions of their values. Put
$$
          x=\log_2 X,\qquad \alpha=\log_2 3,\qquad d=1-\alpha/2.
$$
Dividing each $A_i$ by the common power of two in its coefficients is harmless once offsets are removed, by exact invariance. Hence we will take each $A_i$ to have some odd coefficient. Normalize further by
$$
         L_i=2^{-l_i}A_i,\qquad
           l_i=\lfloor\log_2\max_j |A_{ij}|\rfloor\ge0,
$$
where $A_{ij}$ are coefficients. On any subsequence we may pass to convergent $L_i$. Their limits are nonzero and nonnegative almost everywhere on $B$, hence positive almost everywhere there. We can work on fixed closed axis-parallel boxes in the interior where all these limiting forms are positive. Finitely many such boxes with disjoint interiors cover all but arbitrarily small volume. On a fixed box $D$ the $L_i$ are bounded above and below by positive constants for all large $x$. Write $\mathbf w$ for uniform measure there or its random argument.

Here is the justification for the reductions on a box. Conditional on the fractional parts of $X\mathbf w$ we have a product of intervals of consecutive integers of lengths comparable to $X$, up to negligible endpoint losses. Write $\mathbf n=\lfloor X\mathbf w\rfloor$ coordinatewise. Freeze all but one coordinate on which a particular reduced $A_i$ has odd coefficient. If $z=A_i(\mathbf n)$ and $a\ge0$ is the removed dyadic exponent, the $a$-step iterate of $2^a z+b_i$ equals $3^p z+c$ with $0\le p\le a=o(\sqrt x)$, and $|c|=2^{o(x)}$, both fixed as $z$ varies. This follows from the affine formula and the initial $a$ bits being fixed. Thus its label differs from that of $z$ with probability $o(1)$. Indeed the odd stride supplies $\lfloor x/2\rfloor$ fair low bits up to exponentially small boundary cost. Use the [fair pair estimate](CollatzFairPairProof.md), spending $o(x)$ initial steps if needed to burn the square-root offset down to bounded expectation as in RP §3. During that time the expected absolute charge gap increases by at most the square root of the number of steps. The initial burn can be chosen uniformly because the logarithm of the offset bound is $o(x)$.

We may compare $z$ in exactly the same way to $\lfloor X A_i(\mathbf w)\rfloor$, which differs by a fixed $2^{o(x)}$-size shift given the fractional parts. To reduce the latter to the angular version put $U=X A_i(\mathbf w)$. On the box
$$
       2^{x+\{\log_2 L_i(\mathbf w)\}}= 2^{-b}U,\qquad
       b=\lfloor\log_2 A_i(\mathbf w)\rfloor=l_i+O(1).
$$
For each possible $b\ge0$, the density of $U$ is $O(1/(2^b X))$ on a range $O(2^b X)$ by linear projection. Split $\lfloor U\rfloor=2^b z'+r$ by $0\le r<2^b$. Apply the preceding comparison to $z'$ and $2^b z'+r$ for each $r$, average with weights $O(2^{-b})$, and sum over the bounded list of $b$. For negative $b$ exchange the two variables. Thus the initial label agrees in probability with
$$
    g_{x,i}(\log_2 L_i(\mathbf w)),\qquad
            g_{y,i}(s)= f_i(\lfloor 2^{y+\{s\}}\rfloor).
$$

If two of the original forms are related by $2^u3^v$, their reduced forms have ratio $3^v$ with $|v|=o(\sqrt x)$ by the coefficient bounds. Compare their integer arguments after removing offsets by the same fair pair estimate with initial gap $|v|$ and zero offset. Hence we can evaluate all labels in one class at the same argument, at $o(1)$ error, and apply (2) to their product. There are only finitely many choices of the relation among the indices.

## 2. A transition without coalescence

Assume now (1). For the box above write
$$
  F_y(b,\mathbf j)=\mathbb E_{\mathbf w}
       \prod_i g_{y,i}(b+\log_2 L_i(\mathbf w)+j_i\alpha),
         \qquad 0\le b<1,\quad \mathbf j\in\mathbb Z^m .
$$
As $y\to\infty$ we suppose $y\asymp x$, and $|j_i|\le C\sqrt y$ for any fixed $C$. Set $\theta=1/100$, $v=\lfloor\theta y\rfloor$, $T_*=\lfloor v/d\rfloor$. Uniformly over $b,\mathbf j$ we claim
$$
   F_y(b,\mathbf j)=
        \mathbb E F_{y-v}\left(b',\mathbf j+
                  \lfloor\sqrt y\,\mathbf Z\rfloor\right)+o(1),
 \quad b'=\{b+\alpha\lceil T_*/2+y^{.45}\rceil\},                    \tag{3}
$$
where the $Z_i$ are independent centered normals of variance $\theta/(4d^3)$. Compare RP (5). All floors of vectors are componentwise. We retain $b'$ since the distribution on the box need not be invariant under a common angular shift.

For the calculation one can add a common integer to all $j_i$ and adjust $b$ modulo one, undoing these changes on both sides. Take $j_i$ sufficiently positive, still $O(\sqrt y)$, so that the following $p_i$ are nonnegative. Put
$$
 \mathbf u=2^{y+b}\mathbf w,\qquad
 p_i=l_i+\lfloor b+\log_2 L_i(\mathbf w)+j_i\alpha\rfloor,\qquad
 \beta_i=3^{j_i} 2^{-p_i} A_i .
$$
On each piece cut out by the floors, the inputs are $\lfloor\beta_i(\mathbf u)\rfloor$. The $\beta_i$ are real linear forms with maximal absolute coefficient bounded above and below by positive constants. There are $O(1)$ pieces bounded by finitely many hyperplanes, since each floor has bounded variation on the box. We may partition within each piece into full cubes of side $2^{\lceil y/2\rceil}$ in the variable $\mathbf u$, with negligible total remainder by the hyperplane boundary bound. Use a grid with integer vertices.

As in RP §2 use one or two independent uniform shifts $\mathbf z,\mathbf z'$ on $[0,H]^r$ with $H=2^{v-(\log y)^2}$. For each copy the same vector shift is used at all indices. In the first copy put $n_i=\lfloor \beta_i(\mathbf u+\mathbf z)\rfloor$.
Use a uniform full cube, revealing shifts and fractional parts first and then revealing integer bits in parallel from low to high. At common time $l\ge p_i$, with $t_i=l-p_i$ and $q_i(t_i)$ odd inputs on the path from $n_i$, put
$$
          Q_i(l)=j_i+q_i(t_i),\qquad X_i(l)=T^{t_i}(n_i).
$$
On the remaining bits $X_i(l)$ is affine with integer row $3^{Q_i(l)} A_i$. Thus the active parity signs are conditionally fair. Their pair products are predictable if the two coefficient rows agree modulo two, and otherwise have conditional mean zero. It suffices for the joint Gaussian limit that every off-diagonal sum of predictable products through $T_*$ is $o_{\Pr}(y)$. We may omit times $l\le p_*=\max_i p_i=O(\sqrt y)$.

For different copies use RP §2.2 without change. At fixed $\mathbf u$ the two inputs are independent, each with support in $O(H)$ consecutive integers and atom bounds $O(1/H)$ by projecting the shift cube onto the corresponding form. This gives the same two-word bound at depth crossings as in that proof. The individual binomial concentration on the full cubes follows from the fresh bits just described.

## 3. Within-copy pairs

For two nonproportional rows, use a nonzero two-by-two minor $D'$ of the integer coefficient matrix $A_i,A_j$. Its binary valuation $w$ is $o(\sqrt y)$. Both initial low-bit strings of lengths $T_*-p_i,T_*-p_j$ have joint law bounded by $2^{2w}$ times the product of uniforms. Indeed before removing respectively $p_i,p_j$ low digits, these rows applied to the initial integer vector modulo $2^{T_*}$, after odd multiplications and fixed translations, have image index at most $2^{2w}$. This follows by applying the adjugate of the minor. Removing the low bits keeps this domination, and so does changing the two strings to parity words.
Under independent fair strings the aligned sign-product sum exceeds any fixed positive multiple of $y$ in absolute value with probability exponentially small in $y$. This proves the desired estimate including the index cost.

For proportional rows write $A_i=a A$, $A_j=b_1 A$ for a primitive integer row $A$ and odd positive $a,b_1$. Their ratio is not a power of three by (1). The signed gap $G=Q_j-Q_i$ is a martingale with steps $0,\pm1$. An aligned step is a hold at the current level if the parities agree (the product is then $1$), and otherwise is a fair move of one unit, its direction determined by the next fair bit. We first show that for every $\varepsilon>0$
$$
   \mathbb E\,\#\{p_*\le l<T_*: |G(l)|\le\varepsilon\sqrt y\}
                         \ll \varepsilon y+o(y).                  \tag{4}
$$
At any level $k$ put
$$
           w(k)=\nu_2(b_1 3^{k_+}-a3^{(-k)_+}),
             \qquad k_+=\max(k,0).
$$
This is finite even at zero. Given a visit to $k$, the conditional expected length of its uninterrupted stay through the moving step, clipped at the horizon, is at most $w(k)+2$. Indeed, equal parities through $s$ consecutive steps are equivalent to equal starting residues modulo $2^s$. By the affine formulas the slope of the difference has binary valuation $w(k)$ on the fresh integer vector. Thus the probability is bounded by $\min(1,2^{w(k)-s})$. For any fixed level $k$, the expected number of actual moves made from $k$ is $O(\sqrt y)$. The conditional drift of $|G-k|$ equals one at a moving step from $k$ and zero otherwise, and the total expected increase is bounded by $\mathbb E|G(T_*)-G(p_*)|\le\sqrt{T_*}$.
The number of visits counting contiguous stays is at most one more than this move count. Also
$$
     \sum_{|k|\le R} (w(k)+2)
              \ll 1+R+\log(2+a+b_1).
$$
For each $s\ge3$ the levels with $w(k)\ge s$ belong to one residue class modulo $2^{s-2}$, since the order of three modulo $2^s$ is $2^{s-2}$ by repeated squaring. The maximum valuation is $O(1+R+\log(2+a+b_1))$ by the ordinary size of the nonzero differences. Summing the geometric counts with their endpoint errors proves the bound. Applying the estimate for a stay at each entrance time now gives (4).

Away from this band use the lattice estimate of RP §2.1. We detail the effect of $a,b_1$, which need not be bounded. With probability $1-o(1)$ all ordinary slope factors and affine intercepts through the horizon are bounded by $y^{10}$ and all gaps are $O(\sqrt y\log y)$, by the same marginal estimates as in RP. Omit $l\le y^{2/3}$. At a block start with $G=k\ge\varepsilon\sqrt y/2$ (exchanging paths for negative gaps), write
$$
          c=aX_j(l)-b_1 3^k X_i(l)
              =a F_j-b_1 3^k F_i+O(a y^{10}),
$$
where $F_i,F_j$ are the two affine intercepts. The error bound follows because the unrounded input forms are exactly proportional with ratio bounded above and below, so $b_1 3^k$ times the first slope is $O(a)$ times the second. Thus at fixed counts $c$ lies in a range $O((a+b_1)3^k y^{10})$, and prescribing it confines $F_i$ to an interval of length $O((a/b_1)3^{-k} y^{10})$.
Take block length $s=\lfloor\min(\varepsilon,1)\sqrt y/10\rfloor$. We have $2^s\le3^k\le 2^{t_i}$ for large $y$. At fixed count the intercepts $F_i$ are distinct on a mesh $2^{-t_i}$, with word weights $2^{-t_i}$. Hence the probability of any prescribed $c\bmod 2^s$ together with those counts and current good bounds is at most
$$
                 y^{O(1)}(1+a+b_1)^2 2^{-s}.
$$
The first current state on its fresh bits is uniform modulo $2^s$. Prescribing both next parity words fixes its residue and the residue of $c$, so costs at most $\exp(o(s))2^{-2s}$ after summing possible counts. Hoeffding therefore shows that, outside probability $o(1)$, for every block of a deterministic consecutive partition whose start satisfies the gap condition, the aligned sign-product sum is bounded in absolute value by any fixed positive multiple of $s$. We use only the current good bounds when applying the word estimate. Blocks starting at smaller gaps stay within $|G|\le\varepsilon\sqrt y$ since increments are bounded by one. Their total contribution divided by $y$ goes to zero in probability as $y\to\infty$ and then $\varepsilon\downarrow0$, by (4). This proves the required bracket estimate for proportional rows.

## 4. Iterating the comparison

All bracket estimates above are uniform in the choice of piece and full cube. The martingale characteristic-function calculation in RP §3 now gives independent normal limits, including across the two copies. No drivers are removed. In detail, for a fixed linear combination of the normalized signs after $p_*$, the total predictable variance converges in probability to the sum of its diagonal terms. The steps are $O(y^{-1/2})$, so the expectation of the exponential of $i$ times the sum plus half its predictable variance differs from one by $O(y^{-1/2})$ by conditional Taylor expansion and telescoping.
The initial and final fragments of length $O(\sqrt y)$ needed to give each path exactly $T_*$ steps have centered counts $o_{\Pr}(\sqrt y)$. Thus the vector with entries
$$
                  (q_i(T_*)-T_*/2)/(d\sqrt y)
$$
has the asserted limiting law $\mathbf Z$, with independent copies. Consequently the empirical box estimate RP (6) holds for this vector, averaging over $\mathbf z$ at fixed $\mathbf u$ and then in mean square over the full cube. This follows by expanding the square and using the two-copy limit.

Here are the details of passing to (3), to specify the use of the angular comparison in several dimensions. On a piece the one-dimensional real argument of each floor has density bounded by $O(2^{-y})$ on its octave, in the unnormalized measure of that piece, by linear projection. The same is true summing over the bounded number of pieces. Thus the marginal count and pair comparison bounds of RP §4 hold. Partition a large bounded rectangle in the centered-count coordinates above into boxes of side at most $\Delta$. At the upper coordinate endpoint $b_i^*$ choose
$$
            k_i=j_i+\lceil T_*/2+\sqrt y\, b_i^*+y^{.45}\rceil .
$$
Up to probability $O(\Delta)+o(1)$ summed over boxes, the $i$th label on that box equals
$$
             g_{y-v,i}(b+\log_2 L_i(\mathbf w)+k_i\alpha).
$$
Indeed apply RP (7) at the first crossing of depth $v$. If $q$ is the actual count there, then $0\le k_i-j_i-q\le\Delta\sqrt y+O(y^{.45})$ off a marginal $o(1)$ error. The comparison with the rounded linear state at count $q$ uses an offset $O(y)$, and one compares through the **entire** subsequent count range term by term as in RP §4, each costing $O(y^{-1/2})$ on the remaining binary period. This is a comparison in the marginal real input, before restricting by which box was selected.
Average each resulting integral over translations by $\mathbf z$. Piece boundaries cost $O(H2^{-y})$ by the hyperplane estimate. Restoring the lower labels to unshifted arguments costs $O(H2^{-v})$ for each fixed box, by the same bound on neighborhoods of the $O(2^{y-v})$ hyperplane jumps of each such label. The empirical box comparison then removes the count test in favor of its normal probability by Cauchy–Schwarz over the full cubes. Finally RP (4) under the bounded angular densities permits moving the indices by $\Delta\sqrt y+O(1)$ at cost $O(\Delta)+o(1)$. In particular we can round the common increment and centered normal increments separately and replace each box endpoint by the sampled normal. Send $y$ to infinity, then $\Delta$ to zero and the rectangle to the whole space. This proves (3).

Start at $y=x,b=0,\mathbf j=0$. Iterate (3) a fixed $s$ times, truncating the rescaled normal coordinates to large compact sets to use the uniform estimates. Write $x_s$ for the height left, so $x_s/x\to(1-\theta)^s$. Each common translation is deterministic, and the independent normal increments add. Rounding costs $O(s/\sqrt{x_s})$ by RP (4). Up to an error tending to zero the resulting expression is
$$
 \mathbb E_{\mathbf w,\mathbf U}
       \prod_i g_{x_s,i}
            (b_s+\log_2 L_i(\mathbf w)+\alpha\lfloor\sqrt x U_i\rfloor)
$$
with independent normal $U_i$ of variance $(1-(1-\theta)^s)/(4d^3)$. The bounded errors from taking floors of the deterministic heights affect the normal variances by $o(1)$ and have vanishing total variation cost.

For each factor one may insert $J=\lfloor\varepsilon\sqrt x\rfloor$ consecutive angular shifts at cost $O(\varepsilon)$ after integration over its independent normal variable, by translation of its density. The bound is uniform for $s\ge1$. By RP (3) the rotation average tends in $L^2$ to its mean in the successive limits $x\to\infty$, $s\to\infty$,
since $J/\sqrt{x_s}$ becomes arbitrarily large. The bounded density of each $\log_2 L_i(\mathbf w)$ modulo one transfers this to a mean absolute error tending to zero for each factor, uniformly under the other translations of that factor. Telescope the bounded product after integrating in the independent normals. Its limit is $\prod_i h(f_i)$ by the octave means. Sending $\varepsilon$ to zero proves (2).

## 5. Consequences

### Additive uniformity

Let $F(n)=f(n)-h(f)$ for one bounded real or complex label. For fixed $d_0\ge1$ the interval Gowers norm $\|F\|_{U^{d_0}[N]}$ tends to zero. Here the $2^{d_0}$th power is normalized by the number of cubes with all vertices in $[1,N]$. Apply (2) on the polytope
$$
     0<t_0+\omega\cdot\mathbf t\le1
                  \qquad(\omega\in\{0,1\}^{d_0})
$$
to these forms with labels alternating between $F$ and $\bar F$. They are pairwise nonproportional. In particular any fixed-degree polynomial phase has asymptotically zero correlation with $F$, uniformly over its coefficients, by iterated Cauchy–Schwarz. For clarity one can extend $F$ by zero on a cyclic group of order $L>4(d_0+1)N$ and $L\asymp_{d_0} N$. Any cube in the support then unwraps to a genuine integer cube by taking the initial vertex and differences to adjacent vertices in their integer representatives. Its polynomial phase cancels in order $d_0$ if the degree is less than $d_0$. The absolute group mean is bounded by the group Gowers norm by repeated Cauchy–Schwarz, and normalization changes the bounds by only constant factors.

### Multiplicative orthogonality

For $|g|\le1$ multiplicative,
$$
               \sup_g \left|\frac1X\sum_{n\le X} F(n)g(n)\right|
                              \longrightarrow 0.                \tag{5}
$$
This is the Kátai criterion. We give the short calculation. Take a fixed finite set $\mathcal P$ of primes exceeding three, write $L=\sum_{p\in\mathcal P}1/p$, and normalize $|F|\le1$. By the second moment of $\sum_{p\in\mathcal P}\mathbf1_{p\mid n}$, replacing $L$ by this sum in the average multiplied by $L$ costs at most $\sqrt L+o(1)$. Writing $n=pm$ and replacing $g(pm)$ by $g(p)g(m)$ costs at most $2\sum_p p^{-2}$. Now by Cauchy–Schwarz the squared absolute value of the resulting quantity is bounded by
$$
          \frac1X\sum_{m\le X}
                \left|\sum_{p\in\mathcal P,\ p m\le X}
                        g(p)F(pm)\right|^2\le L+o(1).
$$
Indeed the off-diagonal terms go to zero by (2), and there are only finitely many of them. Divide by $L$ and use divergence of the prime reciprocal sum. This proves (5). The same argument works with $F(n)$ replaced by a bounded product of centered labels at a fixed nonempty list of arguments $a_i n+b_i$ whose positive integer slopes satisfy (1), taking primes larger than all the slopes as well. This permits the offsets of (2).

### Density of witnesses

For example, suppose that the label of reaching one has density $h\in(0,1)$. Given any fixed finite list of distinct positive multipliers prime to six and a chosen pattern of successes and failures, the proportion of $n\le X$ realizing that pattern tends to $h^s(1-h)^t$, where $s,t$ are the respective counts.
This persists if the list varies with $X$ subject to a fixed cardinality and largest multiplier $\exp(o(\sqrt{\log X}))$. For lists of growing cardinality $m$ in the same size range the fraction of successes converges to $h$ in mean square by the uniform one- and two-form estimates, and so does the fraction among any sublist of growing cardinality. The same statements hold for arbitrary invariant indicator labels. In particular an invariant indicator with density strictly between zero and one cannot have a persistent centered correlation under even one fixed dilation by a prime exceeding three. To state the consequence for Collatz itself, **a density of disagreement zero** between the label of reaching one at $n$ and at $5n$, even along a single unbounded sequence of endpoints, would imply Collatz. The limiting disagreement equals $2h(1-h)$, and a counterexample would force $0<h<1$ by the positive-basin result cited in [Supercritical windows](CollatzSupercritical.md). We have not established that vanishing.
