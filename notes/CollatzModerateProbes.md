# Sparse probes and rare local fractions beyond the critical width

Use [Window profile](CollatzWindowProfile.md), WP, [Critical sets](CollatzCriticalSets.md), CS, and [Syracuse digits](CollatzSyracuseDigits.md), SD. We treat the entire range between critical and power widths. This requires a local moderate-deviation estimate for parity counts. The entropy cost in [Critical probes](CollatzCriticalProbes.md) suggests the right quadratic rate but its proof at fixed entropy loss gives insufficient precision here.

Choose an integer anchor $n$ uniformly on $[1,X]$ or $[X,2X)$, with integer $X\to\infty$. Test $n+i$ for $0\le i<D$. Suppose throughout
$$
 x=\log_2 X,\qquad w=\log_2 D,\qquad
 \sqrt x=o(w),\qquad w=o(x),\qquad \Lambda=x/w.
$$
Thus $\Lambda\to\infty$ can be arbitrarily slow. All unmarked logarithms are natural.

Let $T$ take an even integer to its half and an odd integer $n$ to $(3n+1)/2$. On success, meaning a visit to 1, write $L$ for the first visit time and $P$ for the preceding odd count. Let $h>0$ be the natural density of success. The clocks $aL+bP$ with $(a,b)=(1,0),(0,1),(1,1)$ give shortcut, odd and ordinary counts. Set
$$
 \alpha=\log_2 3,\quad d=1-\alpha/2,\quad \sigma_0=1/(2d^{3/2}),
 \quad c=(a+b/2)/d,\quad \chi=a\alpha+b.
$$
For any of these clocks use a deadline $k$ with
$$
                 (k-cx)/(\chi\sqrt x)\to t\in[-\infty,\infty].
$$
Allow $k=+\infty$ for success at any date. Failure never meets a deadline.

## 1. Results

For $\eta\ge0$ finite let
$$
  I_\eta=[-r_\eta,r_\eta],\qquad
  r_\eta=\sigma_0\sqrt{2\eta\log2},\qquad
  R(z)=\frac{z^2}{2\sigma_0^2\log2}.
$$
Start coalescing Brownian motions of variance rate $\sigma_0^2$ from $I_\eta$. Mark each distinct time-one position successful independently with probability $h$. Let $Q(I_\eta,t)$ be the probability that no successful position is at or below $t$. Equivalently, if $J$ is the number of distinct positions at or below $t$, this is $\mathbb E(1-h)^J$, with $0^0=1$. Use the finite mesh convention of WP, coupling all intervals and thresholds by one flow with one mark per survivor.

**Theorem 1.** Choose $1\le M\le D$ with $(\log_2 M)/\Lambda\to\eta$ finite. Then
$$
  \min_{|S|=M}\Pr\{\text{all }n+i,\ i\in S,\text{ miss the deadline}\}
                       \longrightarrow Q(I_\eta,t).             \tag{1}
$$
The minimum is over deterministic subsets of $\{0,\ldots,D-1\}$, fixed before seeing the anchor. A uniform size-$M$ subset chosen independently of the anchor attains (1) in probability over the draw of the subset. One can choose deterministic subsets giving (1) simultaneously for every clock and threshold. At $\eta=0$ every placement has the same limiting miss probability $1-h\Phi(t/\sigma_0)$, with $\Phi$ the standard normal distribution function.

If $(\log_2 M)/\Lambda\to+\infty$, the optimum and random-subset miss probabilities tend to zero for $t>-\infty$. Thus for eventual success, under $h<1$, the sharp criterion for the optimum miss probability to vanish is
$$
                       \frac{\log M\log D}{\log X}\to\infty .
$$
The same criterion holds unconditionally for any fixed finite $t$.

**Theorem 2.** Let $F_X$ be the fraction of all $D$ starts meeting the deadline. For each $\eta>0$ finite,
$$
                  \Pr\{F_X<2^{-(\eta+o(1))\Lambda}\}
                           \longrightarrow Q(I_\eta,t).         \tag{2}
$$
This holds jointly for finitely many such tests, using the probability of their simultaneous Brownian miss events on the right. Equivalently $-\Lambda^{-1}\log_2 F_X$, with value $+\infty$ at zero, has a joint distributional limit given by
$$
     V(t)=\inf\{R(z):\text{the path from }z
                    \text{ ends at a successful position }\le t\}.
$$
One may take the infimum over rational initial positions, defining an empty infimum as $+\infty$. For $t>-\infty$ the variable is finite almost surely. It has mass $h\Phi(t/\sigma_0)$ at zero.

For example, under $0<h<1$ the fraction at eventual success tends in law to a Bernoulli variable, by (2) together with the single-site mean, or by pair convergence. On the part tending to zero, (2) gives the entire exponential scale of the small fraction. For finite $t$ there is such a part even if $h=1$.

## 2. A count estimate in typical windows

Let $q_j(u)$ be the number of odd inputs in the first $j$ iterates starting at $u$, continuing through any visit to 1. Fix a sufficiently large constant $C$ as specified below and put
$$
 m=\lceil w/d+C\sqrt x\rceil,\qquad
                 Z_i=\frac{q_m(n+i)-m/2}{d\sqrt x}.
$$

We work first with a Haar binary anchor, i.e. its low $m$ bits are uniform. Each single length-$m$ parity word is then uniform by the odd-stride recursion, for any fixed shift. The actual anchors have exponentially small period error since $m=o(x)$.

For any bounded nonempty open interval $B$, with $C>1+\alpha\sup_{z\in B}|z|$,
$$
     \Lambda^{-1}\log_2\!\left(
                  \frac{\#\{0\le i<D: Z_i\in B\}}D\right)
                   \ \longrightarrow\ -\inf_B R
                         \quad\text{in probability}.             \tag{3}
$$
Indeed for $z>0$ Hoeffding gives
$$
        \Pr(|Z_i|\ge z)\le 2\exp(-2d^2z^2x/m)
                    =2^{(-R(z)+o(1))\Lambda}.                    \tag{4}
$$
This proves the upper bound by Markov's inequality. We next prove the lower bound.

### 2.1. Digits with a small tilt

We need a uniform variant of SD. Use independent geometric gaps $e_i$ with $\Pr(e_i=j)=\theta(1-\theta)^{j-1}$ for $j\ge1$ and put
$$
             s_q=\sum_{i=1}^q e_i,\qquad
             P_q=\sum_{i=1}^q3^{i-1}2^{-s_i}.
$$
The $P_q$ here denote rational series, unrelated to the odd clock. For $\theta$ sufficiently close to $1/2$, jointly with $s_q$, one can replace $P_q\bmod3^q$ by matching the first $l$ low trits and making all higher trits uniform independent with total variation error
$$
                        O(l^{-6})\qquad(1\le l\le q),             \tag{5}
$$
uniformly in $q,l,\theta$.

To check this, take $B_{r,j}$ and $\widetilde I_j=B_{j,j}$ as in SD, the mean squared bias at trit $j$ of $P_r$ given $s_r$ and lower trits. The entropy calculation in SD (D) now gives, for fixed $1<c_0<2/\alpha$,
$$
                 \sum_{j\le c_0 r} B_{r,j}
                 \ll \log(2r)+r(\theta-1/2)^2.
$$
In fact the entropy of the gaps in nats is $\mathbb E[s_r]H_2(\theta)\log2$, with $H_2$ binary entropy in bits. This accounts for the additional term. The entropy of $s_r$ is $O(\log(2r))$ by its mean, the lower tail at $\alpha c_0r$ is uniformly exponentially small and $\sqrt3\,\mathbb E2^{-e_1/2}<1$ with uniform slack. This keeps the bound $\mathbb E\sqrt{P_r}\ll1$ and the entropy bound on the remaining quotient unchanged.

SD (E) uses only independence and the triangular digit rule. Thus for fixed small $d'>0$ averaging and monotonicity as there give
$$
     \widetilde I_j\le C_0
       \left(\frac{\log(2j)}j+(\theta-1/2)^2\right)
                              \widetilde I_{\lfloor d'j\rfloor}
$$
for all sufficiently large $j$. By reducing the tilt neighborhood and increasing the initial threshold we make the prefactor at most $(d'/2)^{14}$. Induction gives $\widetilde I_j\ll j^{-14}$. By SD (F) the total variation error is at most the square root of $\sum_{j>l}\widetilde I_j$, giving (5).

### 2.2. Smoothed parity residues

Fix $z\in B$. Put
$$
   K=\Lambda^{1/10},\qquad r=K^2\sqrt w,\qquad
   \theta=\tfrac12+d^2z\sqrt x/w,\qquad
   s=\left\lfloor\frac{w-r}{1-\alpha\theta}\right\rfloor .
$$
Here $\theta\to1/2$, $r=o(\sqrt x)$, $s=w/d+\alpha z\sqrt x+o(\sqrt x)$ and $0<s<m$. Assign to an integer $u$ the weight
$$
 W(u)= 2^s\theta^q(1-\theta)^{s-q},\qquad q=q_s(u).
$$
This is the density on residues modulo $2^s$ obtained by drawing independent parity bits with probability $\theta$ of a one. We claim
$$
             \mathbb E_n\left| D^{-1}\sum_{i<D}W(n+i)-1\right|
                             \longrightarrow0 .                   \tag{6}
$$
The smoothing width is much less than the full binary period.

Draw $u\in[0,2^s)$ with density $W$ relative to uniform residues. On the unit circle add to $u/2^s$ independent uniform noise on $[-D/2^s,0]$. The left side in (6) is twice the total variation distance of this law from uniform, by integrating on the mesh intervals of length $2^{-s}$. We check this distance tends to zero.

Write $Y=T^s u=3^q u/2^s+F$ with real affine intercept $F$. Reading parity bits in reverse shows that the intercept is $P_q$ formed from geometric gaps to successive ones, stopping with $s_q\le s<s_{q+1}$. Take $P_0=s_0=0$. Hence
$$
       \frac{u}{2^s}=\frac{Y-F}{3^q},\qquad
       Y\equiv F\pmod {3^q},\qquad \mathbb E\sqrt F\ll1.
$$
The moment follows by bounding $F$ by the infinite positive series. Outside probability $o(1)$,
$$
 |q-\theta s|\le K\sqrt w,\qquad
 \frac{D3^q}{2^s}=2^{r+O(K\sqrt w+1)}\ge 2^{r/2}.
$$
Thus replacing $u/2^s$ by $Y/3^q$ modulo one costs $o(1)$ in total variation after smoothing, by the ratio of displacement to smoothing length truncated at one.

Use (5) with $l=\lfloor r/(4\alpha)\rfloor$ on all typical $q$, which satisfy $q\ge l$. The law of $(q,Y\bmod3^q)$ on this event can be replaced with error $O(s l^{-6})=o(1)$ by keeping $q$ and the low $l$ digits and drawing the rest uniformly. Indeed, for each potential $q$ apply (5) jointly with $s_q$, append the independent next gap, restrict both measures to $s_q\le s<s_{q+1}$ without dividing by its probability, and sum the errors. The resulting $Y/3^q$ modulo one is conditionally uniform on an equally spaced set of mesh $3^{l-q}$. This mesh divided by $D/2^s$ is at most $2^{-r/4}$, so smoothing gives uniformity in total variation up to $o(1)$. For example one can add one more independent uniform variable on an interval of one mesh, obtaining exact uniformity at a cost bounded by this ratio. This proves (6).

### 2.3. Returning to fair words

Keep only terms in (6) with $|q_s(n+i)-\theta s|\le K\sqrt w$ and $Z_i\in B$. The mean omitted mass is $o(1)$. Indeed for a single shift, weighting by $W$ gives independent tilted bits to date $s$, then independent fair bits to $m$. The first count satisfies the typical bound with probability tending to one, on which
$$
                  q_s-s/2=dz\sqrt x+o(\sqrt x).
$$
The remaining $m-s=O(\sqrt x)$ bits have centered count $o_{\Pr}(\sqrt x)$. On the retained terms,
$$
    \log_2 W=s(1-H_2(\theta))+O(K\sqrt w|\theta-1/2|)
             =(R(z)+o(1))\Lambda
$$
by Taylor expansion and $K=o(\sqrt\Lambda)$. Therefore the fraction with $Z_i\in B$ is at least $2^{-(R(z)+o(1))\Lambda}$ with probability tending to one. Varying $z$ proves (3).

## 3. The conditional record comparison

We detail the extension of WP to the present common elapsed time. Fix any finite upper bound $\eta_*$ for the probe exponents. Choose $C>2+\alpha(r_{\eta_*}+2)$. Consider any fixed finite union of deterministic probe lists each of size at most $2^{(\eta_*+o(1))\Lambda}$. Independently randomized lists are also allowed by conditioning. By (4), with probability tending to one, all $|Z_i|\le r_{\eta_*}+1$ on this union. Thus for every selected start the affine depth at $m$ satisfies
$$
                   m-\alpha q_m(n+i)
                   =dm-\alpha d\sqrt x Z_i\ge w .
$$
We may discard $n\le2^m$ with vanishing cost. All visits to 1 are then strictly after $m$.

### 3.1. The suffix

For a fixed octave $[X,2X)$ reveal the low $m$ bits $v$ of $n$ and write $n=v+2^m U$. Up to end errors the remaining $U$ is uniform on the octave of rank $y=x-m\sim x$. The selected states after $m$ steps are
$$
      w_i=3^{g_i}U+b_i,\qquad
      b_i=3^{g_i}(v+i)2^{-m}+F_i,\qquad g_i=q_m(n+i).
$$
The affine intercepts $F_i$ depend only on the prefix. The $b_i$ are nonnegative integers of size $\exp(O(m))$ even deterministically.

There are at most $O(m^2)$ distinct charged states $(g_i,w_i)$ for the whole union on the good prefixes. Indeed at first crossing of depth $w$, the date $j\le m$ fixes the count since the depth belongs to $[w,w+1)$. The intercept is at most $j/2$ by the record property and the slope times $D$ is at most one. Thus at most $O(j+1)$ integer states can occur at this date of first crossing, and equal charged states at a common date stay equal.

Also all normalized pair offsets on these prefixes may be taken to satisfy
$$
       |3^{g_i-g_j} b_j-b_i|\le \exp(O(\Lambda))
                                    \qquad(g_i\le g_j).          \tag{7}
$$
Indeed the $v$ terms cancel, the offset from $j-i$ is at most one by the depth bound, and each $F_i$ has bounded square-root moment over the fair prefix as in §2.2. Markov's inequality and the list size bound allow us to impose (7) outside probability $o(1)$, uniformly in the fixed lists. In particular the logarithm on the right is $o(\sqrt y)$. It is important to use the normalized differences, since $\log b_i$ separately need not be $O(\sqrt y)$.

### 3.2. Finite lists with a large common charge

For fixed finitely many states conditional on the prefix, the WP marked Brownian comparison applies from locations $Z_i$, with exact record $(L,P)$ on success, $\dagger$ on failure. The recorded scores on success are
$$
             \left(\frac{L-x/d}{\sqrt x},\frac{P-x/(2d)}{\sqrt x}\right)
$$
and converge to $(\alpha u,u)$ for a time-one position $u$. In particular, survivors selected by thresholds below any given deadlines have the WP law. The comparison works for sequences of converging $Z_i$, uniformly on compact ranges by subsequences, and remembers exact ties as in WP Theorem 2.

Here are the details since $g_i$ can be much larger than $\sqrt y$.
Put $j_i=\lfloor g_i/d\rfloor$, $p_i=\lfloor\alpha j_i\rfloor$. Compare $w_i$ with $\tilde z_i=\lfloor3^{j_i}2^{-p_i}U\rfloor$ carrying costs $(p_i,j_i)$. As in WP, after spending $p_i=O(m)$ steps at $w_i$ the expected absolute charge gap is $O(\sqrt m)$ because $g_i+p_i/2-j_i=O(1)$. The normalized offset is at most $\exp(O(m))$ from the affine formula on the two common strides. Spending a further $C'm$ bits with $C'$ sufficiently large contracts the square-root moment of this offset to $O(1)$ and adds at most $O(\sqrt m)$ to the expected absolute charge gap. The [fair pair estimate](CollatzFairPairProof.md) on another $\lfloor y/8\rfloor$ bits now has failure probability $O(\sqrt{m/y})=o(1)$. All comparisons are before any hit of 1 and the period error is exponentially small.

The angular floor comparison of WP §3 costs $o(1)$ as before, using $1\le3^{j_i}2^{-p_i}<2$. In WP (2) subtract the common index $j_0=\lfloor m/(2d)\rfloor$ by rotating the angle by $\alpha j_0$. The law of the angle has density $(\log 2)2^s$ on $0\le s<1$ before rotation. WP §2.1 gives the weighted limit for every fixed integrable density and hence uniformly for its translates by $L^1$ compactness. We have
$$
 \frac{j_i-j_0}{\sqrt y}=Z_i+o(1),\qquad
              \frac{y}{2d}+j_0=\frac{x}{2d}+O(1).
$$
This proves the odd score assertion. WP (6) converts it into the shortcut score since $\log_2(n+i)=x+O(1)$ and the total elapsed time includes the prefix $m$. Exact equality holds on the compared pairs, giving the partition claim.

### 3.3. Growing lists

For each list partition the common bounded range of $Z_i$ into $O(1/\xi)$ cells of width $\xi$ or less and keep the least and greatest charge in each occupied cell. With probability $1-O(\xi^2)-o(1)$ every selected point has the same exact record as some retained point in its cell.

To justify the mesh reduction, repeat CS §3 with up to $O(y^2)$ charged states. Only charge differences and normalized offsets matter, with initial gaps $O(\sqrt y)$ and offsets as in (7). Put $r=\lceil y^{3/4}\rceil$. Contraction gives a bound $y^{40}$ for all offsets between $r$ and $y/3$ except with probability $O(y^{-12})$, by the same square-root moment bound and a union bound. At each of $r,2r,\ldots,8r$ the charge range is $O(\sqrt y)$ outside an even smaller error by binomial concentration. The adjacent-pair estimate there for the number $J_s$ of classes gives
$$
        \mathbb E J_{s+u}\ll
        1+\sqrt{y/u}+\sqrt{(\log y)/u}\ \mathbb E J_s
$$
at these dates $s$ for $r\le u\le y/3-s$. Starting with $J_r=O(y^2)$, take seven increments $u=r$ to give $\mathbb E J_{8r}=O(y^{1/8})$. Thus CS (6) holds from $9r$ on. The proof of CS (7) is unchanged with $9r$ in place of $4r$, including the initial binomial union bound. The estimate within each cell and summation now apply verbatim because $(g_i-g_j)/(d\sqrt y)=(Z_i-Z_j)\sqrt{x/y}$. Merger here gives equal final charged pairs, since all selected states already have common elapsed time $m$ and the comparisons predate the first visit.

Consequently the conditional probability of any simultaneous list misses differs by $o(1)$ from the Brownian probability at the sets of locations $\{Z_i\}$ for those lists. Indeed first use the mesh reduction, then the finite-list result for fixed $\xi$, then let $\xi$ decrease to zero, with the identical Brownian mesh approximation of CS §2. Threshold boundaries have probability zero at any finite selection. The argument also applies to the inclusion of one exact record set in another by WP §7. The resulting probabilities vary continuously under Hausdorff convergence to compact intervals, including singleton intervals. For inclusion, two lists at Hausdorff distance tending to zero have identical record sets with probability tending to one by WP (16) and this same mesh argument. More generally inclusion holds with high probability if every point of the first tends uniformly in distance to the second. These conclusions are uniform over all prefixes satisfying the displayed bounds.

## 4. Optimal placement

Fix a sequence of deterministic lists with $\log_2 M=(\eta+o(1))\Lambda$ for finite $\eta$. By (4), with probability tending to one every location $Z_i$ on the list is arbitrarily close to $I_\eta$. Thus the liminf miss bound in (1) follows from §3 by comparison to a fixed enlargement of $I_\eta$ and continuity as this enlargement shrinks.

For a random uniform size-$M$ subset and $\eta>0$, take any $z$ interior to $I_\eta$ and a small fixed interval about $z$. By (3) the fraction $p$ of all offsets in this interval of locations satisfies $M p\to\infty$ in probability, since $R(z)<\eta$. Conditional on the prefix the chance the random subset misses that interval is at most $\exp(-Mp)$. Apply this to a finite net, then use (4). In Hausdorff distance the location set of the random list converges in probability to $I_\eta$. For $\eta=0$ this already follows from (4) for every fixed list.

Applying §3 proves the upper bound in (1). Moreover the conditional miss probability given the list converges in $L^1$ over lists to the Brownian probability, since the bounded conditional probabilities given both prefix and list converge in probability to this constant. For deterministic sequences $S_X$ choose for instance a minimizer of the expected truncated Hausdorff distance to $I_\eta$ over sets of size $M$, using fair low bits. The same sets work simultaneously for all clocks and deadlines. They satisfy, with $\mathcal R$ denoting sets of exact records including any failure symbol,
$$
    \sup_{|S|\le M}
           \Pr\{\mathcal R(S)\not\subseteq\mathcal R(S_X)\}\to0
$$
by the one-sided inclusion result in §3.

For $\eta=+\infty$, test uniform random subsets of the list of sizes $\lfloor 2^{A\Lambda}\rfloor$ for any fixed $A>0$. These are uniform subsets of the original window for a uniformly drawn list. For $t>-\infty$ the bounds $Q(I_A,t)$ tend to zero as $A$ increases. Indeed arbitrarily many fixed points sufficiently far to the left and sufficiently separated give, with probability arbitrarily near one, that many distinct positions below $t$. Use $h>0$. Conversely each finite $I_\eta$ has finitely many survivors almost surely, so $Q(I_\eta,+\infty)>0$ for $h<1$. At a finite $t$ the leftmost path alone has positive chance to finish above $t$, in which case the entire interval misses. Subsequence extraction proves both criteria.

The simultaneous comparisons hold for $[1,X]$ by decomposing into octaves, first keeping a fixed finite number. All ranks change by $O(1)$ there. The same $m$ and selections work, and the remainder has arbitrarily small relative size.

## 5. Fractions without a power-of-rank loss

The number of charged classes in §3 can exceed $2^\Lambda$ when $\Lambda$ grows slowly. To count the total fraction we avoid paying separately for these classes.

Take a finite family of tests with exponents $\eta_j>0$, thresholds $t_j$ and target fractions $p_j=2^{-(\eta_j+o(1))\Lambda}$. Choose independent random lists for the tests with sizes $\lfloor2^{(\eta_j+\delta)\Lambda}\rfloor$ or instead $\lfloor2^{(\eta_j-\delta)\Lambda}\rfloor$ for small fixed $\delta>0$. Their joint miss probabilities converge to the common Brownian probabilities for the respective intervals by §§3–4. For each anchor let $F_j$ be the actual fraction meeting test $j$.

On $\{F_j<p_j\ \forall j\}$ the smaller lists all miss with conditional probability $1-o(1)$ by the union bound. Outside this event the larger lists all miss with conditional probability $o(1)$ by the exponential sampling bound. These errors are uniform in the anchor. This squeezes the desired probability between the two Brownian limits as $\delta\downarrow0$. Joint continuity follows from the one-list continuity by monotonicity and a union bound. This proves (2).

Finally take a countable dense system of starting points. For $\eta>0$ the event of no marked arrival from an open interval of radius $r_\eta$ has the same probability as for the closed interval by continuity from inside. Continuity from outside similarly handles the possible unattained infimum in $V(t)$. This gives the asserted joint law on the compact extended half-line from its positive finite tail thresholds. Shrinking the interval to a single point gives the claimed mass at zero, and the large-interval argument in §4 excludes infinite values when $t>-\infty$.
