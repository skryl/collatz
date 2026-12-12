# The size of a sampled endpoint atom in a nearly full Collatz window

Let $F_b$ be the shortcut Collatz map for $b=0$ and the ordinary one for $b=1$. Write
$$
 \rho=\log_2 3,\quad d=1-\rho/2,\quad v_b=(1+b/2)/d,\quad
 \sigma_0=1/(2d^{3/2}).
$$
Take independent uniform integers $n\in[1,X]$ and $u\in[0,D)$, with $1\le D\le X$. Use
$$
 x=\log_2 X,\qquad y=\log_2(X/D),\qquad Z=F_b^m(n+u),\qquad
 \pi_n(z)=D^{-1}\#\{0\le i<D:F_b^m(n+i)=z\}.
$$
Take $X\to\infty$ and $(m-v_bx)/\sqrt x\to+\infty$, allowing any later times. A start escapes if its orbit is nonperiodic, equivalently tends to infinity. Let $q$ be their natural density and $\mathcal E$ the event of escape of $n+u$. This event is determined also by $Z$.

**Theorem 1.** Suppose $y\to\infty$ and $y=o(x)$, with no lower growth rate on $y$. Put
$$
              A_X=\sqrt{x/y}\,\pi_n(Z).
$$
Let $G$ be a standard normal and let $L$ be independent with density
$$
                   \frac{s^2}{2\sqrt\pi}\exp(-s^2/4),\qquad s>0 .
$$
Write $\phi$ for the standard normal density. On the compact space $[0,+\infty]$,
$$
          A_X\ \Longrightarrow\
         q\,\mathcal L(\phi(G)L)+(1-q)\,\delta_{+\infty}.             \tag{1}
$$
More precisely the first summand comes from $\mathcal E$ and the second from its complement. In particular
$$
        \mathbb E\frac{1}{1+A_X}\ \longrightarrow\
                   q\,\mathbb E\frac{1}{1+\phi(G)L}.
$$
This statistic uses the observed histograms alone, with no testing of periodicity and no global frequencies. Its convergence to zero is equivalent to eventual periodicity of every positive start, since every nonempty component has positive density. This vanishing remains open.

The mean of $\phi(G)L$ is $2/\pi$. Thus
$$
 \lim_{H\to\infty}\lim_{X\to\infty}
     \mathbb E[\min(A_X,H)\mathbf1_{\mathcal E}]
                  =2q/\pi.                                        \tag{2}
$$
In particular the lower limit without truncation is at least $2q/\pi$. The order of the limits in (2) matters for the proof. The [synchronous profile](CollatzSynchronous.md), abbreviated SP, gives an absolute $o(1)$ approximation to the collision probability. Here the scale $\sqrt{y/x}$ itself tends to zero.

**Theorem 2.** Uniformly over all $1\le D\le X$, putting $p(z)=\Pr(Z=z)$, one has
$$
 \begin{aligned}
   -\log \pi_n(Z)&=\tfrac12\mathbf1_{\mathcal E}
                      \log\big((1+x)/(1+y)\big)+O_{\Pr}(1),\\
    \log\frac{\pi_n(Z)}{p(Z)}
             &=\tfrac12\mathbf1_{\mathcal E}\log(1+y)+O_{\Pr}(1).
 \end{aligned} \tag{3}
$$
All unmarked logarithms are natural. These are assertions of tight errors in probability.

## 1. Reading a sampled mass after a change of law

For each component $C$ choose a reference odd point $z_C$, on the cycle if present. If the component is periodic, the $b$-phase of a start is its first visit time to $z_C$ modulo the period in $F_b$. Otherwise set the phase to $i-j$ whenever $F_b^i(n)=F_b^j(z_C)$, which is independent of the choice. Denote the pair of component and phase by $H(n)$. If $Q_k(w)$ counts odd departures in the first $k$ shortcuts, then
$$
                H(w)=(k+bQ_k(w))+H(T^k w),                         \tag{4}
$$
where addition affects only the phase. This holds because the reference point is odd.

One may replace the endpoint histogram by that of $H(n+u)$ when studying sampled masses. The approximation can have arbitrarily small total error in average over anchors by choosing the references. Indeed choose any large fixed $B$ and in each component meeting $[1,B]$ take an odd reference visited from all the finitely many such states. Use a cycle point if possible. By [uniform passage](CollatzUniformPassage.md) and the [fixed-target clock theorem](CollatzDensityClocks.md) all but probability $O(B^{-.050044})+o(1)$ have visited their reference by $m$. The same bounds hold for our marginal through $2X$, of point masses at most $1/X$. On these good inputs endpoint and component-phase label determine each other, by (4) or deterministic continuation after the visit. The matching is injective on the encountered good labels, including on escaping components.

Here and below changes of this type are justified as follows. For each anchor match portions of the atoms of two distributions $\pi,\pi'$ injectively, preserving any marks being tested. If the unmatched mass on each side averages at most $\delta$, a sample from either distribution can be coupled to the other with matching probability at least $1-\delta$. The sum of absolute mass discrepancies on matched pairs averages at most $2\delta$. Hence for any $\epsilon>0$ the sampled masses agree within ratio $1\pm\epsilon$ except on probability at most $\delta+2\delta/\epsilon$. The observation holds for a refined anchor as well, for example after adding a uniform fractional part independent of the original window sample. This permits any common positive rescaling of the two masses, even if it diverges. For bounded continuous tests on $[0,\infty]$ multiplicative changes near one have uniformly small effect by compactness.

## 2. The reduced angular sample

Suppose $a=\log_2D\to\infty$ and $y\to\infty$. It suffices to work on an anchor octave $[X,2X)$. Dyadic subdivision gives the prefix assertions, changing $x,y$ by bounded constants on each fixed octave. Put
$$
 R=\lfloor\min(a,y)^{1/4}\rfloor,\quad v=a-3R,\quad v_0=\lfloor v\rfloor,
 \quad Y=x-v_0\sim y .
$$
Represent $n=\lfloor2^{x+s}\rfloor$ with $s\in[0,1)$ of density $(\log2)2^s$. Use an independent fair stream with odd counts $P_j$ and first strict crossing
$$
           J=\min\{j:j-\rho P_j>v\},\qquad Q=P_J,
           \qquad w_q=\Pr(Q=q).
$$
The conditional distribution given $s$ of $H(n+u)$ is within $o(1)$ in **mean total variation** of the law given $s$ of
$$
     M_Q(s),\qquad
     M_q(s)=v_0+p_q(s)+bq+H(z_{Y,q}),\quad
     p_q(s)=\lfloor s+\rho q\rfloor,\quad
     z_{Y,q}=\lfloor2^{Y+\{s+\rho q\}}\rfloor .                     \tag{5}
$$
Here and later $q$ in subscripts or as a summation index denotes a count, separate from the density $q$ of the theorem.

This is SP §4 with three details. First the joint **count and endpoint** comparison (3) of [the parity window theorem](CollatzParityWindows.md) with $K=\lceil20x\rceil$ transfers the entire phase law by (4), adding $J+bQ$ on the reduced side. The cap on $J$ can be dropped at negligible cost. Second $R\to\infty$ suffices for that comparison. On passing to $z_{Y,Q}$ the two inputs after harmless initial doublings differ by $O(2^{3R})$, and the same balanced pair comparison on $\lfloor Y/2\rfloor$ bits costs $O(\sqrt{R/Y})=o(1)$ in coupling probability. Initial doublings add only elapsed shortcut time. Third all these are probability comparisons, so the conclusion is in total variation even for infinitely many phases. The same calculation between adjacent indices gives
$$
                     \Pr_s(M_j\ne M_{j+1})\ll Y^{-1/2}              \tag{6}
$$
uniformly in $j$ by the following argument. Spend $p_{j+1}-p_j$ shortcut steps at the first input, then use the odd-stride balanced merger as in SP §§3 and 9.

## 3. What the count law sees on a shorter interval

With $g_j=(j-v/(2d))/(\sigma_0\sqrt v)$, we have $g_Q\Rightarrow G$ as in SP (9). For $j$ with $g_j$ in any fixed compact interval and any $h\to\infty$ with $h=o(\sqrt v)$,
$$
 \frac{\sigma_0\sqrt v}{h}\sum_{j+Ah\le l< j+Bh} w_l
                   =(B-A)\phi(g_j)+o(1)\qquad(A<B\text{ fixed}).    \tag{7}
$$
The error is uniform over the indicated centers.

Indeed $J=t_j=\lfloor v+\rho j\rfloor+1$ on $Q=j$. Conditional on $P_{t_j}=j$, the crossing is first there exactly when every nonempty partial sum of the **reversed** increments $1-\rho\,\Delta P$ is at least $r_j=t_j-v-\rho j\in(0,1]$. In the central range $j/t_j\to1/2$. For fixed $N$ the first $N$ reversed bits have law tending uniformly to $N$ independent fair bits by sampling without replacement. For any longer partial sum of length $k>N$, the probability it is below 1 is $O(e^{-c k})$ for large $N$ by Hoeffding's bound for sampling without replacement, since the mean increment tends to $d>0$. The same estimate holds for the independent walk. Thus the conditional crossing probability is
$$
      F(r_j)+o(1),\qquad
      F(r)=\Pr\{\inf_{k\ge1}(k-\rho P_k)\ge r\}.
$$
The binomial local limit then gives
$$
       w_j=\frac{\phi(g_j)}{d\sigma_0\sqrt v}F(r_j)+o(v^{-1/2}).
$$
Indeed $j-t_j/2=d(j-v/(2d))+O(1)$ and $\sqrt{t_j}/2\sim d\sigma_0\sqrt v$. The function $F$ on $[0,1]$ is monotone. Irrational rotation gives its integral as the uniform limit of consecutive means of $F(r_j)$, independently of the starting phase. Summing on a fixed central Gaussian interval, subdividing to freeze $\phi$ and comparing with $g_Q\Rightarrow G$ shows $\int_0^1F=d$. The same averaging on the shorter intervals now proves (7).

## 4. A cluster around a sampled count

For $Y\to\infty$ and arbitrary center $j$, observe the angular sample (5) at indices
$$
          j+l_i,\qquad l_i/(\sigma_0\sqrt Y)\to t_i,
$$
with any fixed number of indices including $l_0=0$. Conditional on escape at the center in the sense of retaining its indicator, the pattern of equalities to the central label has the following limiting law with total mass $q$. Start coalescing standard Brownian motions from the $t_i$ and run to time one. Each particle agrees with the center exactly when it has merged with it. The assertion is uniform in the center and in indices on compact scaled sets in the sequential sense.

To prove this remove the common index $j$, which translates the angular density and adds the same phase to all positions. Apply the **angular** first-landing argument of SP §§3, 8–10, so the motions now start at the prescribed scaled positions and coalesce from time zero. This uses only the angular descents there, omitting the initial reduction from offsets. In detail, at the finitely many indices retain the first landing site in $[1,B]$, the exact equality partition of the landing triples after restoring $p_{l_i}$ and $l_i$, and the centered $b$-clock times after restoration in units $(\rho+b)\sigma_0\sqrt Y$. The same finite-list mask comparison as in SP §10, with the exact charges in SP §9, gives independent landing sites at distinct time-one positions. Restored centered clocks converge to these positions. Coalesced particles have identical restored triples except on vanishing error when the landings are finite. All translated densities have the required uniform bounds.

On a finite landing at $z$ in an escaping component the phase is the restored $b$-time plus the fixed integer phase of $z$, up to the common shift. Hence identical triples agree and distinct terminal positions cannot give equal phases in the limit, even for different landing sites, since the phase shifts for $z\le B$ take finitely many values. The central particle has an escaping finite landing with limiting probability within $\delta_B$ of $q$, independently of the Brownian positions, where $\delta_B$ is the avoidance probability in SP (16). Let $B\to\infty$. This proves the assertion including repeated limiting positions, also obtainable from (6).

Suppose now $y=o(x)$ as in Theorem 1. For $H>0$ fixed put
$$
      A_{X,H}(j,s)=\sqrt{x/y}
          \sum_{|l-j|\le H\sigma_0\sqrt Y}w_l\,\mathbf1_{M_l(s)=M_j(s)} .
$$
For $g_j$ on a fixed compact set these quantities are uniformly bounded by (7). When $g_j\to g$, the law under $s$ retaining the central escape indicator tends to $q$ times the law of
$$
               \phi(g)\big(\min(L_-,H)+\min(L_+,H)\big),           \tag{8}
$$
where the nonnegative pair $L_-,L_+$ has joint survival function
$$
      \Pr(L_->u,L_+>v)=\operatorname{erfc}((u+v)/2),
                        \qquad u,v\ge0 .
$$
Indeed expand any fixed power of $A_{X,H}$. The rescaled deterministic weight measure on the offsets $(l-j)/(\sigma_0\sqrt Y)$ tends on $[-H,H]$ to $\phi(g)\,dt$ by (7), since $v\sim x$ and $Y\sim y$. Given a fixed tuple of offsets, the probability of equality to the center and its escape tends to $q$ times the probability of merger of its two extremes including zero. Order preservation and pairwise consistency make this
$$
        q\operatorname{erfc}\left(\frac{
        \max(0,t_1,\ldots,t_k)-\min(0,t_1,\ldots,t_k)}2\right).
$$
The formula is continuous, so the convergence on compact configurations is uniform by subsequences. The resulting moment integrals are exactly the moments of (8) with the indicated mass. The joint survival function defines a probability with mixed density $(u+v)e^{-(u+v)^2/4}/(2\sqrt\pi)$ on the positive quadrant. Polynomial approximation on a compact interval proves the distribution claim. Averaging over $j=Q$ by the normal limit, with an arbitrarily small tail discarded, gives (8) with $g=G$ independent of the lengths.

### Removing the restriction on the offsets

Let $m_j(s)=\sum_l w_l\mathbf1_{M_l=M_j}$ be the full mass. Given any $\epsilon>0$, discard escaping indices if their lower input $z_{Y,j}$ does not land in a sufficiently large fixed $[1,B]$, or if its time in map $F_b$ to that landing differs from $v_b Y$ by more than $C_\epsilon\sqrt Y$. The discarded mass averaged over $s$ is at most $\epsilon$ for all large $Y$. Indeed each rotated angle has bounded density relative to angular measure, and the fixed-target clock theorem gives uniform tightness at finitely many possible landings, with avoidance bounded by a constant times $\delta_B$.

If two remaining escaping indices have equal corrected labels then
$$
         (\rho+b)|j-l|\le 2C_\epsilon\sqrt Y+O_B(1).
$$
This follows from (5) by comparing the two landing times and the finitely many phase shifts at the landing sites. Fix $H$ large enough in terms of $\epsilon$. For a retained center every matching index outside the summation range in $A_{X,H}$ has therefore been discarded. Averaging over the center with law $w_j$, the probability that discarded mass on its label exceeds $\eta\,m_j(s)$ is at most $\epsilon/\eta$, by summing over the labels for each $s$ and then integrating. Thus the truncated and full masses agree within multiplicative error $\eta$ on escaping centers except with probability $\epsilon+\epsilon/\eta$. This proves the unrestricted version of (8) in the successive limits, with $\eta=\sqrt\epsilon$. The sum $L_-+L_+$ has the density stated for $L$.

The approximations of §§1–2 transfer this law to the original sampled endpoint, since $B$ and the finite choice of representatives there may be made arbitrarily large and the answer is independent of them. We use here only finitely many representatives for each fixed error tolerance, and the argument for (5) and each landing test is valid for any fixed choice. On components that have cycles the endpoint is in an arbitrarily large fixed finite set except for an arbitrarily small probability, by the visit-time argument of §1. A sample in a fixed set of $K$ atoms has probability at most $K\delta$ of having conditional mass below $\delta$. Since $\sqrt{x/y}\to\infty$, this part yields the atom at infinity in (1). This proves Theorem 1. Direct integration gives $\mathbb E\phi(G)=1/(2\sqrt\pi)$ and $\mathbb E L=4/\sqrt\pi$.

## 5. Uniform orders for the sampled masses

We record a global estimate. On the escape event,
$$
                      -\log p(Z)=\tfrac12\log(1+x)+O_{\Pr}(1).       \tag{9}
$$
For the upper bound on the logarithm, choose finitely many escaping representatives as in §1. Except for arbitrarily small probability, the endpoint on escape is one of $O_\epsilon(\sqrt x)$ points on their forward paths by the fixed-target clock law. At that many points the probability of sampling mass below $\delta/\sqrt x$ is $O_\epsilon(\delta)$.

For the reverse estimate, the marginal of $n+u$ is bounded by twice the uniform law on $[1,2X]$. We give a direct proof with a probability error. For the uniform sample of length $2X$ apply the one-bit interval reduction as in §2 with width rank $\log_2(2X)$ and **fixed** large $R$, costing $O(R^{-12})$. The real interval can be taken as $[1,2X+1)$. Apart from a negligible cap error, the reduced integer is between 0 and $2^{3R+1}$. Zero has probability $O(2^{-3R})$ and may be discarded. For each remaining reduced integer its phase is fixed, and the restored amount $J+bQ$ is strictly increasing as a function of $Q$. Thus any escaping phase arises from at most $2^{3R+1}$ possible counts. Each count has probability $O(1/\sqrt x)$ by the binomial atom bound at $J=t_j\ge v\asymp x$. The original phase distribution therefore contains a submeasure of complement mass $O(R^{-12})+o(1)$ on which every escaping atom is $O_R(1/\sqrt x)$. This remains true with doubled constants for the dominated marginal by restricting its excess over twice the submeasure. The argument of §1 converts this to the sampled endpoint assertion. Taking $R$ large gives (9). On the complementary event, $-\log p(Z)=O_{\Pr}(1)$ by tightness on periodic points.

For the local histogram, consider any subsequence, passing further so each of $a=\log_2D$ and $y$ is bounded or tends to infinity and $y/x$ converges. With bounded $a$ each sampled mass is at least $1/D$. For bounded $y$, the global lower-information argument using $O_\epsilon(\sqrt x)$ atoms applies to the local sample also. For the other direction note that for every anchor $\pi_n$ is dominated by $(2X/D)$ times the global histogram through $2X$. Therefore the transient atom bound, or the preceding submeasure argument with this fixed bounded factor, gives the required estimate.

With $a,y\to\infty$ and $y=o(x)$, (1) applies on escape with a finite strictly positive limiting scaled mass, and the complementary assertion follows as above. Finally if $y/x$ tends to a positive value and $a\to\infty$, use (5)–(6). Except on arbitrarily small probability $Q$ lies in a range of length $O_\epsilon(\sqrt a)$. Partition it into intervals of lengths at most $\epsilon\sqrt Y$, using $O_\epsilon(1)$ intervals on this subsequence. Replacing every index by the initial index of its interval costs $O(\epsilon)$ in probability by (6), before any conditioning on phases. Thus all but arbitrarily small sampled probability lies on a bounded number of atoms per anchor, giving $-\log\pi_n(Z)=O_{\Pr}(1)$ after the transfer of §1. These cases prove the first assertion of (3), and subtraction from (9) and its periodic counterpart gives the second.

## 6. A universal law on keeping the odd count

Use now the shortcut $T$ at the same late clocks, so $(m-x/d)/\sqrt x\to+\infty$. Put $U=n+u$ and let $\widehat\pi_{n,m}$ be the conditional histogram of the **pair**
$$
              (Z,Q_m(U))=(T^m U,Q_m(U))
$$
given $n$. Write $\pi_n$ for its endpoint marginal as before. Assume only $D=o(X)$, so $y\to\infty$, and pass to a sequence with $\beta_X=(\log_2D)/x\to\beta\in[0,1]$.

**Theorem 3.** With $G,L_-,L_+$ as in (8) and $L=L_-+L_+$, the sampled mass satisfies
$$
     \sqrt{x/y}\ \widehat\pi_{n,m}(Z,Q_m(U))
                         \ \Longrightarrow\ \mathcal A_\beta,      \tag{10}
$$
where
$$
 \mathcal A_\beta=
 \begin{cases}
  1,&\beta=0,\\
  \displaystyle\frac{\Phi(G+\sqrt{(1-\beta)/\beta}\,L_+)
           -\Phi(G-\sqrt{(1-\beta)/\beta}\,L_-)}{\sqrt{1-\beta}},
                   &0<\beta<1,\\
  \phi(G)L,&\beta=1 .
 \end{cases}
$$
There is no unknown component weight in this law. It holds also conditional on membership in any fixed component, or in any fixed union of components of positive density. At $\beta=1$ we obtain the bounded statistic
$$
 \frac{\widehat\pi_{n,m}(Z,Q_m(U))}{\pi_n(Z)}
                    =\mathbf1_{\mathcal E}+o_{\Pr}(1).              \tag{11}
$$
Thus its expectation tends to $q$. It measures agreement of the counts if we resample the offset uniformly among those having the first sampled endpoint.

### A two-coordinate phase

Use, in place of (4), the group of charges
$$
       \mathcal G_C=\mathbb Z^2/\Lambda_C,\qquad
       \Lambda_C=
       \begin{cases}
        \mathbb Z(p_C,r_C),& C\text{ has a cycle},\\
        \{0\},&C\text{ escapes}.
       \end{cases}
$$
Here $p_C$ is the least shortcut period and $r_C$ the odd count in one period. For a meeting $T^i w=T^j z_C$ define
$$
      H^*(w)=(C,\ (i-j,Q_i(w)-Q_j(z_C))\bmod\Lambda_C).
$$
The value is independent of the chosen meeting. This follows by extending to the same future reference point on the cycle, allowing whole laps, or by nonrepetition on an escaping tail. It satisfies (4) with the shift $(k,Q_k(w))$. The pair $(T^m w,Q_m(w))$ determines $H^*(w)$ exactly. Once $w$ has visited $z_C$ by $m$, the converse also holds. Indeed two first-visit costs differing by a multiple of $(p_C,r_C)$ leave the same endpoint, with the count difference canceled by the extra whole laps.

Consequently all the changes of law in §§1–2 work with $H^*$, replacing the shift in (5) by $(v_0+p_j(s),j)$. Write $M_j^*$ for this corrected label. To check the angular cluster argument, use for each cyclic component the real functional
$$
         \mathcal D_C(i,j)=\frac{p_C j-r_C i}{p_C-\rho r_C}
                    \quad\text{on }\mathcal G_C ,
$$
and for each escaping component use $\mathcal D_C(i,j)=j$. The denominator is nonzero by irrationality. These functionals kill the period lattice and send $(\rho,1)$ to 1.

Retain first landings in $[1,B]$ with both restored clocks in the angular proof of §4. On these finite marks the centered corrected **pair** of shortcut time and odd count, divided by $\sigma_0\sqrt Y$, has limit $(\rho,1)$ times the standard Brownian position. This follows by subtracting the two clocks in SP §9. The shift from any landing site to its reference is fixed. Thus distinct positions in the same component cannot give the same corrected pair modulo its lattice in the limit, by $\mathcal D_C$. Equal positions give identical corrected pairs by the exact entrance flags. More generally for a fixed $\Delta\in\mathbb Z^2$ a comparison
$$
                          M_l^*=M_j^*+\Delta                       \tag{12}
$$
on these bounded scaled configurations has probability tending to zero on components with $\Delta\notin\Lambda_C$. Distinct positions are still separated after applying $\mathcal D_C$, and equal positions have exact equality without any nontrivial shift. These assertions apply to arbitrary converging tuples of scaled offsets as in §4. Only finitely many components occur among the landings for each fixed $B$, and then the avoidance cost goes to zero.

### Proof of (10)–(11)

For $\beta=1$, the proof of (8) now gives the terminal cluster law for $H^*$ in place of $H$ on **all** components. The removal of the offset restriction uses both clocks at the lower input. For retained indices each differs from its center by $O_\epsilon(\sqrt Y)$. After applying $\mathcal D_C$, the common center cancels between two matching indices, while their index shifts differ by $j-l+O_B(1)$ in this functional. Thus $|j-l|\le C_{\epsilon,B}\sqrt Y$, including under (12) for fixed $\Delta$ with enlarged constants. The same discarded-mass bound as in §4 proves (10) here.

For $0<\beta<1$, consider any fixed moment of the unscaled sampled probability in the model (5). Expand it by choosing the center and further indices independently with law $w_j$. The standardized indices converge to independent standard normals. Conditional on the limiting center $G$, the limiting offsets in units of $\sigma_0\sqrt Y$ are
$$
                 \sqrt{\beta/(1-\beta)}\,(G_i-G)
$$
with independent standard normals $G_i$. The angular cluster calculation therefore gives the probability that all these offsets belong to $[-L_-,L_+]$. Indeed for deterministic offsets this is exactly the reflection formula for merger of the extremes with zero included. Uniformity on compact tuples justifies averaging the limit. Given $G,L_-,L_+$ the independent probabilities multiply, yielding the moments of the numerator in (10). The mass is bounded by one before rescaling, so the moments suffice. The case $\beta=0$ follows directly by the fair pair bound through $\lfloor x/2\rfloor$ steps, which gives balanced meetings of two offset starts with probability tending to one. For every case the central component can be restricted throughout, multiplying the limiting measure by its natural mass, since the center mark is independent of the Brownian positions. Fixed unions follow by finite exhaustion.

At $\beta=1$ on $\mathcal E$, (1) and (10) give the same finite positive limiting distribution on scaling the numerator and denominator of (11) by $\sqrt{x/y}$. The numerator never exceeds the denominator. In any joint subsequential limit they are equal almost surely by equality of the marginals and this order. This proves the ratio limit on $\mathcal E$ when its mass is positive. On the complement, the denominator stays away from zero in probability by tightness on periodic states, whereas the numerator tends to zero. This proves (11).

## 7. Total variation sees the missing density on every sublinear width

For fixed $\Delta=(l,r)\in\mathbb Z^2$ put
$$
        \widehat\pi'_{n,m}(z,j)=\widehat\pi_{n,m+l}(z,j+r),
                         \qquad j\in\mathbb Z .
$$
Both distributions are on the endpoint and signed count, extended by zero. For **every** $D=o(X)$ at the late shortcut clocks,
$$
   \mathbb E_n d_{\rm TV}(\widehat\pi_{n,m},\widehat\pi'_{n,m})
                           \longrightarrow
           \sum_{C:\ \Delta\notin\Lambda_C} h_C .                  \tag{13}
$$
In particular at $\Delta=(2,1)$ the right side equals $1-h$ for the density $h$ of the component of 1. This extends the usable range of the unscaled two-step discrepancy beyond fixed power widths by observing also the odd count. No estimate proving its vanishing is asserted.

To see (13), if $\Delta\in\Lambda_C$, every start in $C$ whose two observed times are both on the cycle gives the same endpoint and adjusted count. This accounts for the full mass of such components up to vanishing error by §1, by finite exhaustion. On the other components equality of adjusted observations from two starts would imply that their $H^*$ labels differ by $\Delta$. Indeed the first observation gives $(m,j)+H^*(z)$ and the shifted observation gives $(m+l,j+r)+H^*(z)$. Thus it suffices to bound the overlap on these components between the $H^*$ histogram and its translate by $\Delta$. Overlap is the sum of smaller masses, so errors of small total variation in (5) are harmless.

If $\beta_X\to0$ the sampled histogram concentrates on a single label in mean by the fair pair bound. A single atom off the invariant components has zero overlap with its translate. Suppose next $\beta_X\to\beta\in(0,1]$. Write $m_j^*$ for the model mass of the sampled label $M_j^*$ and $m_j^\Delta$ for that of $M_j^*+\Delta$. We average
$$
                \min(1,m_j^\Delta/m_j^*)
$$
on centers $j=Q$ off the invariant components. This is exactly their share of the overlap. For $0<\beta<1$, the scaled indices of two draws are tight and (12) gives $m_Q^\Delta\to0$ in probability on these components. The denominator is bounded away from zero in probability there by (10), since its limiting variable is strictly positive.

For $\beta=1$ discard the atypical indices of §4 with both-clock control as in §6, at averaged cost $\epsilon$. The change in overlap from deleting these atoms, or portions of atoms, is at most $2\epsilon$. For retained centers only retained matching indices in a range $|l-j|\le H\sigma_0\sqrt Y$ need be considered, for a fixed $H=H(\epsilon,\Delta)$. The mass of these shifted matches multiplied by $\sqrt{x/y}$ tends to zero in probability on the indicated components. Indeed with the center restricted to a fixed compact Gaussian range, the expectation is $o(1)$ by the uniform error in (12) and bounded scaled weight of the range by (7). The removed center tail has arbitrarily small probability. For the denominator one can still use the **full** mass $m_j^*$ by deleting discarded mass only on the shifted side and charging discarded centers separately. Thus (10) again proves vanishing of this part of the overlap, after sending $\epsilon$ to zero. This proves (13).
