# Nearly full precision for the initial residue after a Collatz descent

Use the shortcut $T$, put $\alpha=\log_2 3,\ d=1-\alpha/2$, and let
$$
 \mathcal L_K(n)=(Q_K(n),T^K n)
$$
where $Q_K$ is the number of odd departures through $K$ steps. The map continues through 1. Logarithms of sizes in this note are to base two.

**Theorem.** Fix a finite set $S$ of odd primes, and fix $0<\beta<\gamma<1$. Write $S$-smooth for positive integers with all prime divisors in $S$. Let $x=\log_2 V$ with $V\to\infty$, $K=\lceil\gamma x/d\rceil$ and an $S$-smooth modulus $M\le V^\beta$. For $n$ uniform on any $V$ consecutive positive integers,
$$
 d_{\rm TV}\left(\mathcal L(n\bmod M,\mathcal L_K(n)),\
          {\rm Unif}(\mathbb Z/M)\otimes\mathcal L(\mathcal L_K(n))\right)
                     =o_{S,\beta,\gamma}(1).                         \tag{1}
$$
The same holds for any $V$ consecutive odd positive integers. The estimate is uniform in $M$ and the start of the interval. The label can be replaced by **all** subsequent states and cumulative counts, since they are determined by it. The two constants can approach any common value below one. The proof uses the $p$-adic Subspace Theorem and gives no effective rate.

This is an average over the prescribed residue, in contrast to the uniform estimates on every progression of [the progression note](CollatzProgressions.md). The route is to compare two starts in the same residue, at first for one bounded label. At each descent the random progression indices provide independent low binary digits even after a previously selected real contraction. A finite list of predicted labels on suitable intervals then upgrades the scalar estimate to total variation independently of the size of the label space.

We use three inputs. The single-step and paired state comparison and the Gaussian calculation use [the fair pair estimate](CollatzFairPairProof.md) and [the rotation profile proof](CollatzRotationProfile.md), §§2–4. The arithmetic separation needed in §2 is the two-coordinate Subspace Theorem argument of [the stride estimate](CollatzStrideBound.md), §3. No previous asymptotic density or limit law for the tested label is needed.

## 1. Real scaling and a fixed partition

Take $u$ uniform on a real interval $I$ of length $V$ with integer left endpoint. Use $n=\lfloor u\rfloor$ in the ordinary case, $n=2\lfloor u\rfloor+1$ in the odd case. Let $a=1$ or $2$, respectively. In the ordinary case start with $(p,t)=(0,0)$, in the odd case $(p,t)=(1,1)$. At such a pair or any later pair define
$$
 \lambda=a3^p2^{-t},\qquad n_{p,t}(u)=\lfloor\lambda u\rfloor,\qquad
 F_{p,t}(u)=\left(p+Q_{K-t}(n_{p,t}(u)),T^{K-t}n_{p,t}(u)\right).
$$
Allow the state 0, with $T0=0$, in auxiliary expressions. At the initial pair $F_{p,t}(u)=\mathcal L_K(n)$ except on probability $o(1)$. Indeed in the odd case $Tn=3\lfloor u\rfloor+2$ differs by at most two from $\lfloor3u\rfloor$. Conditional on the fractional part, the former runs through an odd-stride progression of $V$ terms and the offset is fixed. Apply the fair pair estimate with $\lfloor x/2\rfloor$ steps, or $\lfloor K/2\rfloor$ if this is smaller.

Fix $\beta<c<\gamma$ and let $L=2^{\lfloor cx\rfloor}$. Partition $I$ into intervals $C$ of length $L$, discarding a single incomplete interval at cost $o(1)$. After retaining each $C$, replace its right end by the largest whole multiple of $M$ in length, $L'=M\lfloor L/M\rfloor$. The net effect on the sampling law is $o(1)$. Continue to write $C$ for the shortened intervals. Either sample $u$ in a uniform $C$, or use two samples $u_1,u_2$ in that same $C$. In the latter case, given the left end $A_C$, take
$$
       u_i=A_C+s+M j_i,\quad
       s\sim{\rm Unif}[0,M),\quad
       j_1,j_2\sim{\rm Unif}\{0,\ldots,L'/M-1\}
                                                                    \tag{2}
$$
independently before forming the sums. Integer parts then have the same uniform residue, and conditionally on it the two integer parts are independent uniform on the class. The original label and residue use only the integer parts.

Pick a small constant $\eta>0$ with $c-\eta>\beta$. We will descend in finitely many equal integer depths
$$
     v=\lfloor(c-\eta)x/b\rfloor,\qquad i=0,\ldots,b-1
$$
with a fixed sufficiently large $b$ depending only on $\beta,c,\gamma,\eta$. At step $i$ the parameters of either coordinate satisfy
$$
 p,t\ge0,\qquad t=iv/d+O(\sqrt x+1),\qquad
                  \lambda=2^{-iv+O(1)}.                             \tag{3}
$$
The constants in (3) may depend on the fixed partition of count values introduced below. We use $D=\lfloor v/d\rfloor$ and $J=D+\lceil x^{3/5}\rceil+3$. Choose $b$ sufficiently large that
$$
                   12J<(c-\beta)x,\quad
                   4J<\min(1-c,\eta)x                                      \tag{4}
$$
eventually. All estimates below are for fixed choices of the constants before taking $V\to\infty$.

## 2. Independent binary anchors

Fix the cell, $s$ in (2), the coordinate and the parameters in (3). Write $U=\lambda u_i$. The following uniform assertion is the key to the pair calculation. For any **two** fixed real shifts $z,z'$ the distribution of
$$
            (\lfloor U+z\rfloor,\lfloor U+z'\rfloor)\bmod2^J
$$
is within $o(1)$ in total variation of the corresponding distribution with $U$ replaced by a uniform integer modulo $2^J$ plus an independent fractional part of a suitable law, the same for all shifts. We give the precise two-shift proof, since total variation for the unrounded real variable is not intended.

The progression step for $U/2^J$ is $M3^p/2^{t'+J}$, $t'=t-\log_2 a\ge0$. Its length $H=L'/M$ exceeds $2^{11J}$. If $t'+J\le\log_2 H-J$, take complete periods with error $O(2^{-J})$. The integer and fractional digits are independent and the integer ones are uniform. Otherwise we show interval discrepancy $o(2^{-J})$ on the circle for $U/2^J$. This implies the two-shift assertion by partition into at most $2^{J+1}+2$ intervals on which the pair is constant. Use a uniform real fractional part there.

If $\lambda M\le 2^{-2J}$, the progression is a Riemann sample of mesh at most $2^{-3J}$ over a length $H\lambda M/2^J\gg2^{\eta x+v-J-O(1)}$. Complete turns and at most two ends give discrepancy $O(2^{-3J}+2^J/(L'\lambda))$. By (3)–(4) this is $o(2^{-J})$.

In all other cases, for $1\le h\le2^{2J}$ we have
$$
               \left\|hM3^p/2^{t'+J}\right\|\ge2^{-4J}            \tag{5}
$$
for sufficiently large $V$. A nearest integer of zero gives this directly from $\lambda M>2^{-2J}$. Otherwise set $D_0=M3^p$, $N=t'+J$ and write $q$ for the positive nearest integer. A violation gives the two coordinates $(hD_0,q2^N)$. At infinity use their difference and their second coordinate, and at every prime in $S\cup\{2,3\}$ use the coordinates. The product is at most $2^{1-2J}$, since the archimedean bounds are $2^{N-4J}$ and $2hD_0$, and the finite factors give at most $2^{-N}/D_0$ in total. All heights are $2^{O(x)}$ and $J\gg x$. The Subspace Theorem therefore forces along any infinite sequence a fixed ratio; since that ratio tends to one it must equal one. This is impossible since $D_0$ is odd and $N>2J$ whereas $h\le2^{2J}$. Erdős–Turán through $2^{2J}$ gives interval discrepancy $O(2^{-2J}+J2^{4J}/H)=o(2^{-J})$, as required.

## 3. The empirical count calculation

Use the pair law (2), or the comparison law with two independent $s_i$ in place of $s$. In both use one auxiliary shift
$$
              z\sim{\rm Unif}[0,Z],\qquad Z=2^{(i+1)v-(\log_2 x)^2},
$$
added to both $u_1,u_2$. Here $i$ denotes the current step. On either coordinate $a'=1,2$ denote by $U_{a'}$ its currently rescaled real input as in §2, and by $\lambda_{a'}$ its multiplier. Define
$$
       B_{a'}(z)=
  \frac{Q_D(\lfloor U_{a'}+\lambda_{a'}z\rfloor)-D/2}{d\sqrt x}.
$$
For fixed intervals $I_1,I_2$ one has
$$
 \mathbb E\left|\Pr_z\{B_1(z)\in I_1,\ B_2(z)\in I_2\}
        -\Pr(G\in I_1)\Pr(G\in I_2)\right|^2=o(1),                 \tag{6}
$$
where $G$ is centered normal of variance $(c-\eta)/(4bd^3)$. The expectation is over the original samples including the cell, not the shift. This assertion is uniform over the parameters of §2 for the two coordinates.

For its first moment use §2 for fixed $z,s$ (or $z,s_1,s_2$). The two indices are independent, hence the two words through $D$ steps are asymptotically independent fair words. For the second moment use two independent shifts $z,z'$. By §2 one may replace each $U_{a'}$ by an independent uniform integer modulo $2^J$ plus its chosen independent fractional part, with error $o(1)$ in all probabilities. Do this conditional on the outer cell and $s$ data. The two copies on a **single** coordinate use the same integer and fractional part. Given shifts and fractional parts, reveal the two independent integers in order from their least significant digits. Each of the four centered increments is a fair sign divided by two. Covariances between coordinates are zero conditionally. On a given coordinate the two signs flip together as a fresh integer bit is varied, so their product is determined by the preceding bits.

For clarity, the sum of these products over the $D$ times is $o_{\Pr}(x)$ by the record argument of the rotation profile note, §2.2. Here is the specialization. At fixed integer and fractional part the two shifted starts are independent on intervals of length comparable to $2^{v-(\log_2 x)^2}$ with atom bounds by a constant divided by that length, say $H_0$. At the first crossing of depth $w$ by $l-\alpha Q_l$ the depth belongs to $[w,w+1)$ and the count is determined by the crossing time $l$. The state is the initial value times $2^{\alpha Q_l-l}$ plus an intercept between 0 and $l/2$. For a specified crossing time $l\le D$ the states lie in an interval of length $O(H_0 2^{-w}+D)$. Each has $O((D+1)2^w)$ preimages. Thus, if $w\le\log_2 H_0-b'-1$ and $b'=\lfloor x^{3/4}\rfloor$, the joint probability of that crossing time and any prescribed next $b'$ parities is $O(x2^{-b'})$. Use the same statement at time and depth zero.

Partition the times into blocks of length $b'$, omitting $O(b')$ final times so that each retained starting time $l_0$ has $w=dl_0$ in this range and $l_0+2b'\le D$. In the full experiment the crossings for each member occur within $O(\sqrt x\log x)$ of $l_0$ with probability $1-o(1)$ by single-path concentration. Before conditioning on this event apply the word estimate to each pair of possible crossing times, using independence of the shifts at fixed anchor. On the aligned overlap of the two crossing words with the nominal block, independent uniform words would give independent fair products. The actual probability of any given word pair with prescribed times is at most $O(x^2)$ times the uniform one. Hoeffding and summation over all admissible times and blocks thus bound all overlap sums by $\sqrt{b'}\log x$ except for probability $o(1)$. Lost ends and incomplete blocks cost $o(x)$ in total. This proves the bracket assertion for each coordinate, with no independence needed between these two assertions.

Consequently the four sums divided by $d\sqrt x$ converge jointly to independent copies of $G$. For instance for any fixed linear combination of the normalized increments $Y_l$ let $v_l$ be its conditional variance. Then $\sum v_l$ is bounded and converges in probability to the stated Gaussian variance for that combination. The conditional mean of $\exp(iY_l+v_l/2)$ is $1+O(x^{-3/2})$ by Taylor's formula. Multiplying, taking expectations successively and removing the bounded variance factor gives the Gaussian characteristic function. This proves the second moment and (6).

## 4. A one-step replacement for exact labels

At a single coordinate suppress its index. Before using the auxiliary shift put
$$
         B=(Q_D(\lfloor U\rfloor)-D/2)/(d\sqrt x).
$$
Partition a fixed large bounded interval into finitely many intervals of mesh at most $\Delta>0$. For each bin with upper endpoint $e$ define
$$
 l=\left\lceil D/2+\sqrt x\, e+x^{0.45}\right\rceil,\qquad
 t_l=\lceil v+\alpha l\rceil.
$$
Define an extra bin on the complement by assigning it any one of these choices. Its Gaussian probability can be made arbitrarily small. For all bins together,
$$
             F_{p,t}(u)=F_{p+l,t+t_l}(u)                            \tag{7}
$$
except on probability $O(\Delta)+o(1)$ plus the tail probability, where the bin is determined by $B$. Indeed the marginal real input $U$ can first be considered uniform on the full rescaled interval of length $\lambda V$, at cost $o(1)$ for the discarded portions. The following comparisons concern this full interval.

Stop the parity process of $\lfloor U\rfloor$ at its first crossing of depth $v$, with count $q$ and time $t_q$. The crossing occurs by $D+\lceil x^{3/5}\rceil$, and
$$
               q=D/2+\sqrt x\,B+O_{\Pr}(x^{2/5})
$$
apart from probability $o(1)$, by the same argument as (7) in the rotation profile proof. In detail, the binomial maximal inequality places the crossing within $O(x^{3/5})$ of $D$, and the fluctuation of the centered count in that window is $O_{\Pr}(x^{2/5})$. Substitute in $t_q=v+\alpha q+O(1)$. The requisite bits are fair up to $o(1)$ since $2^J\ll\lambda V$. Thus outside the discarded mass,
$$
                  0\le l-q\le\Delta\sqrt x+3x^{0.45}.
$$

Write $w_j=\lfloor3^j2^{-t_j}U\rfloor$. Given the fractional part of $U$ and the stopped prefix, the actual state at $t_q$ and $w_q$ are on two common progressions of odd stride $3^q$ with fixed difference $O(x)$. This follows from the record intercept bound above. There remain at least $c_1 x$ unused bits and at least $c_1x$ shortcut steps before the requested horizon, for a fixed $c_1>0$ depending only on $c,\gamma$. Indeed $\log_2(\lambda V)-t_q\ge (1-c)x-J-O(1)$ and $K-t-t_q\ge(\gamma-c)x/d-o(x)$. Thus the fair pair estimate gives equal states and counts by the requested horizon except for probability $O(\sqrt{\log x/x})$, using a sufficiently small multiple of $x$ bits. Unused binary suffixes may be treated as uniform up to exponentially small error by the progression length.

To change from $w_j$ to $w_{j+1}$ for $q\le j\le q+\lceil\Delta\sqrt x+3x^{0.45}\rceil$, align their clocks by applying $a'=t_{j+1}-t_j\in\{1,2\}$ extra steps to $w_j$. On revealing the prefix through $t_{j+1}$, this uses a fixed count $b'\le a'$. The two resulting progressions have respective odd strides $3^{j+b'}$ and $3^{j+1}$ and their constants agree up to a bounded offset after multiplying the lower-charge state by $3^{|b'-1|}$. This follows directly from the unrounded arguments and the affine formula. They are compared with the counts $j+b'$ and $j+1$ already charged. The pair estimate costs $O(1/\sqrt x)$ for each such comparison. The available times and digits still have a linear margin, since the extra indices are $O(\sqrt x)$. These comparisons use the stopped prefix without any conditioning on the final count bin. Summing proves (7), with equality in both coordinates of the label.

For the two-sample law of §1 let $f_C,h_C$ be arbitrary functions on labels with absolute values at most one, depending on the cell. We claim that
$$
 \mathbb E[f_C(F_{p_1,t_1}(u_1))h_C(F_{p_2,t_2}(u_2))]
$$
may be replaced by its average with each $(p_a,t_a)$ changed to $(p_a+l_a,t_a+t_{l_a})$, using **independent Gaussian bin probabilities** for the two changes. The error is $O(\Delta)+o(1)$ plus a constant times the discarded tail. The same holds for two independent samples in the same cell. In fact, after (7), fix a pair of bins. Average the integrand over shifts by the same $z$ of §3 in both real arguments. Translation changes the sampling law in total variation by $O((M+Z)/L')=o(1)$, since within a cell the common fractional progression parameter is uniform modulo $M$ and the range of each index translates by at most $1+Z/M$ positions. For the independent law this is just interval translation. Keeping the cell in the test costs no more than this boundary error.

The updated labels can now be frozen at the unshifted arguments with error $o(1)$ for the fixed bin pair. Their new real arguments change by at most $O(2^{-(\log_2 x)^2})$, and the marginal unshifted scale has length tending to infinity. Thus the input floors are unchanged except on a set of probability $o(1)$. Apply (6) and Cauchy–Schwarz to remove the bin condition, keeping the frozen product as a bounded weight. Sum over the finitely many bins. This proves the claim, uniformly over the two test functions. The same proof with a test identically one gives the single-coordinate replacement.

## 5. Scalar tests and a finite list

Iterate the replacement $b$ times. On each of the finitely many branches the parameters satisfy (3), because $l=D/2+O(\sqrt x)$ and $t_l=v/d+O(\sqrt x)$. Thus in either two-sample experiment we have the same independently weighted choices of final parameters. For those parameters $\lambda M\ll2^{-(c-\eta-\beta)x}=o(1)$. In (2) independently resample $s$ for the two coordinates. Each final floor changes with probability $o(1)$ by this bound and the same marginal estimate as before. Therefore, for every family of tests $f_C$ bounded by one,
$$
 \mathbb E_{C,r}
 \left|\mathbb E(f_C(\mathcal L_K(n))\mid C,r)
             -\mathbb E(f_C(\mathcal L_K(n))\mid C)\right|^2=o(1),
             \qquad r=\lfloor u\rfloor\bmod M .                     \tag{8}
$$
Indeed the left side is exactly the difference between the two initial two-sample product tests $f_C,\overline{f_C}$. First send $V$ to infinity with the step count and bins fixed, then the mesh and tail probability to zero. This holds uniformly for cell-dependent tests, also by allowing arbitrary sequences of them.

We must still handle a possibly large collection of labels. For each fixed $\epsilon>0$ there exist sets $\mathcal D_C$ of labels of cardinality bounded independently of $V$ such that
$$
                  \Pr\{\mathcal L_K(n)\notin\mathcal D_C\}<\epsilon    \tag{9}
$$
for all sufficiently large $V$. To construct them, draw one independent uniform real point $u_C$ from each cell, independently of the sample $u$. Include in $\mathcal D_C$ the values $F_{p,t}(u_C)$ for **every** final branch of the iteration. Apply the single-coordinate replacement with the test of being absent from this list, which is fixed after drawing the points. For each final branch the probability of absence is at most the probability that $F_{p,t}(u)$ and $F_{p,t}(u_C)$ differ.

Here is a bound uniform over those branches after averaging over the points. The two input floors are at distance $\le L'\lambda+1=O_b(2^{\eta x})$. Their joint mass at any pair of integers is at most $O((V\lambda)^{-1}(L'\lambda)^{-1})$ since the marginal on $u$ has density $O(1/V)$ and the independent cell sample has density $1/L'$ given $u$. Sum by the integer shift, applying the pair estimate to the entire first input interval of length $\lambda V+O(1)$ for each shift. Intersecting with nonnegative inputs costs nothing in this upper bound. The lengths satisfy
$$
       \log_2(V\lambda)\ge(1-c)x-O_b(1),\qquad
       K-t\ge(\gamma-c)x/d-o(x).
$$
Thus a fixed sufficiently small multiple of $x$ fresh bits gives a mismatch bound
$$
                          O_{c,\gamma}(\sqrt\eta)+o(1).
$$
The leading constant is independent of $b$ and the boxes. Indeed the number of shifts is at most $2L'\lambda+5$, and $\log_2(2+L'\lambda)=\eta x+O_b(1)$. Restriction to integer points for the application of the pair bound changes the length by at most two. For a shift that could reach a negative second input, on the intersected interval the two inputs are nonnegative and one still has length $\lambda V(1-o(1))$.

This mismatch bound is averaged with the branch probabilities, without a factor for the number of branches. Choose $\eta$ sufficiently small depending on $\epsilon$, then $b$ as in (4), then a sufficiently small mesh and tail probability depending on $b,\epsilon$. The expected probability of absence is below $\epsilon$ for large $V$. Some deterministic list therefore satisfies (9).

Apply (8) to the indicators of the individual labels on each list, ordering each list arbitrarily and padding it with null tests. The number of tests is fixed for the chosen $\epsilon$. Cauchy–Schwarz implies that the mean sum of absolute discrepancies over these labels is $o(1)$. For all omitted labels the mean sum costs at most $2\epsilon$ by (9). Consequently the joint law of the cell, residue and entire label differs by $o(1)$ in total variation from its law with a fresh uniform residue, letting $\epsilon$ decrease to zero. The map $r\mapsto 2r+1$ permutes residues in the odd case. Forgetting the cell and restoring the discarded ends proves (1).

## 6. Keeping most of the original digits

Fix $0<\delta<\gamma<1$ and take $0\le r\le\delta x$, an $S$-smooth integer $m$ with $2^r m\le V^\delta$, and $K=\lceil\gamma x/d\rceil$. Take $n$ uniform on the integers in the original interval $I$. Write $\omega_r(n)$ for its first $r$ parities. Draw a fair binary word $W$ of length $r$, put $p=|W|_1$, and independently draw a uniform residue $A\bmod m$ and a uniform real $U$ in $I$. Set $Y=\lfloor3^p2^{-r}U\rfloor$. Then
$$
 d_{\rm TV}\left(
    \mathcal L(\omega_r(n),n\bmod m,Q_K(n),T^Kn),\
    \mathcal L(W,A,p+Q_{K-r}(Y),T^{K-r}Y)\right)=o(1).              \tag{10}
$$
After fixing $p$, asymptotically the entire initial word and the residue give no more information on the state and count at $K$ than that count alone, in mean total variation. The word can equivalently be recorded as $n\bmod2^r$. When the left endpoint of $I$ is $O(V)$ and $f$ is a fixed binary shortcut-invariant label of natural density $h$, for all $q=2^r m$ as above,
$$
 \frac1q\sum_{a=0}^{q-1}
       |\Pr(f(n)=1\mid n\equiv a\bmod q)-h|\longrightarrow0.        \tag{11}
$$
This handles every fixed fraction below one of the input bits on average. It does not give the same statement on every prescribed rare prefix.

First discard at most two incomplete periods of length $q$, at cost $O(q/V)$. Thus the prefix and the residue have the product law of $W,A$. Given the prefix and the residue, the image at time $r$ is uniform in a progression of step $M=3^p m$, in one residue $b_{W,A}\bmod M$. Up to TV error $O(q/V)$ its law is that of $Y$ conditional on $Y\equiv b_{W,A}\bmod M$. Indeed the affine intercept is in $[0,3^p]$ and endpoints account for only a bounded number of terms. As $A$ varies the $m$ lifts of $b_W=b_{W,A}\bmod 3^p$ are equally frequent, since for fixed prefix the possible $n$ form a progression with step $2^r$ and their images at time $r$ have step $3^p$. For fixed $B$ restrict to $|p-r/2|\le B\sqrt r$. Here
$$
 \log_2 |3^p2^{-r}I|=x-dr+O_B(\sqrt x),\quad
 \log_2 M\le\delta x-dr+O_B(\sqrt x),\quad
 d(K-r)=\gamma x-dr+O(1).
$$
As $\delta<\gamma$, these satisfy the strict margins needed in (1) with $S\cup\{3\}$. The law of $Y$ differs from a uniform consecutive sample by a negligible rounding error. We may remove 0 if present. Apply (1) at a slightly smaller comparison time and project forward to the requested time by determinism. This is uniform in $r$ by compactness of $r/x\in[0,\delta]$, since the lower and upper precision ratios $(\delta-dr/x)/(1-dr/x)$ and $(\gamma-dr/x)/(1-dr/x)$ are separated and the latter stays below one. If $\mathcal E_p(b)\in[0,1]$ denotes the TV difference of the two laws of $\mathcal L_{K-r}(Y)$ with and without conditioning on residue $b$, we obtain
$$
                  M^{-1}\sum_{b\bmod M}\mathcal E_p(b)=o_B(1)       \tag{12}
$$
uniformly in the retained counts. Here changing to uniform weights on the residues costs $O(q/V)$.

We justify testing (12) on the actual residues $b_{W,A}$. The uniform lifts cost no likelihood factor, so only $b_W$ matters. A bounded $r$ costs at most the bounded factor $3^r$. Thus by subsequences we may assume $r\to\infty$. Read the bits of $W$ backwards, let $s_i$ be the positions of its ones, and write $P_p=\sum_{i\le p}3^{i-1}2^{-s_i}$. The affine formula gives $b_W\equiv P_p\bmod3^p$. For independent geometric gaps of probabilities $2^{-e}$, each possible prefix of $p$ gaps of total $s\le r$ is to be weighted by the additional factor $2^{-(r-s)}$, the probability of the trailing zeros. Thus the joint mass in $(p,b_W)$ changes in total variation by $o(1)$ if all trits above $l=\lfloor r^{1/3}\rfloor$ are replaced by independent uniform trits, on the retained counts. Indeed [the Syracuse digit estimate (F)](CollatzSyracuseDigits.md) bounds the cost for each $p$ even before weighting by the additional factor by $O(l^{-10})$, keeping the total. Sum over at most $r+1$ values of $p$.

For the first $l$ trits the conditional distribution given a retained $p$ is dominated by $O_B(1)$ times the ordinary geometric distribution of $P_l\bmod3^l$, up to exponentially small discarded mass. For any specified first $\lfloor r/2\rfloor$ reversed bits, the likelihood ratio after conditioning on $p$ is $O_B(1)$ by the ratio of a binomial maximum on the remaining bits to the binomial probability at $p$. The chance of not having $l$ ones by this cut is exponentially small. Thus after the replacement the residue law is dominated by a constant times the geometric trit density at precision $l$ lifted to precision $p$, up to the discarded errors. These densities are uniformly integrable by (A) of the same digit note. This proves $\mathbb E\mathcal E_p(b_{W,A})=o(1)$ on first keeping $B$ fixed, then letting $B$ grow. Hence (10). The conditional label claim (11) follows since the ordinary sample $Y$ uses intervals of lengths tending to infinity with left endpoints at most a fixed multiple of their lengths, so $f(Y)$ has mean tending uniformly to $h$. Assign any fixed value to $f(0)$ if needed.

## 7. Precision obstruction

Here is a converse to (1), for any moduli including nonsmooth ones. Take $K=\lceil\gamma x/d\rceil$ as in (1), and suppose
$$
                 \frac{\log_2 M-dK}{\alpha\sqrt K/2}\longrightarrow z
                       \in[-\infty,\infty].
$$
Then the TV distance in (1) has $\liminf$ at least $\Phi(z)$, with $\Phi$ the standard normal distribution function. Thus any fixed increase beyond the precision $\gamma x$ gives distance tending to one, and $\log_2 M=\gamma x+o(\sqrt x)$ gives a lower bound of $1/2-o(1)$. The same obstruction applies in (10) to $2^r m$ in place of $M$ against the indicated synthetic model, with $0\le r\le x$. The hypotheses $S$-smooth and $\delta<\gamma$ are not required for this direction.

Indeed, in the ordinary case the count process is within a fixed additive constant of a fair count process through $K$ with probability $1-o(1)$ by [the grid theorem](CollatzGrid.md), taking $R=(1-\gamma)x/2$. The fair depth stays below $x-R$ through $K$ with high probability by the maximal inequality. The odd case follows by conditioning a consecutive interval of $2V$ starts on the first parity, of probability $1/2$. The count at $K$ then still satisfies the same central limit theorem, since the first parity can be fixed by using the prescribed-position version of the grid theorem (§5). In particular in both experiments, for $A_i=i-\alpha Q_i(n)$, with probability tending to one,
$$
 A_K=dK+O(\sqrt K\log K),\qquad
               A_K-A_{K-j}\ge dj/2\quad(C\log K\le j\le K).
$$
The second assertion follows by Hoeffding's inequality and summation over these suffixes, using the bounded error at both ends.

Iterating the affine formula gives
$$
     0\le T^K n-2^{-A_K}n
        =\frac12\sum_{i=1}^K \mathbf1_{\{T^{i-1}n\ {\rm odd}\}}
                     2^{A_i-A_K}\le K^{C'}
$$
on this event, using also bounded increments for the last $C\log K$ terms. Consequently for each label $(p,y)$ the relevant $n$ belong to the interval $2^{K-\alpha p}[y-K^{C'},y]$. Restrict to labels with
$$
                      K-\alpha p\le\log_2 M-(\log_2 K)^2.           \tag{13}
$$
The tested event requires (13) and that the observed residue be represented by an integer of this interval. Its actual probability tends to $\Phi(z)$ by the central limit theorem. For a fresh independent residue its probability is $o(1)$ if $z>-\infty$, since the number of possible residues for each such label is $o(M)$. At $z=-\infty$ no proof is needed.

For (10) substitute $M=2^r m$. A word $W$ specifies a unique residue modulo $2^r$ by the parity bijection. Together with $A$ it specifies the tested residue modulo $M$, by the Chinese remainder theorem. Under the synthetic law, conditional on $p_0=|W|_1$, this residue is independent of the terminal label and has atom weights at most
$$
           \frac1{m\binom r{p_0}}=\frac1{M\,\pi_r(p_0)}
$$
where $\pi_r$ denotes the fair binomial law. The total probability of $\pi_r(p_0)<K^{-3}$ is at most $(r+1)K^{-3}=o(1)$. The additional polynomial factor on the other values does not affect the vanishing upper estimate. This proves the obstruction.
