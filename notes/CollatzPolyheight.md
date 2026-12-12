# Concentration on shorter rotation lists

This paper uses [Angular concentration](CollatzAngularConcentration.md), AC, and [Fair pairs](CollatzFairPairProof.md), FP. Let $T(2n)=n,\ T(2n+1)=3n+2$, $\alpha=\log_2 3$, $d=1-\alpha/2$. For a binary invariant label $f$ put
$$
    g_y(s)=f(\lfloor 2^{y+\{s\}}\rfloor),\qquad
    V_y(s)=J^{-1}\sum_{j<J}g_y(s+j\alpha),
$$
where $j=0,\ldots,J-1$. Use natural logs unless marked and normalized Lebesgue measure for $s$. We may extend $f$ to zero by $f(0)=0$.

**Theorem.** Let $y$ be sufficiently large, $k=\lfloor y/10\rfloor$, $\log k\le L\le k^{.0001}$, $J\ge\sqrt y L^{20}$, and $Q$ an independent $\mathrm{Bin}(k,1/2)$ variable. There are absolute constants $c,C>0$ such that
$$
 \Pr_s\!\left\{\left|V_y(s)-\mathbb E_Q V_{y-k+\alpha Q}(s)\right|
                                > C L^{-1.1}\right\}
                 \le C\exp(-c L^2).                                \tag{1}
$$
One may also take $J\ge a_0\sqrt y L^{20}$ for any fixed $a_0>0$, allowing constants to depend on $a_0$ as explained below. The exponent 20 is for convenience. In particular no constant is claimed at lists of length comparable to $\sqrt y$.

We use $O_*(1)$ for a quantity bounded by $C\exp(-cL^2)$ with positive absolute constants which can change. A union over polynomially many such exceptions is allowed. Note that $L^2\le k^{.0002}$, so exceptional probabilities of order $\exp(-c k^{.001})$ are allowed. There are two sources of dependence. Many parity signs depend on one common bit, and a lower label may depend on the entire sequence of signs. To handle the first we bound the accumulated products of signs and use a martingale estimate. For the second we compare **two translations from the same proposed exceptional set**. This only requires concentration of one scalar product.

## 1. A family of paths on a common binary clock

It suffices to treat a consecutive chunk of between $\tfrac12\sqrt k L^{20}$ and $3\sqrt k L^{20}$ indices starting at zero. Indeed split the original list into chunks of these sizes as equally as possible, translating $s$ for each. For the version with $a_0$, multiply both chunk size bounds by $\min(1,a_0)$, which only affects the implicit constants. If the expected fraction of bad chunks weighted by length is $O_*(1)$, the same bound holds on the chance that the fraction exceeds $L^{-2}$ by Markov. All averages have magnitude at most one. Inside a chunk sort the indices by residue modulo $\lceil\sqrt k L^2\rceil$. Each family $I$ has $R\asymp L^{18}$ positions. A union bound over these families is affordable.

Split the circle into $O(k)$ intervals on which all $p_j=\lfloor s+j\alpha\rfloor$ in the chunk are fixed. With $u=2^{y+s}$ write
$$
             u_j=\beta_j u,\qquad \beta_j=3^j 2^{-p_j}\in[1/2,2].
$$
On each piece extend the affine formulas with these fixed coefficients. Every event determined by the fractional part and the first $2k+\max p_j$ bits of $u$ can be tested on a whole period. Indeed intervals in $u$ may be covered by full periods with at most two extra at their endpoints, and $ds\ll 2^{-y}\,du$. The period is at most $2^{y/2}$ for large $y$. Thus a uniform $O_*(1)$ exception over full periods is still $O_*(1)$ after returning to angles.

Reveal first the fractional part of uniform $u$ on a full period, then its integer bits in increasing order. A path starts at
$$
                \lfloor3^a 2^{-b}(u+z)\rfloor
$$
for fixed shift $z$, integers $a,b\ge0$, and starts reading bits after $b$ integer bits have been revealed. It is active at positions $b,\ldots,b+t-1$ if run for $t$ steps, counting bits from zero. Its parity sign, $+1$ for odd and $-1$ for even, is a predictable sign times the common fresh sign by the odd stride $3^{a+Q_l}$ after $l$ steps, where $Q_l$ counts the odd departures on this path. Counts use the shortcut map continued after visits. At inactive positions take the sign to be zero.

We need the following paths.
* An original path at $j$ has $(a,b)=(j,p_j)$ and runs for $2k$ steps.
* For $|q-k/2|\le 2\sqrt k L$, an auxiliary path at $j$ has $(a,b)=(j+q,p_j+k)$ and runs for $k$ steps.

**Bracket bound.** With a common shift, for any two such paths at different positions of $I$, except on probability $O_*(1)$, the absolute sum of the products of parities in sign notation on **every** subinterval of the clock is $O(k^{.9})$. The same holds for two original paths on their first $k$ steps at any two positions, equal or different, with independent shifts $z,z'$ uniform on $[0,H]$, $H=2^{dk-k^{.8}}$. In the latter assertion the exceptional probability includes the shifts. A sum of sign products on an overlap is predictable since the common sign squares to one.

For different shifts this is the crossing argument of AC §1.1. Here the delay difference is at most $k^{.55}$, including zero. Given $u$ the two initial integers have independent laws on intervals of lengths $O(H)$ with masses $O(1/H)$. At a first crossing of depth $w$ (time minus $\alpha$ times count) the intercept is between zero and $k/2$, the slope is in $[2^{-w-1},2^{-w}]$, and the count is fixed by the crossing time. A prescribed crossing date and next $h$-bit parity word thus have probability $O(k 2^{-h})$ if $w\le\log_2 H-h-1$. Indeed each endpoint has $O(k2^w)$ possible starts and the next word specifies one residue modulo $2^h$ on the endpoint interval of length $O(H2^{-w})$. Use blocks $h=\lfloor k^{.73}\rfloor$ as in AC, dropping $O(k^{.8})$ initial and final times. For each path take $w=d$ times the local time at the nominal start. Both actual crossing dates are within $O(k^{.55})$ of the nominal start except for an $O_*(1)$ event by the individual fair parity bounds under the full law. For each fixed pair of dates sum the independent word bounds before conditioning on these deviations. Independent words have independent sign products on their common overlap. Hoeffding bounds the sum there by $k^{.43}$ except with $O_*(1)$ probability including all polynomial factors. The omitted pieces per block have length $O(k^{.55})$. This proves the claim including partial intervals.

For a common shift we give the lattice check, including auxiliary paths. At every relevant date except on probability $O_*(1)$, each path has count within $\sqrt k L$ of half its elapsed time, and intercept and slope bounded by $B=2^{k^{.04}}$ by the fair word law and the square-root moment estimate of FP. At a common active position $t$, the total charge is $a+Q_{t-b}$. For $i<j$ in $I$ the difference of charges satisfies
$$
                        g=d(j-i)+O(\sqrt k L).
$$
This uses $p_j=\alpha j+O(1)$ and $q=k/2+O(\sqrt k L)$ for every auxiliary choice. Hence $g\gg\sqrt k L^2$ and $g\ll k^{.55}$. After discarding the first $\lceil k^{.76}\rceil$ common positions, the elapsed time $l$ of the first path satisfies $2^h\le3^g\le2^l$ for $h=\lfloor k^{.4}\rfloor$.

At the start of a block of $h$ such positions, fix both counts. If $X_1,X_2$ are the states and $F_1,F_2$ the intercepts, then $a'=X_2-3^g X_1$ is an integer independent of the unread suffix. In the formula for each state the exact real linear parts, before flooring the initial states, cancel in this difference. For this assertion write $\lambda_i$ for the slopes **of iteration after the initial floor**. The initial floors contribute errors at most $\lambda_2+3^g\lambda_1$. When $l\ge k^{.76}$ the first is bounded by $B$ and $3^g\lambda_1\le1$ because $\log_2\lambda_1=-dl+O(\sqrt k L)$. Therefore $|a'|\ll B3^g$ and a prescribed $a'$ restricts $F_1$ to an interval of length $O(B3^{-g})$. At fixed count the $2^l$ equally likely parity words give distinct intercepts on a $2^{-l}$ mesh, by the positions of the odd digits in the numerator (read its lowest nonzero bit successively). Thus a prescribed residue $a'\bmod 2^h$ on these good prefixes has probability $O(B^2 2^{-h})$. The first state still has uniform low $h$ bits by odd stride. Consequently a prescribed pair of next words together with these prefix restrictions costs $O(k^2 B^2 2^{-2h})$ after summing over counts.

Apply Hoeffding to the sign products of independent words, paying this factor relative to independent probabilities. The block sum is at most $k^{.28}$ in magnitude except on probability $O_*(1)$ since $.56-.4>.04$. Summing over blocks and allowing two incomplete blocks proves the bracket bound. These estimates use the full period only for events determined by the bits indicated. For a first-crossing word extending slightly beyond a tested interval one may work with the initial and final margins above, which keep the crossings and the full words within the period's bit budget on the retained event.

## 2. Many close pairs merge

Put $w=\lceil\sqrt k L^{-9/4}\rceil$. There are two comparisons on each family, both without shifts.

* After $k$ original steps from $\lfloor u_j\rfloor$ take $q=Q_k(\lfloor u_j\rfloor)$. Compare the actual state, of charge $j+q$, with $\lfloor3^{q'}2^{-k}u_j\rfloor$ of charge $j+q'$, for $q\le q'\le q+3w$. We allow any fixed rule $q'=q'(q)$ and restrict to $|q-k/2|\le\sqrt k L$.
* For fixed $q$ in the same central range compare just the two auxiliary starts with indices $q,q'$ as above.

In either case use the following $k$ common bits starting at position $p_j+k$. Call an index bad if the two charge-state pairs have not coincided by the end. We claim that apart from probability $O_*(1)$ the fraction of bad indices in $I$ is at most $CL^{-1.1}$. We may sum the exceptional probabilities over polynomially many rules or fixed counts. In the first comparison noncentral counts at any of the indices already cost $O_*(1)$ by the binomial estimate.

Here are details of the stopping argument. At the comparison start the absolute charge gap $g$ is at most $3w$. The normalized offset $z_0$ of FP §1 is at most the original intercept plus three in absolute value in the first comparison, and at most two in the second, by cancellation of the linear terms. The first intercept has bounded square-root moment by the fresh fair bits. In both comparisons at every subsequent date the normalized offset still has bounded square-root moment by the inequality in FP §3. These statements may use unnormalized expectations restricted to central counts. Consequently the event that any of these offsets exceeds $\exp(L^2)$ in magnitude costs $O_*(1)$.

Stop each pair at absorption or the first time $g$ reaches $K=\lceil\sqrt k/L\rceil$, or at the end of the $k$ steps. Except on probability $O_*(1)$ **every** pair has absorbed or reached $K$. To see this, whenever a pair has not stopped and its offset is within the above bound, run it for $b=\lceil C L^2\rceil$ steps, allowing for the moment the unrestricted (absorbed but not upper-stopped) process. For large enough absolute $C$, the conditional expected square root of the final absolute offset is bounded by FP's contraction. The conditional expected gap is at most $K+\sqrt b$ since the conditional expected increase of the squared gap per step is at most one. By FP (3), after a further $\lceil C' K^2\rceil$ steps the probability of nonabsorption is at most $1/2$ for large enough $C'$. This bounds the chance of remaining unstopped throughout. Iterate over $\gg L^2$ disjoint such intervals, dropping the exceptional offset histories. The estimates are conditional just on bits already used by this time, and stopping early can only reduce the probability being bounded.

Likewise the number of nonabsorbed visits to gap zero is $O(L^4)$ for every pair outside probability $O_*(1)$. From any stopping date with offset bounded as above, the first $b$ further dates contribute at most $b$ visits. From then on the expected remaining number is bounded by FP (2) and contraction. Thus the conditional chance of another $2b+C''$ visits is at most $1/2$ for a suitable fixed $C''$. Repeat the test at the completion of each such number of visits, counting subsequent visits from the next step. This gives the result by the same iteration. Fair bits beyond the last date can always be adjoined in these two arguments.

In the common filtration track the average of the changes of the stopped absolute gaps from their respective initial values. Each pair contributes zero before its own comparison start and keeps its final contribution after stopping. At positive gap the increment of a single active gap is the signed difference of the two parity bits, a martingale difference. At zero gap its increment is the absolute difference of these bits, predictable and of size at most one. The total predictable contribution to this average is at most $O(L^4)$ off the stated exception. The remaining increments have the form $a_t\varepsilon_t$ for the common fresh fair sign $\varepsilon_t$.

Off the same type of exception,
$$
               \sum_t a_t^2\ll k/R + k^{.9} L^4.                  \tag{2}
$$
Indeed the diagonal terms have the first bound. In each cross term split the two paths at visits to zero, starts and stops, into $O(L^4)$ intervals. On each interval the orders are fixed, so the sum is a linear combination with bounded coefficients of at most four sign-product sums between distinct indices. Use §1, including all possible auxiliary choices before substituting the actual choices. No independence between the stopped intervals and the bracket bounds is needed.

For predictable real $a_t$ the fair-sign exponential estimate gives
$$
 \Pr\left\{\left|\sum a_t\varepsilon_t\right|>v,\
                      \sum a_t^2\le B_0\right\}
                \le 2\exp(-v^2/(2B_0)),                           \tag{3}
$$
by the conditional bound $\cosh z\le e^{z^2/2}$ and optimization. Take $v=K L^{-1.1}$ and use (2), with $R\asymp L^{18}$. The resulting probability is $O_*(1)$. Since the initial average is at most $3w=o(v)$ and each bad index contributes $K$ to the sum of stopped gaps, this proves the claim.

## 3. Centered counts on two translations

Use a fixed smooth nonnegative function $\psi$ supported on $[0,2]$ with $\sum_{b\in\mathbb Z}\psi(b-t)=1$ for every real $t$. One may convolve the unit interval indicator with a smooth probability density supported inside that interval. Put $q_b=bw$, $\theta_b(q)=\psi((q_b-q)/w)$, retaining only indices $b$ for which the support meets $|q-k/2|\le\sqrt k L$. Thus $|q_b-k/2|\le 2\sqrt k L$. Define
$$
 m_b(q)=\theta_b(q)-\mathbb E_Q\theta_b(Q),\qquad
 \Phi(x,x')=\sum_b m_b\!\left(\frac{k+\sqrt k x}{2}\right)
                     m_b\!\left(\frac{k+\sqrt k x'}{2}\right) .
$$
There are $O(L^{13/4})$ bins. For each real argument the sum of absolute values of the centered weights is at most two, and only a bounded number have nonzero derivatives. Thus $\Phi$ is bounded and its partial derivatives of orders $a=1,2,3$ are $O(L^{9a/4})$.

Write $Q_j(z)=Q_k(\lfloor\beta_j(u+z)\rfloor)$. For $u$ uniform on a full period and independent $z,z'$ as in §1, we claim
$$
       \left|\frac1R\sum_{j\in I}\sum_b
                  m_b(Q_j(z))m_b(Q_j(z'))\right|\le L^{-5.5}       \tag{4}
$$
outside probability $O_*(1)$.

Run the $2R$ original paths, two per index, for $k$ steps, after conditioning first on the shifts and fractional part. Index these paths by $a$. Write $\sigma_{a,t}\varepsilon_t$ for the parity sign at position $t$, with $\sigma_{a,t}$ predictable and zero if inactive. Let $X_{a,t}$ be the accumulated signs before $t$, divided by $\sqrt k$. At each date and for each pair $j$ use the function $F_{j,t}$ obtained from $\Phi$ by adding the remaining scheduled increments in both coordinates as **independent** fair signs divided by $\sqrt k$ and taking the expectation. Evaluate it at the two coordinates of $X_t$ for $j$. Initially the value is zero by centering. Its terminal value is exactly the inner sum in (4). All these functions satisfy the same derivative bounds as $\Phi$.

Taylor-expand $F_{j,t+1}$ at the old coordinates. The independent conditional expectation gives $F_{j,t}$ there. Relative to it the realized increment, for the two paths $a,a'$ at $j$, is
$$
 \frac{\varepsilon_t}{\sqrt k}
      (\sigma_{a,t}\partial_1+\sigma_{a',t}\partial_2)F_{j,t+1}
 +\frac1k\sigma_{a,t}\sigma_{a',t}\partial_{12}F_{j,t+1}
 +O(k^{-3/2}L^7).
$$
Here all derivatives are evaluated at the old coordinates. The pure second order terms cancel exactly because the scheduled active times are deterministic.

We record why the bracket bound is still useful with these varying coefficients. Partition the $O(k)$ clock into intervals of at most $\lfloor k^{.95}\rfloor$ positions. On each such interval every $X_{a,t}$ stays within $k^{-.02}$ of its initial value outside an $O_*(1)$ exception by (3) and a union bound. In this assertion take the intervals of maximal indicated length apart from the last. The analogous expected displacement for the independent completions removed over such an interval is $O(k^{-.025})$ by their variances. Thus along an interval each derivative through order two, and each product of two first derivatives, varies by $O(k^{-.02}L^{10})$ by the mean value theorem and the uniform derivative bounds. For any two different paths $a,a'$ and any such coefficient $D_t$, freezing at the first date of each interval gives
$$
   k^{-1}\left|\sum_t \sigma_{a,t}\sigma_{a',t}D_t\right|
     \ll k^{-.02}L^{10}+k^{-1}k^{.05} k^{.9}L^{10}
     \ll k^{-.01}                                                  \tag{5}
$$
off the exceptions in §1 and above. The signs can be taken zero off their active intervals. These claims are under the joint law, so no small conditional exceptional bound at fixed shifts is needed.

The total mixed term in the averaged expansion is now $O(k^{-.01})$. For the first order term write the averaged increment as $a_t^*\varepsilon_t$. Squaring the coefficient and summing gives
$$
             \sum_t (a_t^*)^2\ll L^{9/2}/R+k^{-.01}.
$$
Indeed the diagonal terms use the first derivative bound and the off-diagonal terms use (5). Apply (3) with $v=L^{-5.5}/2$. Since $18-9/2-11=2.5>2$, the exception is $O_*(1)$. The Taylor remainders and mixed terms are negligible, proving (4).

## 4. Tests using arbitrary lower labels

For the current family put
$$
        h_{jb}(u)=f(\lfloor3^{q_b}2^{-k}\beta_j u\rfloor),
        \qquad
        Z(u)=\frac1R\sum_{j\in I,b}m_b(Q_j(0))h_{jb}(u).
$$
We show $|Z|\le C L^{-1.1}$ except on angular measure $O_*(1)$.

At one angle sample $s$, choose a shift $z$ uniformly in $[0,H]$, and use $s'=\log_2(u+z)-y$. The probability change for any event tested at $s'$ instead of $s$ is $O(H2^{-y})$ from the endpoint strips and the logarithmic density. Leaving the current angular piece has probability $O(k H 2^{-y})$ summed over pieces. All the lower labels can be frozen at $u$ simultaneously, at cost $O_*(1)$. Indeed their unfloored arguments have slopes at most $2^{-dk+O(\sqrt k L)}$, and the total mass of the $H$-neighborhoods of jumps is bounded by a polynomial in $k$ times $H(2^{-dk+O(\sqrt k L)}+2^{-y})$. Thus the event of interest may be tested with $Q_j(z)$ in place of $Q_j(0)$ and the original $h_{jb}(u)$.

Apply (4) under the angular law using the period comparison in §1. Except on angular measure $O_*(1)$ the conditional probability of violating (4) over the two shifts is at most $\exp(-c_1 L^2)$ for some $c_1>0$, by Markov. At any remaining angle let $E$ be the set of shifts on which the translated sum with frozen labels is above $L^{-1.1}$, or use the negative of that sum. If its relative measure is at least $\exp(-c_1 L^2/4)$, draw the two shifts independently conditional on $E$. Then (4) still holds except with probability at most $\exp(-c_1 L^2/2)$. On the exceptional pairs the scalar product is bounded by four. Taking expectations, the left side before absolute values becomes
$$
          \frac1R\sum_{j,b}
                   \left(\mathbb E[m_b(Q_j(z))\mid E]\right)^2
                                  \le 2L^{-5.5}.
$$
Cauchy–Schwarz against the frozen labels bounds the absolute conditional mean of the sum by $O((L^{13/4} L^{-5.5})^{1/2})=O(L^{-1.125})$. This contradicts the definition of $E$ for large $L$. Combining the two signs and returning to the unshifted sample proves the claim.

Finally, outside angular mass $O_*(1)$, §2 replaces the average over $I$ of the true labels by
$$
                 \frac1R\sum_{j\in I,b}\theta_b(Q_j(0))h_{jb}(u)
$$
up to $O(L^{-1.1})$. Indeed only a bounded number of neighboring right endpoints are needed at each count, and equality after merger gives equality of labels. Use both adjacent multiples of $w$ above each count as the fixed rules, including a possible endpoint with zero weight. The claim on $Z$ replaces the weights by $\mathbb E_Q\theta_b(Q)$. For each fixed central $Q$, the second comparison of §2 now replaces all corresponding $h_{jb}$ by $f(\lfloor 3^Q2^{-k}u_j\rfloor)$ in the weighted average with the same error. Sum over $Q$, discarding the binomial tail at cost $O_*(1)$. These last labels are exactly $g_{y-k+\alpha Q}(s+j\alpha)$. Averaging first over the families and then over the chunks proves (1).

## 5. Stopping above a threshold

The proof is uniform if $f(n)=f(Tn)$ is only required at $n>2^{y/2}$. The comparisons use equality of labels only on the actual octave. Up to $2k$ steps of an original path every argument is at least $2^{y-2k}-1$, and up to $k$ steps of an auxiliary path it is at least $2^{y-2k}-2$. Thus the invariance applies throughout. All complete-period estimates used only sign, count and merger tests. This observation permits labels defined by an arbitrary choice at a first landing below a growing threshold.

For a useful special case, take $L=k^{.0001}$. Then (1) holds with error $O(k^{-.00011})$ off a set of measure $O(\exp(-c k^{.0002}))$ whenever $J\ge\sqrt y\, k^{.002}$.
