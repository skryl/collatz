# Joint normal counts for intermediate rotation lags

In the notation of [the rotation proof, §4](CollatzRotation.md), put $\alpha=\log_2 3$, $d=1-\alpha/2$, $Y=2^x$, $r=x/1000$, $v=3r$, $T=\lfloor v/d\rfloor$, $P=2^{\lceil20r\rceil}$ and $H=2^{3r-(\log_2r)^2}$. We estimate the mean square of a local correlation of the two masks, uniformly in $1\le M\le x^{1/400}$ and the choice of the bins. The key point is the cancellation in (3) below. All starts use the shortcut map, continued through any visit to 1.

Suppose $10\sqrt r\le j\le 2x^{0.55}$, $p\in\{\lfloor\alpha j\rfloor,\lceil\alpha j\rceil\}$, $\beta=3^j/2^p\in[1/2,2]$. Define
$$
               \eta=r^{-1/5}+\exp(-c j^2/r),
$$
where $c>0$ is sufficiently small relative to the constants of [the lag estimate](CollatzRotationOverlap.md). Let $u$ be uniform on $[0,2^{p+T})$, and let $z,z'$ be independent uniform reals on $[0,H]$, independent of $u$. For any fixed real constants $a,a'$ form the four initial integers
$$
 \lfloor u+z\rfloor,\quad \lfloor u+z'\rfloor,\quad
 \lfloor\beta(u+z)+a\rfloor,\quad \lfloor\beta(u+z')+a'\rfloor .
$$
Throughout this discussion parity words depend only on the input residue, and negative representatives cause no problem. Write $V_i=(2q_{T,i}-T)/\sqrt T$ for the four normalized shortcut counts. We prove, uniformly for arbitrary intervals $I_i\subset\mathbb R$ and all these parameters,
$$
    \Pr( V_i\in I_i\ (1\le i\le4))
       = \prod_{i=1}^4\Pr(Z\in I_i)+O(\eta^{1/4}),             \tag{1}
$$
where $Z$ is a standard normal variable. The proof below uses the [lag estimate](CollatzRotationOverlap.md) to control covariances. No rate of convergence from the classical martingale central limit theorem is assumed.

## 1. Conditional covariance estimates

At time zero expose $z,z'$ and the fractional part of $u$. Then expose the $p+T$ low bits of $\lfloor u\rfloor$ in ascending order. During bit reveals $1,\ldots,T$ record the two signs of the first two paths, with an odd input giving $+1$ and an even input $-1$. During reveals $p+1,\ldots,p+T$ do the same for the last two paths. Fill inactive entries by zero. Flipping the bit at any reveal flips all active signs: for the first pair this is ordinary lifting, and for the last pair the initial integer changes by $3^j$ times the corresponding binary power. Thus each increment vector divided by $\sqrt T$ is conditionally symmetric, with two opposite possible values. The terminal conditional covariance sum has diagonal entries one, and off-diagonal entries given by the sums of aligned sign products divided by $T$.

For each of the four cross pairs the expected absolute sign-product sum on the overlap is $O(r\eta)$, using [the lag estimate](CollatzRotationOverlap.md) with the two shifts frozen. When $p\ge T$ there is no overlap.

For completeness the two within-pair estimates follow by a simpler counting argument. For one of the pairs, its initial integers are a common center $m$ plus independent integer shifts $J,J'$, each in an interval of length $O(H)$ with point probabilities $O(1/H)$. The shift ranges may have different fixed translations. For the first pair condition on the fractional part of $u$, and take $m=\lfloor u\rfloor$. For the last pair condition additionally on $\lfloor u\rfloor\bmod2^p$ and take $m=\lfloor\beta u\rfloor$. In either case $m$ is uniform modulo $2^T$ and independent of the shifts after conditioning. In the latter case this uses the odd stride $3^j$ on the remaining $T$ bits. These conditioning statements apply to the calculation of the marginal error probabilities only.

Put $l=\lfloor r^{3/4}\rfloor$ and $Q=\sqrt r\log r$. Divide $1,\ldots,T$ into full nominal blocks $(b,b+l]$ with $b$ a multiple of $l$, plus a remainder. Keep only blocks with
$$
       db\le\log_2H-l-1,\qquad b+l+Q/d+3\le T .
$$
The omitted number of steps is $O(l+Q+(\log r)^2)$. By binomial tails with failure probability $O_A(r^{-A})$ for any fixed $A$, for both paths the depth $n-\alpha q_n$ differs from $dn$ by at most $Q$ for every $n\le T$. The first crossing of $db$ then lies within $Q/d+2$ steps of $b$, taking depth zero at time zero.

For a fixed center $m$, crossing time $s$ and subsequent binary word of length $l$, the probability over $J$ that these data hold is $O(r2^{-l})$. At a first crossing the odd count is determined by $db,s$ and the intercept is between zero and $s/2$. Thus as $J$ runs over its support the integer endpoints have span $O(H2^{-db}+T)=O(H2^{-db})$, each with $O(r2^{db})$ possible preimages. The word fixes a residue modulo $2^l$ admitting $O(H2^{-db-l})$ endpoints. The point probability bound for $J$ proves the estimate. It applies separately to the other shift and does not require their two support intervals to coincide.

For each pair of crossing times in the indicated ranges intersect the actual following two length-$l$ word ranges with the nominal block. Only $O(Q)$ nominal steps are omitted. For two independent uniform binary words, the products on the common overlap in the actual time alignment are independent fair signs. At most $2^{2l+1}\exp[-Q^2/(2l)]$ word pairs have absolute sum exceeding $Q$. At the fixed center each prescribed word pair with the two crossing times has probability $O(r^2 2^{-2l})$ by independence of $J,J'$. Sum over all possible time pairs and blocks, before restricting to the good depth event. The failure probability is $O_A(r^{-A})$ for any fixed $A$. Thus the absolute sign-product sum for a within-pair comparison is $O((T/l)Q+l)=O(r^{3/4}\log r)$ except on this negligible set.

## 2. Explicit characteristic function comparison

For a frequency vector of Euclidean norm $R>0$ project each four-vector increment onto its unit direction, still with normalization $1/\sqrt T$. Write $S_s$ for the partial sums of the projections and $D_s$ for their cumulative conditional variances. The discussion above gives
$$
          \mathbb E|D_{p+T}-1|\ll r^{-1/4}\log r+\eta\ll\eta.
$$
Each projection is conditionally $\pm\sqrt{D_s-D_{s-1}}$ with equal probabilities, and $D_s-D_{s-1}\le4/T$ is known before step $s$. Stop immediately before the first step that would take $D_s$ above one, or at $p+T$ if none exists. This defines a stopping time $\tau$. Through $\tau$, the process
$$
          \exp(iR S_s - R^2(1-D_s)/2)
$$
has conditional drift bounded in absolute value by $O(R^4/T^2)$, since $|\cos(R\sqrt b)-e^{-R^2b/2}|\ll R^4 b^2$ with $b=D_s-D_{s-1}$. The exponential factor outside this difference is at most one. There are $p+T=O(r)$ steps. Both $1-D_\tau$ and $D_{p+T}-D_\tau$ are bounded by $|1-D_{p+T}|+4/T$. Removing the damping costs at most $(R^2/2)\mathbb E(1-D_\tau)$. Restoring the omitted increments in the characteristic function costs at most $(R^2/2)\mathbb E(D_{p+T}-D_\tau)$, by the zero conditional mean of the omitted sum given the stopped history, the martingale isometry and the quadratic Taylor bound. Consequently at any frequency $\omega$ of norm $R$,
$$
 \left|\mathbb E e^{i\langle\omega,V\rangle}-e^{-R^2/2}\right|
       \ll R^2 \eta +R^4/r .                           \tag{2}
$$

For $\eta\ge1/2$ the claimed bound is trivial. Otherwise intersect each interval with $[-\sqrt{6\log(1/\eta)},\sqrt{6\log(1/\eta)}]$ at cost $O(\eta^3)$ by the marginal Hoeffding and Gaussian tail bounds. Smooth each interval indicator by a centered Gaussian of standard deviation $\sigma=\eta^{1/4}$. Its replacement costs $O(\sigma+r^{-1/2})$ by the marginal binomial point bound and the Gaussian tail integral. Under the product normal law it costs $O(\sigma)$. The Fourier transform of an interval is bounded in magnitude by $\min(|I_i|,2/|\omega_i|)$ up to a normalization constant. Thus the product of the four transforms times $e^{-\sigma^2 R^2/2}$ has integral $O(\log^4(1/\eta))$, and its $R^m$ moment is $O(\sigma^{-m}\log^4(1/\eta))$ for $m=2,4$, by absorbing the polynomial into half the Gaussian. Integrating (2) gives comparison error
$$
   O((\eta\sigma^{-2}+r^{-1}\sigma^{-4})\log^4(1/\eta))=O(\eta^{1/4})
$$
because $r^{-1}\le\eta^5$. This proves (1).

## 3. Passing to the periodic masks of the rotation argument

For the stopped mask $m_i$ taking the first passage of depth $v=3r$, let $I_i$ be its count bin translated to the normalization
$$
           q_{\mathrm{stop}}\approx T/2+\sqrt T V/(2d).
$$
At division endpoints use half-integer boundaries so the count bins are disjoint. Specifically, for consecutive count integers $m,\ldots,n$ use endpoints $(2d/\sqrt T)(m-1/2-T/2)$ and $(2d/\sqrt T)(n+1/2-T/2)$. All these intervals lie in $[-C\log x,C\log x]$. Under uniform residues modulo $P$, except with probability $O_A(r^{-A})$ for each $A$, the crossing time is within $O(\sqrt r\log r)$ of $T$ by binomial tails on the maximum centered count. For every such nearby time the centered increment since or until $T$ is $O(r^{1/4}\log^2 r)$ with the same probability estimate, by a second binomial tail and a union bound. At the crossing,
$$
  q_{\mathrm{stop}}=T/2+\sqrt T V/(2d)+O(r^{1/4}\log^2 r),
$$
by $s-\alpha q_s=v+O(1)$ and $v=dT+O(1)$. The crossing is before $20r$ for large $r$. Thus the mask differs from $\mathbf1_{V\in I_i}$ with probability $O(r^{-1/4}\log^2r)$ by the binomial point bound. This is a per-mask estimate and is negligible compared to (1).

Apply (1) to calculate, for any length-$Y^{1/2}$ interval of integration and any probability measure $\mu$ on real shifts, the mean square of
$$
    B_{i,l}(u)=H^{-1}\int_0^H m_i(u+z)
       \left(m_l(\beta(u+z))-\int m_l(\beta(u+z)+a)\,d\mu(a)\right)dz .
$$
First average the squared expansion over periods of length $2^p P$, at cost $O(2^p P/Y^{1/2})=O_A(x^{-A})$ because $p=O(x^{0.55})$, $20r=x/50$ and $Y=2^x$. The comparison to fixed-time tests just proved applies to each factor since its marginal is uniform modulo $P$ after taking floors. For the fixed-time tests the joint period is only $2^{p+T}$, a divisor of $2^pP$. In all four terms of the square expansion the leading normal probability is exactly
$$
                      \Pr(Z\in I_i)^2\Pr(Z\in I_l)^2
$$
regardless of $a,a'$ and therefore cancels. We obtain uniformly in the piece and frozen shift law
$$
      \frac1{Y^{1/2}}\int_I |B_{i,l}(u)|^2du \ll \eta^{1/4}.         \tag{3}
$$
This is the estimate used in [§5 of the rotation proof](CollatzRotation.md).
