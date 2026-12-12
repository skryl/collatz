# A conditional variance bound for angular averages

Combine [Angular concentration](CollatzAngularConcentration.md), AC, and [Angular layers](CollatzAngularLayers.md), AL. We prove that the upper endpoint $1/20$ for the exponent in AL (1) can be raised to $1/14$. More explicitly for every $0<\zeta<1/14$ and every binary invariant success label with natural mean $0<h<1$,
$$
 -\log M_X(D)\sim\frac{\rho_h}{\kappa-\alpha} A
 \qquad(A\to\infty,\quad A\le(\log x)^\zeta),
 \qquad x=\log_2 X,\qquad A=\frac{\log_2 D}{\sqrt x}.                 \tag{1}
$$
The uniform exponential upper bound of AL holds with the same improved range. The key is an angular estimate on cells of a coarser dyadic partition, used to bound the variance before summing across scales.

## 1. Smoothing at a finer resolution

Keep the notation of AL §§1–3. Choose any small constant $0<\omega<.01$. Here we use the bracket bounds of AL §1 with $\theta=\omega$, lags $k^{.6}\le j\le k/100$, and
$$
                    2\le n\le k^{1/4-\omega},
                    \qquad j\ge n^4 k^{2\omega}.
$$
Then $b_j n^2\ll k^{-\omega/2}$. We claim that AL (3) continues to hold. The issue is that the global fourth-derivative loss $O(k^{-1}n^4)$ is too expensive at this resolution. We localize that loss.

For either four-count vector of AL §1.1 use the stopped martingale with unused Gaussian covariance. Let $Y_i$ denote its vector just after step $i$ augmented by the Gaussian with remaining covariance. There are $O(k)$ steps, and $Y_0$ has the centered independent normal law with the inflated variance $1+10 b_j$.
For either or both of the two differences $Y_{i,1}-Y_{i,3},Y_{i,2}-Y_{i,4}$, let $Q_m$ be the maximum, over $i$, choices of $m$ differences, and interval centers, of the probability that the chosen differences each lie in a prescribed interval of length $1/n$ ($m=1,2$). Here and below a supremum suffices. Enlarge each box smoothly by $1/n$ at each end, with total derivative of order $s$ bounded by $O(n^s)$ for $s\le4$.

Compare consecutive augmented evaluations of one such test as in AC §1.2. In the Taylor formula the base vector is the previous stopped martingale plus an independent Gaussian evaluated at the covariance remaining **after** the next increment, known before that increment. Write $D$ for the increment or for its Gaussian replacement. The fourth-order loss has integrand bounded by
$$
 C n^4 \|D\|^4
 \mathbf1_{\{\text{some point on the segment lies in the enlarged box}\}}.
$$
The increments have conditional fourth moments $O(k^{-2})$, and $\|D\|_\infty>1/n$ contributes exponentially little in $k^{1/2}$ even with this weight. Otherwise the base vector is in a box of side $7/n$ on the selected differences whenever the indicator is one. The base vector uses a fresh Gaussian independent of the choice of increment conditional on the past. The probability it lies in this last box is $O(Q_m)$, since adding the actual step, bounded by $1/\sqrt k$ coordinatewise, gives $Y_i$ and enlarges the box only by $O(1/n)$. Thus the error through any date is $O(k^{-1}n^4 Q_m)+O(e^{-c\sqrt k})$. Lower Taylor terms agree by conditional symmetry. Using the initial Gaussian and taking the supremum gives
$$
                      Q_m\ll n^{-m}+k^{-1}n^4 Q_m,
                      \qquad Q_m\ll n^{-m}.
$$
For the actual test $G$ of AL §1.1, the same localization uses the two factors $(\mathbf1_{|v-w|\le8/n}+1/n)$ bounding its fourth derivatives after division by $O(n^4)$. The $Q_m$ estimates thus reduce the accumulated error to $O(k^{-1}n^2)\ll b_j$. At the terminal date they give the same one- and two-difference bounds needed there for the unaugmented vector, since the added Gaussian exceeds $1/n$ only on probability $O(\exp(-c k^{\omega/2}))$ including the bracket exception. Removing the final Gaussian costs $O(b_j)$ by the centered Taylor argument of AL §1.1. This proves our claim.

## 2. Counting reversals

Use the smooth bins and telescoping levels of AL §2 with
$$
 N=2^{\lfloor(1/4-\omega)\log_2 k\rfloor}.
$$
We need AL (4) at this new resolution. The same argument gives $\mathbb E K_k^2\ll (1+\log k)^2$ for the number of charged classes after $k$ additional steps, since $N\sqrt{\log k}/\sqrt k\to0$.

Let $H$ count pairs of representatives whose charges tie by date $k$ but whose charged classes are distinct at date $2k$. Conditional on the bits through date $k$, any such tied pair has probability $O(\sqrt{\log k}/\sqrt k)$ of remaining distinct at date $2k$, provided both its charge gap at date $k$ is zero and its normalized offset there is polynomial. A pair that has tied earlier need not still have zero gap. We therefore use the unconditional estimate from its first tie, and a higher moment of $K_k$ to remove this dependence.
Indeed $\mathbb E H\ll (N\log k)^2\sqrt{\log k}/\sqrt k$ by the first-tie estimate of AL §2.1. For every fixed positive integer $p$, $\mathbb E K_k^p\ll_p (1+\log k)^p$. Split the first $k$ steps into $p$ nearly equal portions and bound $K_k^p$ by the product of the $p$ end counts, which are nonincreasing. At each portion start the span is $O_p(\sqrt k\log k)$ and normalized offsets polynomially bounded outside probability $O_p(k^{-p-5})$, using the same binomial tails and square-root estimate with sufficiently large polynomial. Given a good prefix, the expected count after one portion is $O_p(1+\log k)$ by the adjacency bound of AL. Keeping the prefix tests, integrate the product backwards, dropping each test after its use. The exceptional probability times the trivial list bound to power $p$ contributes $o(1)$. In particular by taking $p$ large in terms of $\omega$ and splitting at $K_k=k^\omega$,
$$
                     \mathbb E[K_k H]\ll_\omega 1.
$$

At any input let $R$ denote the number of runs of constant labels in the initial sorted list. Select one representative from each run in that order. Assign ranks in $1,\ldots,K_k$ to the charged classes at date $k$ in order of charge, breaking ties arbitrarily. Consecutive selected labels are different, so their ranks differ. Split consecutive disjoint pairs among the selected representatives into upward and downward pairs by rank, then group by the first rank as well. Two upward pairs in one group yield a reversal from the second member of the earlier pair to the first member of the later one, and two downward pairs yield a reversal from the first member of the earlier pair to the second member of the later one. In both cases the labels differ because all members sharing a rank have identical labels. Each counted reversal requires a charge tie by date $k$ and distinct classes at $2k$. The resulting pairs of indices are distinct.
Thus if $m_\nu$ are the sizes of these at most $2K_k$ groups,
$$
          \sum_\nu\binom{m_\nu}2\le H,\qquad
          \lfloor R/2\rfloor^2\le2K_k(2H+\lfloor R/2\rfloor).
$$
Hence $R^2\ll K_k^2+K_k H$. An absolute constant times $1+K_k+\sqrt{K_k H}$ now serves as $W$ in AL (4). It is determined by the fractional part and the first $3k$ bits. This proves the required second moment.

## 3. A conditional variance estimate

Recall that $E_y$ is the error after one angular descent in AC §3. Take $k=\lfloor y^{1-\eta}\rfloor$, $0<\eta<1$ fixed, and $J\ge y/100$. For the dyadic angular partition at $r_-=\lfloor y-100k\rfloor$,
$$
           \mathbb E[|E_y|^2\mid\mathcal F_{r_-}]
                         \ll_{\omega,\eta} k^{-1/4+2\omega}.        \tag{2}
$$
This is a pointwise bound on every cell.

Put $S=\lfloor k/100\rfloor$. Split the average over $J$ into consecutive chunks of lengths between $S/2$ and $S$. Use Jensen to work on one chunk. Translate the cell by the rotation at the chunk start. Split it at every wrap of an argument in this chunk. In the linear variable $u$ of AC §2 the combined length is comparable to $2^{100k}$, the conditional weight is $O(2^{-100k})$, and we have $O(k)$ intervals. Thus every nonnegative complete-period upper bound used below costs only an absolute factor, by covering the intervals and using periods at most $2^{4k}$. In particular the $O(1/N)$ bin errors for the two tests of AC §3.1 still hold on average over the whole cell, uniformly in the chosen index.
By boundedness the same error controls the square mean of the difference between the actual chunk error and its binned version. It suffices to consider the squared average of $Z_{i,t}$ at each telescoping level of AL §2, allowing a factor $O((1+\log k)^2)$ at the end. At $n=2^t>1$,
$$
                   \mathbb E_{\rm cell}|Z_{i,t}|
                             \ll 1/n+k^{-1/2}.                    \tag{3}
$$
Indeed condition first on the fractional part and $k$ bits of $u_i$ in the complete-period upper bound. For an interior $C_{t,r}$ in AL §2 the two labels in its telescoped difference have charge gap $O(1+\sqrt k/n)$ and bounded normalized offset. Their disagreement costs $O(1/n+k^{-1/2})$ by the pair test using the next $k$ digits. The sum of absolute mask coefficients is bounded. The two extreme coefficients, for which a zero boundary label is possible, have expectation smaller than every power of $k^{-1}$ by the binomial tail at $|v|\ge\log k-O(1)$. This proves (3) using an upper bound depending only on those digits.

For fixed $t$ in the expanded square consider a pair of indices at distance $j$. If $j<k^{.6}$, the trivial contribution from these pairs is $O(k^{-.4})$. If $j<n^4k^{2\omega}$, (3) and boundedness give total contribution
$$
                        O(n^3 k^{-1+2\omega})\ll k^{-1/4}.
$$
At $n=1$ use the trivial bound in the same calculation. For all other pairs apply AL §3 up to (6) with just one group. The translation cost remains negligible. The interval endpoints in $u$ cost $O(kH_0 2^{-100k})$ with the shift length $H_0=2^{dk-k^{(1+\omega)/2}}$, and the label translation estimate of AL costs $O(e^{-k^{.49}})$.
The first squared norm in AL (6) is $O((1+\log k)^2)$ by §2. For the other, apply the complete-period bound to the nonnegative integrand, then expand. The sign-product estimates of AL §1 and §1 above give $O((1+\log k)^2 b_j)$, including the case $n=1$ directly by AL. Multiplication of square roots and averaging in $j$ cost $O((1+\log k)^2 k^{-(1-\omega)/4})$. This proves (2), with room for the logarithmic factors.

## 4. Summation with bounded variance

Take
$$
              \eta=1/7,\quad a=1/14,\quad \theta=.09,\qquad
             0<\zeta<\delta<1/14.
$$
Fix $\gamma$ strictly between $\delta$ and $1/14$. The proof of AC (6) from AL §§1–3 still works at these parameters with $b_0=\delta$ and the **original** AL resolution $N=2^{\lfloor.12\log_2k\rfloor}$. Indeed the bracket test has $b_j n^2\ll k^{-.015}$, the fourth-derivative error is $O(k^{-.52})$, the moment exponent can be $\tau=.20<(1-\theta)/4$, and
$$
 \gamma<\min((1-\eta)\theta,\eta-a),\qquad
 2a<(1-\eta)\tau,\qquad a<.12(1-\eta).
$$
All sign and omitted-end estimates in AL §1 still apply since $(1+\theta)/2<.6$.

Use the clipped centered increments $Z_y^*$ of AC §4. Each conditional variance given its coarser cell is bounded by (2), since clipping toward zero does not increase a second moment, and the expectation onto the finer partition is a contraction on the cell. Read in reverse order within the classes there, the differences have magnitude $O(Y^{-1/14})$ and total conditional variance
$$
          \ll_{\omega} Y^{\eta-(1-\eta)(1/4-2\omega)}
                         \le Y^{-1/14+2\omega}
$$
for large $Y$. Conditioning further back on a preceding finer cell in the reversed list preserves the bound by the tower property. Thus for every $0<c<(1/14-\delta)/2$, choosing $\omega$ sufficiently small, the probability of exceeding $Y^{-c}$ in absolute value is $O(e^{-c_1 Y^\delta})$. For instance, for $|\lambda|\le Y^{1/14}/C$ with $C$ large, use $e^t\le1+t+t^2$ for $|t|\le1$ conditionally, obtaining a moment generating function at most $\exp(\lambda^2 Y^{-1/14+2\omega})$. Take $\lambda=\pm Y^{1/14-2\omega-c}/2$ and use Markov's inequality.

This replaces Azuma in AC §4. The accumulated coarser conditional means cost $O(Y^{-1/14}\log Y)$ and the remaining exceptional measures are covered by AC (6) as before. Thus AC (1) holds for
$$
             0<\delta<1/14,\qquad 0<c<(1/14-\delta)/2 .
$$
Finally apply AL §4 with $B=(\log y)^\zeta$. In that argument $B^2(\log\log y+B^8)=o(\log y)$ still holds, and the integrated errors in the terminal factors remain $o(e^{-C_6B})$ for every fixed $C_6$. This gives (1).
