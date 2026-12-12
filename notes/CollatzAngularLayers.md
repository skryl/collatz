# A multiscale estimate for actual misses above critical width

We use [angular concentration](CollatzAngularConcentration.md), abbreviated AC, and retain the notation $x=\log_2 X$, $A=\log_2 D/\sqrt x$. For every fixed $0<\zeta<1/20$ and binary invariant labels of natural mean $0<h<1$,
$$
       -\log M_X(D)\sim\frac{\rho_h}{\kappa-\alpha} A
       \quad\text{whenever}\quad
                A\to\infty,\qquad A\le(\log x)^{\zeta}.              \tag{1}
$$
Thus for every $0<c_h<\rho_h/(\kappa-\alpha)$ we have
$$
 M_X(D)\ll_{f,\zeta}\exp(-c_h\min\{A,(\log x)^{\zeta}\}).
$$
The proof gives AC (1) with arbitrary
$$
        0<\delta<1/20,\qquad 0<c<(.05-\delta)/2.                   \tag{2}
$$
It uses signed comparisons with a resolution-dependent test, a bound on the number of label changes, and sampling without replacement. Only logarithmic accuracy is required in the final comparison. No conclusion of vanishing misses at a fixed critical width follows.

Fix parameters
$$
 \zeta<\delta<\gamma<.05,\qquad
        \gamma/.85<\theta<1/17,\qquad
           4/17<\tau<(1-\theta)/4,
$$
which exist since $.05/.85=1/17$. Use $c$ as in (2).

## 1. Sign products on blocks adapted to the lag

In AC §1 now take
$$
   k^{.6}\le j\le k/100,\qquad
   U_0=k^{(1+\theta)/2},\quad H=2^{dk-U_0},\qquad
   b_j=C k^{\theta/2}/\sqrt j
$$
for a sufficiently large absolute $C$. All off-diagonal sign-product sums have magnitude at most $k b_j$ outside joint probability $O(e^{-c_1 k^\theta})$. We give the changes to AC §1.1.

Use $B=2^{k^\theta}$ as the simultaneous bound on multipliers and intercepts, and $U_0$ on centered counts. The exceptional probability is $O(e^{-c_2 k^\theta})$ by the same moment and binomial estimates.

For equal shifts the two paths overlap on the common clock from time $p$ to $k$, where $p=\alpha j+O(1)$ is the lag in binary dates. Partition the full overlap into blocks of integer lengths $r\asymp j/100$ with $r\le j/50$. At every such start $l\ge p$ the charge gap is $g=dj+O(U_0)$, so
$$
                           2^r\le 3^g\le 2^l.
$$
The lower bound uses $U_0=o(j)$. The upper bound already holds at the start of overlap since $d<1$. The lattice count in AC §1.1 now costs $O(k^2B^2 2^{-2r})$ for each pair of words. Hoeffding at a block threshold $C_1\sqrt{r k^\theta}$ for the absolute sign-product sum absorbs the factor $k^2B^2$ for sufficiently large $C_1$, with error $O(e^{-c_3 k^\theta})$ after summing over blocks. The total absolute sum is therefore at most $O(k k^{\theta/2}/\sqrt j)$ on this event.

For different shifts we use deterministic dates. On conditioning on the common continuous input $u$, the two starts are independent on intervals of lengths $O(H)$ with atom bounds $O(1/H)$. Consider a path at local time $t$, odd count $q$ and depth $w=t-\alpha q$. If
$$
               0\le w\le\log_2 H-r-1,
$$
a prescribed next word of length $r$, together with this count and intercept at most $B$ at time $t$, costs $O(B^2 2^{-r})$. Indeed the current endpoints lie in an interval of length $O(H2^{-w}+B)$, and the word fixes one residue modulo $2^r$. Each possible endpoint determines the initial state within an interval of length $O(B2^w)$ by the affine formula. Multiplication proves the bound.

Drop $O(C_2 U_0)$ times at each end of the common overlap for a large fixed constant $C_2$. Starting after the initial omission, let $R$ be the number of steps still available through the original end of the overlap. While $R\ge C_2 U_0$, take a block of length $r=\lfloor d R/4\rfloor$. There are $O(\log k)$ such blocks, and $\sum\sqrt r=O(\sqrt k)$ by geometric decrease. At a block start each local date satisfies $C_2 U_0\le t\le k-R$. Since $w=dt+O(U_0)$ on the good count event, the displayed depth bounds hold. The two-word cost is $O(k^2B^4 2^{-2r})$ after summing counts. This is a bound before conditioning on any global good event. Thus Hoeffding with the same block threshold, enlarging $C_1$ as needed, gives total sign-product sum of magnitude $O(U_0)$ including omissions. This proves the claimed bracket bound.

By Markov discard shift pairs of probability $O(e^{-c_4 k^\theta})$ and bound the conditional bracket failure probability by $e^{-c_4 k^\theta}$ for the rest. For such a pair write $X_1,X_2,X_3,X_4$ for the four normalized counts $(2Q_k-k)/\sqrt k$ in the order of AC §1.

### 1.1. A comparison summing the matched masks

Write $U$ for a normalized independent binomial, and let $1\le n\le k^{.12}$. Take smooth functions $F_r$ indexed by any finite set of integers, with
$$
 \operatorname{supp} F_r\subseteq\{v: |nv-r|\le4\},\qquad
                 |F_r^{(a)}|\ll n^a\quad(0\le a\le4).
$$
For $n=1$ we also allow $O(\log k)$ functions with the derivative bounds alone. Put
$$
 M_r=F_r-\mathbb E F_r(U),\qquad L(v,w)=\sum_r M_r(v)M_r(w),
 \qquad G(X)=L(X_1,X_3)L(X_2,X_4).
$$
The complete-period estimate needed here is
$$
                    |\mathbb E G(X)|\ll b_j(1+\log k)^2 .    \tag{3}
$$
For independent binomials the expectation is zero. Stop the normalized martingale before the predictable covariance would exceed $(1+10 b_j)I$, and add a centered Gaussian $V$ at the end with covariance the unused budget, as in AC §1.2. Denote the stopped vector by $X^*$. Off the bracket exception we have $X=X^*$ and the unused covariance has norm $O(b_j)$. For smooth tests with fourth derivatives $O(n^4)$ the expectation at $X^*+V$ agrees with that at the centered normal of covariance $(1+10 b_j)I$ to within $O(k^{-1}n^4)$ by the smoothing argument of AC §1.2 carried through one additional order. Indeed the increments are conditionally symmetric, so their third-order terms agree with those of the Gaussian replacement, namely zero. The sum of fourth moments is $O(k^{-1})$. We have $k^{-1}n^4\le k^{-.52}=o(b_j)$ and $b_j n^2\ll k^{-.03}$ by $j\ge k^{.6}$ and $\theta<1/17$. The identical argument applies to four independent normalized binomials.

For $n>1$ each mean $\mathbb E F_r(U)$ is $O(1/n)$ by the binomial atom bound, and their absolute values have bounded sum by finite overlap. Thus for every partial derivative of order $a\le4$, including $a=0$,
$$
 |\partial^a L(v,w)|
           \ll n^a(\mathbf1_{\{|v-w|\le8/n\}}+1/n).
$$
In particular $G$ has the required fourth derivative bound. For either original vector, the event that $|X_1-X_3|\le 12/n$ has probability $O(1/n)$, likewise for the other pair, and the simultaneous event has probability $O(1/n^2)$.
Indeed, off the bracket exception $\|V\|_\infty>1/n$ costs $O(e^{-c_1 /(b_j n^2)})$ conditionally. Use smooth majorants for the augmented vector's corresponding differences at width $14/n$, supported within $16/n$ and with fourth derivatives $O(n^4)$. The independent Gaussian bounds apply with error $O(k^{-1}n^4)=o(1/n^2)$.

It follows that adding the unused Gaussian changes the expectation of $G$ by $O(b_j)$. To see this, expand to first order at the stopped vector off the bracket exception. The linear term has conditional mean zero. For $\|V\|_\infty\le1/n$ the second-order error is bounded by a constant times
$$
 \|V\|_\infty^2 n^2
  \prod_{(i,j)=(1,3),(2,4)}(\mathbf1_{\{|X_i-X_j|\le12/n\}}+1/n).
$$
Use the conditional Gaussian second moment and the just proved bounds. The remaining Gaussian tail and the bracket exception cost less by the bounded tests and the Gaussian moment bounds. Applying this to both vectors gives (3). For $n=1$ all derivatives through order four are $O((1+\log k)^2)$ and the same argument works directly without the small-difference tests.

## 2. A sparse decomposition of the lower labels

In AC §2 use
$$
 \eta=.15,\qquad a=.10,\qquad b_0=\delta,\qquad
 k=\lfloor y^{1-\eta}\rfloor,\quad S=\lfloor k/100\rfloor .
$$
Take $N=2^l$ with $l=\lfloor .12\log_2 k\rfloor$. Fix a smooth nondecreasing function $F$ equal to zero on $(-\infty,0]$ and one on $[1,\infty)$. For the standardized variable $v=(2q-k)/\sqrt k$, use a partition of unity on $|v|\le\log k$ with weights
$$
            W_i(v)=F(Nv-i)-F(Nv-i-1),\qquad
                         |i|\le I=\lceil N\log k\rceil+3 .
$$

For $|i|\le I$ take $q_i=\lceil(k+(i+2)\sqrt k/N)/2\rceil$, so $q_i\ge q$ whenever this weight is positive. For large $k$ these representatives are strictly increasing. Define for $u>0$
$$
 \ell_i(u)=f(\lfloor3^{q_i}2^{-k}u\rfloor)\quad (|i|\le I),\qquad
 \ell_i(u)=0\quad (|i|>I),\qquad
 \Delta_i=\ell_i-\ell_{i-1}.
$$
For $u_j$ of AC §2 and $v_j=(2Q_k(\lfloor u_j\rfloor)-k)/\sqrt k$ put
$$
                 Z_j=\sum_i (W_i(v_j)-\mathbb E W_i(U))\ell_i(u_j).
$$
The bin replacements in AC §3.1 work with these weights. On the central range each $q$ has at most two active representatives, each with $0\le q_i-q\ll\sqrt k/N$. Thus the two pair tests of that proof still use only the fractional part and the first $2k$ integer digits, with combined failure probability $O(1/N)$ for each comparison, uniformly for fixed fractional part. The omitted binomial tail is smaller.

For $t=0,\ldots,l$ let $n=2^t$, $r_t(i)=\lfloor i n/N\rfloor$, and define
$$
 F_{t,r}(v)=F(nv-r)-\begin{cases}
       F((n/2)v-\lfloor r/2\rfloor)& t\ge1,\\
       0&t=0 .
 \end{cases}
$$
Take $r$ over the images of $-I\le i\le I+1$. These functions meet the hypotheses in §1.1. With $M_{t,r}$ their centered versions, put
$$
 C_{t,r}(u)=\sum_{i:r_t(i)=r}\Delta_i(u),\qquad
 Z_{j,t}=\sum_r M_{t,r}(v_j) C_{t,r}(u_j).
$$
The sum for each $C_{t,r}$ telescopes over an interval, so $|C_{t,r}|\le1$. By telescoping in $t$ and then summing by parts in $i$ we have $Z_j=\sum_t Z_{j,t}$. Also $|Z_{j,t}|\le C_2$ for an absolute constant. At $t\ge1$ this follows from bounded overlap before centering, and at $t=0$ it follows from summation by parts because $F(v-r)$ is nonincreasing in $r$ with variation at most one.

### 2.1. A bound using only the first three blocks of digits

Uniformly in $t$ we have
$$
             \sum_r |C_{t,r}(u)|^2\le W(u),\qquad
             \mathbb E W(u)^2\ll(1+\log k)^2,                    \tag{4}
$$
where $W$ depends only on the fractional part and first $3k$ integer bits of $u$. The expectation uses fair bits for every fixed fractional part. To prove this, note that the sum is bounded by the number of nonzero $\Delta_i$. We compare all representative states at once.

On revealing the fractional part and first $k$ bits, the states are $3^{q_i}w+b_i$, where $w$ carries the fresh suffix bits. The initial normalized pair offsets have magnitude at most two by the rounding formula. Continue on these bits, with charges starting at $q_i$. Write $K_r$ for the number of distinct charged classes after $r$ more steps. First,
$$
                      \mathbb E K_k^2\ll (1+\log k)^2 .
$$
Indeed the [fair pair estimate](CollatzFairPairProof.md) on each adjacent pair and summation of the gaps give $\mathbb E K_{\lfloor k/2\rfloor}\ll1+\log k$, since the initial span is $O(\sqrt k\log k)$ and the list length is $O(N\log k)$. At that half date, except on probability $O(k^{-5})$, the span remains $O(\sqrt k\log k)$ and all normalized offsets have magnitude at most $k^{20}$ by the marginal binomial tails and the square-root moment bound summed over pairs. Sort the current representatives by charge. Conditional expected $K_k$ is then $O(1+\log k)$ by the same adjacency estimate, with at most $O(\sqrt{\log k}/\sqrt k)$ extra cost per pair for the polynomial offsets. Use $K_k^2\le K_{\lfloor k/2\rfloor}K_k$ on these prefixes and the trivial list bound otherwise.

Next mark the event that some pair ties in charge by date $k$ and is still distinct in charged classes at $2k$. With probability $1-O(k^{-5})$ all offsets through date $k$ have magnitude at most $k^{20}$, by the same moment argument. At the first tie of each pair with offset within this bound the conditional probability of surviving to $2k$ is $O(\sqrt{\log k}/\sqrt k)$ by the pair estimate. Thus the marked event costs $O(k^{-5}+(N\log k)^2\sqrt{\log k}/\sqrt k)$, by conditioning only at the tie.

Unless marked, take one index per consecutive constant run of labels in the original list. Every two consecutive selected labels differ. Their charges cannot have tied by date $k$, since equality of the affine states at $2k$ would force equal labels by invariance. Hence the selected charges are strictly increasing at date $k$ and the number of runs is at most $K_k$. This deterministic argument does not require the choice of runs to be prefix measurable. Take $W=K_k+2$ off the marked event and $W=2I+2$ on it, allowing both end contributions. All tests use at most $3k$ digits since differences after ordering cancel the common slope on the remaining suffix. The marked contribution to $\mathbb E W^2$ is bounded since $4\cdot .12<1/2$. This proves (4).

## 3. Averaging over many groups

For each fixed $t$, let $B_1,\ldots,B_m$ be separated groups as in AC §2, with $m\le y^\gamma$. We claim
$$
 \int\prod_{a'=1}^m\left(\frac1S\sum_{j\in B_{a'}}Z_{j,t}\right)^2 ds
                               \le k^{-\tau m}.                   \tag{5}
$$
Expand choosing two indices per group, still calling a group far when its selected indices differ by at least $k^{.6}$. Keep the indices fixed for now. In the linear variable $u$ of AC §2.1, each $u_j=\beta_j u$ on each angular interval. Translate by a common uniform $z\in[0,H]$ and restore all $C_{t,r}$ factors to their original arguments. The cost, summed over the angular intervals, is $O(e^{-k^{.49}})$. Indeed at each label the slope before taking integer parts is at most $2^{-dk+O(\sqrt k\log k)}$ times a bounded factor. The endpoint, logarithmic weight and label translation estimates of AC §2.2 therefore suffice even on summing $k^{O(m)}$ terms with bounded factors.

Apply Cauchy–Schwarz jointly over the $2m$ mask indices and the angular variable. The two squared norms to bound are
$$
 \int\prod_{j}\sum_r |C_{t,r}(u_j)|^2 ds,\qquad
 \int\sum_{(r_j)}
      \left|\mathbb E_z\prod_j M_{t,r_j}(v_j(u+z))\right|^2 ds ,   \tag{6}
$$
where the indices $j$ run over the selected occurrences with repetitions and $v_j(u+z)$ is evaluated using the fixed slope on that interval even when translating beyond its edge.

For the first integral bound by the product of the $W(u_j)$ in (4) and use full periods of length $2^{3k+\max p_j'}$ in $u$ with $p_j'$ as in AC. Within each group, conditional on the fractional part of $u$ and digits through the preceding group, each selected $u_j$ has fair first $3k$ bits given its fractional part. Indeed revealing up to $p_j'$ determines that fractional part and leaves the odd stride $3^j$ on the remaining bits. The separation by $50k$ indices leaves room for all these digits. Thus the two $W$ factors of that group have conditional expected product $O((1+\log k)^2)$ by Cauchy–Schwarz and (4). Multiply the bounds, integrating from last group backwards. As in AC §2.2 the complete-period upper bound for this nonnegative integrand costs only a constant over all angular intervals since the periods have length at most $2^{y/2}$. This proves the bound $(C_3(1+\log k)^2)^m$ for the first integral.

For the second integral expand with two shifts $z,z'$ and sum the mask indices first. This gives exactly the product of one $G$ from §1.1 per group, including repeated indices, since the two copies for each occurrence share that occurrence's mask index. Again we may bound by complete periods, applied to the nonnegative integrand **before** expansion.
For fixed shifts the complete-period average differs from the product of the single-group averages by $O(k^{O(m)}2^{-k})$. Indeed the mesh argument in AC §2.1 applies to each product of individual masks before summation, since their arguments change only at the same bounded number of jumps per unit interval. There are $k^{O(m)}$ choices of indices. Every $G$ is bounded by $C_4(1+\log k)^2$, and (3) holds for each far group off a set of shift pairs of probability $O(e^{-c_4 k^\theta})$. Since $m\le y^\gamma$ and $\gamma<.85\theta$, the errors and discarded pairs together cost $O(e^{-c_5 k^\theta})$. Writing $l_i$ for the two selected indices' distance in group $i$, the second integral in (6) is thus at most
$$
       (C_5(1+\log k)^2)^m\prod_{i:\ l_i\ge k^{.6}} b_{l_i}
                                  +O(e^{-c_5 k^\theta}).
$$
Take square roots in (6), then average the selected indices. Each group misses the far test with proportion $O(k^{-.4})$. The contribution per group from the far lags is
$$
       O\left(\frac1k\sum_{k^{.6}\le j\le k/100}
                   k^{\theta/4} j^{-1/4}\right)
                      =O(k^{-(1-\theta)/4}).
$$
Thus the left side of (5) is bounded by
$$
 \left(C_6(1+\log k)^2(k^{-(1-\theta)/4}+k^{-.4})\right)^m
                                       +O(e^{-c_6 k^\theta}).
$$
This implies (5) by the choice of $\tau$.

### 3.1. Sampling without replacement

Use the same families of $R\asymp y^\eta$ groups as in AC §2.3. In each family let $W_i'$ be the absolute value of the group average of $Z_{j,t}$ divided by $C_2$, so $0\le W_i'\le1$. Take
$$
         b_y=\frac{y^{-a}}{(1+\log y)^2},
           \qquad m=\lfloor y^\gamma\rfloor .
$$
Here $m\le b_yR/2$ eventually since $\eta-a=.05>\gamma$. Sample $m$ distinct groups uniformly in order without replacement. At a phase where the family average of $W_i'$ exceeds $b_y$, the conditional mean of the next sampled term after any history is at least $b_y/2$, since at most $m$ terms were removed.
Jensen and iteration show that the expected product of the $m$ sampled squares is at least $(b_y/2)^{2m}$. Integration and (5), taking $C_2\ge1$, bound the measure of all such phases by
$$
                     (4 b_y^{-2} k^{-\tau })^m .
$$
The base decays as a power since $\tau (1-\eta)>.20=2a$. The omitted fraction $O(S/y)$ is $o(y^{-a})$. The union over families and $O(\log y)$ levels proves AC (5) since $\gamma>b_0$.

By §2 the cost of one bin replacement is $O(1/N)$. As $.12(1-\eta)>a$, the elementary union bound of AC §3.2 for $\asymp y^{-a}R$ violations in a family of $R\asymp y^\eta$ indices gives exceptional measure $O(e^{-2 y^{b_0}})$. Explicitly, a family spaced by $\lceil5k\rceil$ indices has conditional failure probability $O(1/N)$ at each successive position, given the previous positions' tests, by the same fair-digit argument. Take a union over positions and over the polynomially many fixed counts as there. This proves AC (6) with these parameters. The factor $O(y^a)$ incurred by combining chunks is absorbed by reducing the constant in the exponent.

## 4. Summing and comparing

AC §4 now gives AC (9) with threshold $Y^{-c}$ in place of $Y^{-\eta/8}$. The Azuma exponent is
$$
                       2a-\eta-2c=.05-2c>b_0 .
$$
The error $O(Y^{\eta-(1-\eta)/4}\log Y)$ from coarse conditional means is smaller than this threshold. All other errors have the form $O(\exp(-c_7Y^{b_0}))$ or smaller after reducing $c_7>0$, apart from the negligible deterministic truncation of path probabilities. The iteration in AC §4.1 gives AC (1) with (2).
Take $B=(\log y)^{\zeta}$ in AC §5. The comparison to its (12) through selections of up to $5B^2$ coordinates applies because $B^2(\log\log y+B^8)=o(\log y)$, so the boxes still cost only $y^{o(1)}$. Likewise the Bonferroni error remains at most $e^{-B^2}$ for large $y$ by AC §5.2.

In AC §5.3 the integrated error per surviving factor, apart from a uniform $o_f(1)$ term, is now $O(\exp(-c_5(\log y)^{\delta}))$, which is $o(e^{-C_6B})$ for every fixed $C_6$. Clip about $1-h$ at radius $\epsilon_y=o_f(1)$ larger than the uniform error and independent of the surviving centers. For $K$ survivors, this bounds the clipped product between $(1-h)^{(1+\tau_y)K}$ and $(1-h)^{(1-\tau_y)K}$ with some $\tau_y=o_f(1)$, uniformly even when $K\epsilon_y$ is large. Averaging and using convexity and concavity respectively therefore gives, in place of AC (13),
$$
 Q_h^{1+\tau_y}-o(e^{-C_6B})
     \ \le\ \Pr(\text{all zero})\
     \le Q_h^{1-\tau_y}+o(e^{-C_6B}).
$$
Here $Q_h$ is the time-one all-zero Brownian probability of that sublist. The replacement of the survivors by those at time one and all truncation errors of AC §§5.2–5.3 are included in the displayed errors. The mesh refinements and arithmetic exceptional estimates of AC §5.4 still cost $o(e^{-C_6B})$ for every fixed $C_6$. Jensen gives $Q_h\ge e^{-O_{f,C}(B)}$ on these lists, so all additive errors are negligible on the logarithmic scale. Applying that section's final octave comparison with these two bounds and the rate on Brownian intervals proves (1).
