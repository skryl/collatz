# Sparse Fourier lists for invariant labels at full resolution

Use the shortcut map $T(2n)=n,\ T(2n+1)=3n+2$ and its $b$-step odd count $P_b$. Put $e(\xi)=\exp(2\pi i\xi)$. We use the sparse-list estimate for **ordinary parity-count masks** of [Count spectra](CollatzCountSpectra.md) and [Fair pairs](CollatzFairPairProof.md), FP. We do not need any estimate on ternary digits.

**Theorem.** Fix $\epsilon>0$. For each sufficiently large integer $\ell$ there is a set $\mathcal A_\ell$ of at most $2^{\epsilon\ell}$ intervals of length $2^{-\ell}$ in $\mathbb R/\mathbb Z$ with the following property. Let $f$ have values in the unit ball of a complex Hilbert space, with $f(Tn)=f(n)$ on positive integers. Take any interval $I$ of $X$ consecutive positive integers, $X\ge 2^{10\ell}$, and write
$$
                 F(\xi)=X^{-1}\sum_{n\in I} f(n)e(-n\xi).
$$
Then, with $A_\ell$ the union of the intervals,
$$
       X\int_{\xi\notin A_\ell}\|F(\xi)\|^2\,d\xi
       +\sum_{\substack{0\le j<X\\j/X\notin A_\ell}}\|F(j/X)\|^2
                                 \le 2^{-c_\epsilon\ell}             \tag{1}
$$
for a constant $c_\epsilon>0$. The same proof holds for arbitrary tests
$$
        f(n)=h(T^k n,P_k(n)),\quad n\in I,\qquad \|h\|_\infty\le1,
$$
for the specific integer $8\ell\le k\le9\ell$ chosen below. This includes tests of all finite first-landing records below a threshold $R$ when the inputs exceed $2^kR$. In that case no earlier landing is possible, and one can recover the remaining record from the displayed data.

The main point is to replace the affine correction in many successive blocks by a smooth random rounding. The error operator from one such replacement followed by **either** type of block is small in a norm on odd progressions. This allows the exceptional blocks to be located arbitrarily, counting only their proportion.


## 1. Two block operators

Extend $T$ to the integers by the same formulas, and $h$ arbitrarily with norm at most one to integer first arguments. For bounded tests define
$$
     \|h\|_t=\sup_{\substack{s\text{ odd},\ c\in\mathbb Z\\r\ge0\text{ integral}}}
          \left(2^{-t}\sum_{0\le z<2^t}\|h(sz+c,r)\|^2\right)^{1/2}.
$$
Fix a large integer $b$ and put $\lambda_p=3^p2^{-b}$. Let $\eta$ have a nonnegative Schwartz density with Fourier transform supported on $[-1,1]$. For example normalize the absolute square of the inverse Fourier transform of a nonzero smooth function supported inside $[-1/2,1/2]$. Write
$$
     Uh(n,r)=h(T^b n,r+P_b(n)),\qquad
     Bh(n,r)=\mathbb E_\eta h(\lfloor\lambda_p n+\eta\rfloor,r+p),
                                      \quad p=P_b(n).
$$
For $t\ge b$ both operators have norm at most one from $\|\cdot\|_{t-b}$ to $\|\cdot\|_t$. Indeed after fixing the first $b$ bits of $z$ in the defining test, and fixing $\eta$, either output state is integral affine on the quotient with the same odd stride $s3^p$.

Write $E=U-B$. For $t\ge2b$ we claim that
$$
          \|EUh\|_t+\|EBh\|_t\ll b^{-1/4}\|h\|_{t-2b}.              \tag{2}
$$
To see this, on each such low word and rounding draw compare the two states at the end of block one. Their integer difference $c'$ is fixed independently of the quotient, and
$$
                       \mathbb E\sqrt{|c'|}\ll1.
$$
In fact it is bounded in absolute value by $1+|\eta|$ plus the nonnegative affine intercept of the exact orbit. With fair parities the square-root expectation of that intercept is bounded by iteration since its update is $F/2$ or $(3F+1)/2$ and $(1+\sqrt3)/(2\sqrt2)<1$.


The next $b$ bits give uniform residues for either input to block two. By FP (3) failure of equal counts and equal exact endpoints costs $O((1+\sqrt{|c'|})/\sqrt b)$ conditionally. The event is determined by the two low words and the draw, since at equal counts the two affine slopes at the end agree. This handles $EU$. For $EB$ use the same independent second draw on the two paths. When the second counts agree at $q$, the two rounded states agree except with probability at most $C\min(1,\lambda_q |c'|)$, since the fractional part of the draw has bounded density. This test again depends only on the two low words and the draws. Over the second low word the average of $\sqrt{\lambda_q}$ on the first path is $((1+\sqrt3)/(2\sqrt2))^b$ by the parity bijection. Thus in either comparison the total probability of failing to cancel is $O(b^{-1/2})$. On each failing pair of words and draws, the two outputs separately still have odd affine stride in the remaining $t-2b$ bits. Apply Jensen to the draws, bound the squared difference by twice each squared norm and use the definition of $\|h\|_{t-2b}$. This proves (2) with no dependence on the test.

## 2. Sparsifying a block and summing the exceptional terms

Fix a small $\delta\in(0,.001)$ to be chosen depending only on $\epsilon$. For $p\le .52 b$ let $\widetilde M_p$ be the orthogonal projection of
$M_p(n)=\mathbf1_{P_b(n)=p}$ onto a common list of at most $2^{\delta b}$ frequencies of period $2^b$ given by Count spectra (1) at terminal twist zero. For other $p$ take $\widetilde M_p=0$. With $b$ sufficiently large,
$$
      \left\|\sum_{p=0}^b |M_p-\widetilde M_p|\right\|_{L^2(\mathbb Z/2^b)}
                                    \le 2^{-c_\delta b}.              \tag{3}
$$
Indeed take the parameter $u$ of that result a sufficiently small fixed fraction of $b$, then use the binomial tail for the omitted counts. We need only convergence to zero in (3).


Form $V$ by replacing each weight $M_p$ in $B$ by $\widetilde M_p$ in the sum of the $b+1$ rounding operators, and let $D=B-V$. Then
$\|Dh\|_t\le 2^{-c_\delta b}\|h\|_{t-b}$ for $t\ge b$. Indeed condition on the low word as in §1. The weights are now fixed and each summand still has odd stride on the quotient. Use the triangle inequality in the remaining bits and (3).

Take $a=\lceil8\ell/b\rceil$ and $k=ab$. Expand
$$
                           U^a=(V+D+E)^a
$$
in ordered products. Keep the terms with at most $\delta a$ occurrences of $D$ and $E$ together, calling their sum $G$. We have, for sufficiently large fixed $b$ depending on $\delta$,
$$
                  \|(U^a-G)h\|_k\le 2^{-a}\|h\|_\infty             \tag{4}
$$
for all large $a$. For the estimate only, expand $V=B-D$ in each discarded term. Write $d',e'$ for the numbers of $D,E$ after this expansion, so $d'+e'>\delta a$. Pair an $E$ with the next letter when that letter is $E$ or $B$, scanning from the left and removing the pair. At most $d'+1$ unpaired $E$ remain. Thus the number of pairs plus the number of $D$ is at least $(d'+e'-1)/2$. Each such pair or single $D$ has operator norm at most $\rho_b=o(1)$ between the indicated successive norms of §1, by (2), $EE=EU-EB$, and (3). Each other letter costs at most two. The number of expanded terms is at most $6^a$, so their total cost is at most $12^a\rho_b^{(\delta a-1)/2}$. This proves (4).


## 3. Fourier support of the retained terms

First take $h$ periodic in the first argument, with any finite period. A terminal mode $e(\xi m)$, in the representative interval $[-1/2,1/2)$, is sent by the rounding operation at count $p$ to a sum of modes
$$
                      e((\xi+j)\lambda_p n),\qquad |j|\le 2 .
$$
Indeed as a function of $v$ the expectation $\mathbb E e(\xi\lfloor v+\eta\rfloor)$ is the convolution of $e(\xi\lfloor v\rfloor)$ with the reflected density. The latter function before convolution is a unit-periodic function times $e(\xi v)$, so the Fourier support of the density gives the assertion. Multiplication by the weight adds a mask frequency. In $V$ each incoming interval of frequencies thus produces at most
$$
                         C(b+1) 2^{\delta b}
$$
new intervals of lengths at most $2^{-(1-.52\alpha)b}$ times the original length. We use signed representatives and split intervals at the wrap.

For $B$ the analogous bound uses $2^b$ mask frequencies and $\lambda_p\le 2^b$, so at most $C(b+1)2^{2b}$ intervals suffice, each with length at most $2^b$ times the previous one, splitting at all wraps. For $U$ use on the count-$p$ slice the period-$2^b$ multiplier
$$
                 M_p(n)e\big(\xi(T^b n-\lambda_p n)\big)
$$
against $e(\xi\lambda_p n)$, giving the same bound. Hence the same estimates with an absolute constant apply to either exceptional letter $E,D$. These operations are independent of the initial count $r$ in the state argument, since at every step we have included all $p$.

Starting from the whole frequency circle, for all retained terms together the estimates give at most
$$
          3^a(C(b+1))^a 2^{3\delta k}\le 2^{4\delta k}
$$
intervals for sufficiently large $b$, each of length at most
$$
             2^{-((1-.52\alpha)(1-\delta)-\delta)k}
                           \le 2^{-1.3\ell}.
$$
These sets are independent of $h$ and its period. Also $\|Gh\|_\infty\le2^{4k}\|h\|_\infty$ by the trivial bounds for the sums in each block, since each projected mask has supremum at most $2^b$.


## 4. Localization to the input interval

On the circle let $P$ be a smooth multiplier between zero and one, equal to one on the intervals of §3 and supported on $O(2^{4\delta k})$ cells of the $2^{-\ell}$ mesh, with derivatives of each fixed order $j$ bounded by $C_j2^{j\ell}$. For example take the indicator of the intervals thickened by $2^{-\ell}$ and convolve with a smooth probability kernel of radius $2^{-\ell-1}$. Take these cells for $\mathcal A_\ell$, including endpoints. Their number is at most $2^{\epsilon\ell}$ by making $\delta$ small enough.

Let $K$ on $\mathbb Z$ be the convolution kernel of $P$, with transform convention as in (1). By integration by parts
$$
      \sum_{|n|>2^{2\ell}}|K(n)|\ll_A 2^{-(A-2)\ell}
$$
for each fixed $A>2$. The sequence $g(n)=(Gh)(n,0)$ satisfies $K*g=g$. We proved this for periodic terminal tests by §3. For general bounded tests take pointwise periodic approximants without increasing their supremum. Dominated convergence for the finitely many operators involving rounding expectations and then for the absolutely summable kernel gives the same identity.

Put $f_*(n)=(U^ah)(n,0)$ on all integers so $f_*=f$ on $I$. For $n\in I$ at distance greater than $2^{2\ell}$ from either endpoint, the residual of $f\mathbf1_I$ under $1-P$ equals
$$
           [(1-P)((f_*-g)\mathbf1_I)]\,(n) + O(2^{-2\ell})
$$
in norm, by the kernel tail with $A=50$ and the global bound for $g$. For points outside $I$ and near its edges it is simpler to avoid any pointwise control of $g$.


In fact $\|K\|_1=O(2^{2\ell})$ since each coefficient has modulus at most one. On the $O(2^{2\ell})$ points near either edge, inside or outside, the normalized squared cost of the residual on $f\mathbf1_I$ is therefore $O(2^{6\ell}/X)$ in total. At more distant exterior points Young's inequality with the kernel tail gives an exponentially small normalized squared cost. Finally the operator $1-P$ has norm at most one on $\ell^2$, and by (4), covering the interval with complete periods of length $2^k$ in the testing norm,
$$
              X^{-1}\sum_{n\in I}\|f_*(n)-g(n)\|^2\le 2\cdot 2^{-2a}.
$$
This proves the integral estimate by Parseval. For the grid sum use the periodization of $K$ modulo $X$ on the interval itself, with multipliers $P(j/X)$. The edge estimate is unchanged. In the interior the additional wrapped terms on $f$ have size at most the kernel tail, so the same interior comparison with the nonperiodic residual applies. Discrete Parseval proves the remaining assertion in (1).


## 5. A quantitative version

For $\log(2+\ell)\le u\le \ell$ we can take the total number of intervals at most
$$
              \exp\left(C\sqrt{\ell u}\log^2(\mathrm e\ell/u)\right)    \tag{5}
$$
with error $C e^{-cu}$ in (1), for absolute positive constants. We continue to allow any test at a common horizon $k\in[8\ell,9\ell]$ specified below. Logs in bounds are natural. This also proves (1) by taking $u$ a small fixed fraction of $\ell$.

The idea is to refine only the exceptional $E$ blocks. A second cut by Fourier cost takes place **after** all the rounding decisions. For any fixed upper bound on $R=\ell/u$ the claim is trivial by taking all cells. We can thus take $R$ sufficiently large for every estimate below. Write $b_0$ for the largest power of two at most $R\log R$. We write $U_b,B_b,E_b$ for the operators of §1 with block length $b$.

### 5.1. Refinement

Write $b_j=2^{-j}b_0$ and let $J$ be the first index with $b_J\le\sqrt R$. Take $m=\lceil(8\ell-b_J)/b_0\rceil$, $k=mb_0+b_J$, so $m\le17u/\log R$. Begin with $m$ blocks $U_{b_0}$ followed by a single **fixed** final block $U_{b_J}$ that is never expanded. Take stages $j=0,\ldots,J-1$. At stage $j$ all still active letters have type $U_{b_j}$. Expand each as $B_{b_j}+E_{b_j}$, leaving older, longer $B$ letters unchanged. Discard terms containing more than
$$
                     K_j=\left\lfloor\frac{A u(1+A/\log R)^j}
                                                   {\log R}\right\rfloor
$$
new $E$ letters, where $A$ is a sufficiently large absolute constant. In each retained term expand the new $E$ as $U-B$ at that length, keeping the signs, and split every resulting $U_{b_j}$ into two $U_{b_{j+1}}$ letters. No expansion of $U_{b_J}$ is needed.


For the discard estimates, (2) holds with first length $b$ and following length $b'$ arbitrary, at cost $O((b')^{-1/4})$, since only the second length sets the fusion horizon and the contraction in the rounding comparison. Use also $E_b E_b=E_b U_b-E_b B_b$. Thus a term with $e$ new $E$ letters has norm from $\|\cdot\|_0$ to $\|\cdot\|_k$ at most $R^{-e/20}$ for all sufficiently large $R$. Indeed pair each $E$ with the next available letter as in §2. Every remaining unpaired position is $B$ or $U$ thanks to the fixed final block, so there are at least $e/2$ pairs, each with cost $O(R^{-1/8})$.


There are at most
$$
      4^{m+2\sum_{i<j} K_i}\le
               \exp\big(Cu(1+A/\log R)^j\big)
$$
expanded terms at the discard test in stage $j$, with $C$ independent of $A$. This counts the choices for each previous active block, using at most two new active blocks per $E$. Taking $A$ large enough, the total norm of all terms discarded at stage $j$ is at most $e^{-3u}$ since $(K_j+1)\log R>Au(1+A/\log R)^j$. Summing over $J=O(\log R)$ stages costs $O(e^{-2u})$.

Thus at cost $O(e^{-2u})$ in the testing norm we have at most $\exp(Cu)$ signed terms. Each term is a product of at most $Cu$ letters. There are at most $Cu/\log R$ letters at any one length, since $(1+A/\log R)^J$ is bounded by a constant depending only on $A$. The letters are $B_b$ for $b>b_J$ or exact $U_{b_J}$. The total length in exact letters is $O(u\sqrt R)$.

### 5.2. A simultaneous cutoff for all masks

For each $B_b$ use a decomposition into terms of integer costs $0\le q\le b$. The following three properties suffice.


1. The norm of the cost-$q$ term from $\|\cdot\|_{t-b}$ to $\|\cdot\|_t$ is at most $C e^{-c q}$ for absolute constants.
2. If $q<b$, the term uses only counts $p\le .52b$ and a periodic weight per count with at most
$$
                    \exp\big(C\sqrt{b(q+\log b)}\log^2 b\big)
$$
frequencies. Thus all corresponding intervals shrink by at least the rate of the good letters in §3.
3. The last term, at cost $b$, can use arbitrary counts and the full mask frequencies. Every weight in this construction has supremum at most $2^{b+1}$.

To obtain these properties approximate $B_b$ as in §2, now with a precision parameter $q$. For each $0\le q<b$ use the mask list in Count spectra (1) with parameter
$$
      \min\left(b,\left\lceil C'\sqrt{b(q+\log b)}\log b\right\rceil\right).
$$
At the cap $b$ we may simply use every mask frequency for the retained counts. In the other case the total projection error for the masks in $L^2$ summed over counts is $O(e^{-c q})$ by Count spectra (1) and Cauchy–Schwarz, taking $C'$ sufficiently large to absorb the polynomial factor in $b$. Discarded counts cost exponentially little in $b$. Thus the difference from $B_b$ in operator norm is $O(e^{-c q})$ by the argument after (3). Start with the approximation at zero as cost zero, then take successive differences, ending with $B_b$ itself as the final approximant. This gives the three properties.

Expand each retained product in these costs. Discard terms with total cost above $C_1u$ for a large enough absolute $C_1$. The added error in testing norm is $O(e^{-2u})$. Indeed for each original product the sum of operator-norm bounds multiplied by $e^{c\sum q/2}$ is at most
$(1+\sum_{q\ge0}C e^{-c q/2})^{Cu}$, and there were at most $\exp(Cu)$ products. The number of final terms is likewise $\exp(O(u))$ by counting compositions of the cost.


### 5.3. Final support

For the good letters the sum of the logarithms of the branch bounds of §3 is
$$
   \ll\log^2 R\sum_b\sum_{\text{letters at }b}\sqrt{b(q+\log b)}
                                    \ll \sqrt{\ell u}\log^2 R .
$$
For the $q$ part use Cauchy–Schwarz and $\sum b\le k,\ \sum q\le C_1u$. For the $\log b$ part use the per-length bound $Cu/\log R$ and geometric summation from $b_0\le R\log R$. The count and wrap choices are absorbed. The exceptional letters, consisting of exact $U_{b_J}$ and terms at cost $b$, have combined length $O(u\sqrt R+u)$, so they obey the same bound for branching and have total length $o(k)$ as $R\to\infty$. Thus the final intervals have length at most $2^{-1.3\ell}$ as before. Even counting all expanded products gives (5) up to an absolute factor in the exponent. The supremum of the retained sum is at most $2^{4k}$ for large enough $R$, by the weight bounds and the $\exp(O(u))$ term count.

Apply §4 verbatim using the total testing-norm error $O(e^{-2u})$ in place of (4). This proves (5).


## 6. Uniform operator form

Let $U_k h(n,r)=h(T^k n,r+P_k(n))$. For every $0<\delta<1/2$ and all sufficiently large integers $k$ there are a linear operator $G$ and a nonnegative $2^k$-periodic function $E_*$ such that
$$
       \sup_{\|h\|_\infty\le1,\ r\ge0}
                   \|U_k h(n,r)-Gh(n,r)\|\le E_*(n),\qquad
       \|E_*\|_{L^2(\mathbb Z/2^k)}
             \le 2^{-c\delta^2 k/\log^4(\mathrm e/\delta)}.          \tag{6}
$$
Here $r$ ranges over integers, periodic measures are normalized, and $c>0$ is absolute. Also $\|G\|_{\infty\to\infty}\le2^{\delta k}$. For every single frequency $\xi$, $G$ takes a test $h(n,r)=v_r e(\xi n)$ with bounded coefficients to a test on at most $2^{\delta k}$ frequencies, independent of $v_r,r$. More precisely the output frequencies have signed lifts obtained by affine maps of slope at most $2^{-.16k}$ in $\xi$, with at most $2^{\delta k}$ affine pieces on the signed unit interval. The same $G$ works on arbitrary bounded Hilbert-valued tests.

For the proof apply §5 with $k$ itself given, replacing $\ell$ by $\lfloor k/8\rfloor$, and use $m=\lfloor(k-b_J)/b_0\rfloor$ initial letters of length $b_0$. Split the remainder $k-mb_0\in[b_J,b_J+b_0)$ by its binary expansion. Use one fixed terminal $U$ block of length in $[b_J,2b_J)$ by adding any remainder below $b_J$ to a reserved $b_J$ portion. Enter the other powers of two as extra active letters at their own scales (at most one extra per scale), leaving any additional $b_J$ letter exact. At stages before they become active, these are just unexpanded $U$ letters. Pairing with these works by (2). This adds $O(\log R)=O(u)$ in the logarithm of all term counts and only $O(1)$ letters per scale. Thus the same proofs apply with absolute constants adjusted.


The estimates on discarded terms actually hold for periodic **pointwise majorants** with the same normalized $L^2$ bounds. To see this, for each single letter take its expansion into weighted transitions, drawing the rounding noise where required. For a paired letter $E_b U_{b'}$ or $E_b B_{b'}$ use the two paths and common draws of §1, deleting their two terms together whenever both output states and counts agree. Such agreement is determined by the low $b+b'$ bits. In $E_b E_{b'}$ use the difference of these two pairs of operators. For each resulting transition the scalar weight and its presence depend only on the low word and the draws. For fixed low word and draws the new integer state as a function of the remaining quotient always has odd affine stride, even when a mask is evaluated at an atypical count.

Majorize each discarded product by taking absolute weights **after** these deletions and replacing the final test by one. This gives a nonnegative periodic function of the first $k$ bits which works for all $h,r$. The bounds of §§1–2 on the individual norms still apply. Use the same failure probability in (2) and the sum of absolute errors in (3). At every stage condition on the low word of the current letter or pair before using the remaining bits. Sum these majorants in (4)'s and §5's discard arguments. Thus the error has a common envelope with normalized $L^2$ norm $O(e^{-c' u})$.

In §5.3 the same branch count works for affine pieces as the input frequency varies, by cutting the current signed interval at every wrap, maintaining one affine map on each surviving piece. The product of the slopes is at most $2^{-.16k}$ for sufficiently large $R$ by the same good and exceptional lengths. Also the supremum norm on **each good letter of cost $q$** is bounded by $(b+1)$ times twice the frequency count in §5.2, since its mask coefficients have modulus at most two. The crude bounds of §3 suffice on exceptional letters. The calculation of §5.3 therefore bounds both the total piece count and the supremum norm by $\exp(C\sqrt{k u}\log^2(\mathrm e k/u))$. Choose
$$
                     u=c_0\delta^2 k/\log^4(\mathrm e/\delta)
$$
for a sufficiently small absolute $c_0>0$. Both bounds become at most $2^{\delta k}$, proving (6).


## 7. Full resolution on arbitrary intervals

**Theorem 2.** For every $\epsilon>0$ and sufficiently large integer $X$, there is a universal list of at most $X^\epsilon$ intervals of length $1/X$ for which the left side of (1) is at most $X^{-c_\epsilon}$ for a constant $c_\epsilon>0$. The list works for every interval of $X$ consecutive positive integers and every invariant unit-ball label as above.

We prove the assertion using §§1–4 alone. The issue in passing to full resolution is that the total number of steps used below is larger than $\log_2 X$, so one cannot treat all low words as fresh. We cut off large affine corrections by keeping a sequence of counts. This gives a bound on the point probabilities at each intermediate height.

### 7.1. A version retaining counts

Fix a small precision $\delta>0$. Choose a sufficiently large **fixed** block length $b=b(\delta)$. For $k$ a multiple of $b$, let the exact operator $\mathcal U$ on a test $h$ read $k$ steps, appending to an auxiliary register the odd count on **each** successive $b$-step block. The register may already have entries. There is a fixed $\gamma=\gamma(\delta)>0$ and an approximant $\mathcal G$ with the following bounds for all large $k$.

* On every interval of $2^k$ inputs, for any fixed initial register, the normalized $L^2$ norm of $(\mathcal U-\mathcal G)h$ is at most $2^{-\gamma k}\|h\|_\infty$.
* The supremum norm of $\mathcal G$ is at most $2^{\delta k}$.
* On any finite trigonometric test with the same frequency list for all registers, every terminal frequency in the signed unit interval gives at most $2^{\delta k}$ affine pieces as in §6. Each piece carries a specified sequence of appended counts. Its slope is **exactly** $2^{-k}3^p$ where $p$ is their sum.

Indeed, use §2 with its small parameter a sufficiently small absolute multiple of $\delta$, taking $k/b$ blocks. In (2) the two contributions cancel with both counts matched separately. All other estimates on the progression norms hold with the initial register in place of $r$. This proves the first assertion by (4).


In fact the first bound is valid for the pointwise supremum over all initial registers and all $\|h\|_\infty\le1$ inside the norm. Use the absolute-weight majorants after pair cancellations as in §6. Equivalently one can take as test the sequence of unit vectors encoding all final states and registers in the supremum-dual norm on signed measures, i.e. the $\ell^1$ norm on those vectors. The estimates of §§1–2 use only the triangle inequality in that target space.

For the other assertions count each mask frequency and count separately as in §3. Each good letter costs at most $C(b+1)2^{\delta' b}$ in supremum norm and branching, where $\delta'$ is §2's parameter. Exceptional letters cost at most $C(b+1)2^{2b}$ in either bound, and there are at most $\delta' k/b$ of them. This proves both assertions including the slope formula. In particular with an extra terminal test on the sequence of counts, one may simply omit the pieces failing that test. All bounds in this subsection are independent of the number of register possibilities.

### 7.2. Choosing the stages

Put $\alpha=\log_2 3$, $d=1-\alpha/2$. Let $x=\log_2 X$, $0<a<\min(.01,\epsilon/10)$. Fix a sufficiently large integer $s$ and put
$$
                   \lambda=(1-2a)/(ds)<a/4 .
$$
Use $s$ successive stages, with parameters $\delta_i,\gamma_i,b_i$ as in §7.1 and $k_i=b_i\lfloor\lambda x/b_i\rfloor$. Take all $\delta_i$ small enough and decreasing so fast that
$$
       \sum_i\delta_i k_i\le ax/100,\qquad
       \sum_{j>i}\delta_j k_j\le\gamma_i k_i/4                   \tag{7}
$$
for all sufficiently large $x$. This is possible by choosing the parameters from first to last, since $s$ is fixed.


Choose a fixed $\eta>0$ with $\alpha\eta<d/2$ and $\alpha\eta s\lambda<a/4$. Put $\zeta_i=i\zeta$ for $0\le i\le s$, choosing $\zeta>0$ so small that
$$
     \zeta_s x < \min(ax/4,\ \gamma_i k_i/4,\ \eta^2 k_i/4)
$$
for every $i$ and all large $x$.

Start each stage with an empty register, append the $k_i/b_i$ counts and test those counts before discarding the register. Accept the stage when both conditions hold.

* The stage total $p_i$ satisfies $|p_i-k_i/2|\le\eta k_i$.
* For every suffix of the stage made up of whole $b_i$-blocks with total length $t$ and total odd count $p'$, one has $\alpha p'-t\le\zeta_i x$.

More precisely, given a test $h$ depending only on the output state, multiply it by this indicator in the output register and use the resulting test in §7.1. Denote the resulting exact and approximate operators on $h$ by $U_i^*$ and $G_i^*$. Over a complete period of $2^{k_i}$ integer inputs the probability of rejection by the exact operator is at most
$$
                        2e^{-2\eta^2 k_i}+k_i 2^{-\zeta_i x},             \tag{8}
$$
by Hoeffding's inequality for the total and the first moment $\mathbb E3^{p'}2^{-t}=1$ on each suffix, using the parity bijection.

### 7.3. Transport to a stage

For $n$ with all previous stages accepted let $K=\sum_{j<i} k_j$, $p=\sum_{j<i}p_j$, $\lambda'=3^p2^{-K}$. The exact state at stage $i$ has the form
$$
                    m=T^K n=\lambda' n+F,\qquad
                    0\le F\ll x 2^{\zeta_{i-1}x}.
$$
Indeed the intercept is the sum over odd steps of half the slope of the suffix following that step. Each such suffix has one possible partial block of bounded length, a suffix of whole blocks within one stage and subsequent complete stages of slope at most one. The assertion includes $i=1$ with $K=0$.

Every prefix consisting of whole accepted stages has slope at most one and at least $2^{-x+1.7ax}$ by the first acceptance condition. In particular $\lambda' X\gg 2^{k_i}$. For each possible $p$ and each $I$ of length $X$, the states $m$ therefore lie in an interval of length $O(\lambda' X)$, with at most $O(x2^{\zeta_{i-1}x}/\lambda')$ preimages for each $m$. By summing over $O(x)$ possible values of $p$, for every nonnegative periodic function $H$ of period $2^{k_i}$,
$$
    \frac1X\sum_{\substack{n\in I\\ \text{all stages before }i\text{ accepted}}}
         H(T^K n)
    \ll x^2 2^{\zeta_{i-1}x}\,
                \frac1{2^{k_i}}\sum_{m=0}^{2^{k_i}-1}H(m).             \tag{9}
$$
In particular this estimate requires no assumption of new randomness conditional on acceptance. Applying it to (8) and summing over the first rejected stage gives $O(2^{-c x})$ for the fraction of inputs with any rejection, since $\zeta_i-\zeta_{i-1}=\zeta>0$.

### 7.4. Telescoping and localization

Extend $f$ boundedly to the integers as before. We have $U_1^*\cdots U_s^* f=f$ on the positive integers except when a rejection occurs, in which case the product vanishes. Put $g=G_1^*\cdots G_s^* f$. In the telescoping sum take the exact prefix before stage $i$ and the approximate suffix after it. The normalized $L^2(I)$ norm of this term is
$$
  \ll x 2^{\zeta_{i-1}x/2} 2^{-\gamma_i k_i}
                    2^{\sum_{j>i}\delta_j k_j}
$$
by (9) applied to the squared majorant in §7.1 and by the supremum bounds there. By (7), summing gives $\|f-g\|_{L^2(I)}\ll 2^{-c'x}$ with positive $c'$ depending on $\epsilon$ only.

We have $\|g\|_\infty\le 2^{ax/100}$. For periodic terminal inputs the accepted Fourier branches have at most $2^{ax/100}$ pieces over the entire signed frequency interval, by (7). The slope on every piece is at most $2^{-x+2.4ax}$ by the first acceptance condition summed over all stages. Use §4's smooth cutoff on the images of these pieces with mesh $h=2^{-x+4ax}$. Its support is covered by $O(2^{ax/100})$ intervals of width $O(h)$, hence by fewer than $X^\epsilon$ intervals of length $1/X$. The same cutoff works for all bounded inputs by the pointwise periodic approximation in §4.

In the notation of that section, integration by parts gives
$$
       |K(n)|\ll_A 2^{ax/100}h(1+|n|h)^{-A}.
$$
Take the edge width $Z=2^{x-2ax}$. Then $\|K\|_1\ll 2^{ax/100}$ and the kernel tail beyond $Z$ is $O_A(2^{ax/100}(Zh)^{1-A})$. With $A=5$ this tail absorbs the supremum bound for $g$. The normalized squared edge cost is $O((Z/X)2^{2ax/100})$. These estimates and the normalized $L^2$ error give both assertions in (1) by exactly the interior, exterior and periodization comparisons of §4. This proves Theorem 2.
