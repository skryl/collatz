# A necessary resonance for correlations under real dilations

Write $\mathcal S=\{2^u3^v:u,v\in\mathbb Z\}$, $\alpha=\log_2 3$. We use [Linear forms](CollatzLinearForms.md), LF, its extension [Affine tests](CollatzAffineTests.md), AT, and [Rotation profile](CollatzRotationProfile.md), RP. The labels $f_i$ are fixed bounded invariant Collatz labels, with natural means $h_i$.

**Resonance theorem.** Fix a bounded interval $I$ of positive length. Choose a uniform integer $n\in XI$, with $X\to\infty$. Take $m$ arguments
$$
               n_i=\lfloor \lambda_i n+X \tau_i\rfloor
$$
where the real parameters may vary subject to
$$
    0<c_0\le|\lambda_i|\le C_0,\quad |\tau_i|\le C_0,\qquad
           \lambda_i t+\tau_i>0\quad(t\in I^\circ).
$$
For any $\epsilon>0$ there exist $c>0,C>0$ such that for all large $X$,
$$
 \left|\mathbb E\prod_{i=1}^m f_i(n_i)-\prod_{i=1}^m h_i\right|
                 \ge\epsilon
 \quad\Longrightarrow\quad
 \exists i\ne j,\quad
 \left|\frac{\lambda_j}{\lambda_i}-2^u3^v\right|\le X^{-c},
 \quad |v|\le C\sqrt{\log X},\quad u,v\in\mathbb Z.                 \tag{1}
$$
Values at nonpositive arguments are immaterial under a bounded convention. Thus nonvanishing correlations require an exponentially accurate approximation in terms of the square of the ternary exponent. No generic-position hypothesis on higher linear relations is imposed.

## 1. A local torus comparison

Suppose a sequence violates (1), with $x=\log_2 X$ tending to infinity, in the sense that the left side holds but no fixed pair of constants in the conclusion works along any infinite subsequence. Such a sequence follows by diagonal selection if (1) fails. We may suppose all parameters converge.

After passing to subsequences, choose a maximal number of linearly independent integer rows $a_1,\dots,a_q$ in $m$ coordinates with
$$
                 |a_i|_\infty=2^{o(x)},\qquad
              |a_i\cdot\lambda|\le2^{-c_* x}
$$
for some fixed $c_*>0$, where $\lambda$ is the vector of slopes. The rows may vary. When there are none take $c_*=1$. Let $W$ be their real span and choose an $m\times r$ integer matrix $B$, $r=m-q$, with independent columns spanning $W^\perp$, with entries $2^{o(x)}$ in size. Solve a nonsingular minor and clear its determinant. We have $q<m$ and every row of $B$ is nonzero, since each coordinate of $\lambda$ is bounded away from zero, while its projection onto $W$ has magnitude $2^{-c_*x+o(x)}$ by the same minor estimate.

Fix $0<\sigma<c_*/4$. By maximality there is $\nu>0$ such that for all large $x$
$$
  a\in\mathbb Z^m\setminus W,\qquad |a|_\infty\le2^{\nu x}
                  \quad\Longrightarrow\quad
                         |a\cdot\lambda|>2^{-\sigma x/4}.          \tag{2}
$$
Indeed a counterexample for each $\nu=1/j$ along arbitrarily large $x$ would give an extra independent row by a further diagonal selection.

Fix a small constant $0<\Delta<1/10$. In applying (2) take $\sigma<\Delta/10$ and then choose
$$
            0<\eta<\min(\nu,\sigma,c_*)/(1000m).
$$
Let $\Delta x\le y\le x$ be a current height. For a uniform real $u$ on any interval of length $2^{\sigma x}$ with left endpoint $u_0$, and integer $1\le P\le 2\eta x$, compare the laws on the unit $m$-torus of
$$
         \lambda(u-u_0)/2^P,\qquad B\mathbf U/2^P,
            \qquad \mathbf U\text{ uniform on }[0,2^P)^r .
$$
There is a coupling under which the torus distance in each coordinate is $\le2^{-5\eta x}$ except on probability $o(1)$ uniformly in $P$. Indeed smooth both laws independently by addition of a vector with independent coordinates having Fejér kernel density of degree $M=\lfloor2^{10\eta x}\rfloor$ on the circle. The probability of a translation exceeding $2^{-5\eta x}/2$ in any coordinate is $O_m(2^{5\eta x}/M)$ by the elementary squared-sine formula. The Fourier coefficients of the unsmoothed second law are $\mathbf1_{a\in W}$. At frequencies $|a|_\infty\le M$ not in $W$, those of the first law are $O(2^{P+\sigma x/4-\sigma x})$ by (2) and integration. On $W$ their differences from one are $O(2^{\sigma x}M\,2^{-c_*x+o(x)})$. Both bounds sum to $o(1)$ over the listed frequencies by the choice of $\eta$. Hence the smoothed densities agree up to $o(1)$ in total variation. Coupling them and then using the conditional laws before smoothing proves the claim.

## 2. Transfer to joint parity words

Restrict first to a closed interval in $I^\circ$ on which all limiting affine arguments are positive. Such intervals exhaust $I$ up to endpoints. Take $w$ uniform there. As in AT, pass to the continuous inputs $\lfloor X L_i(w)\rfloor$ with $L_i(w)=\lambda_i w+\tau_i$. Indeed replacing $Xw$ by its integer part moves each argument by a bounded amount, and the marginal densities before flooring are $O(1/X)$, so use the fair pair estimate and a finite union over shifts. The initial angular normalization in LF §1 costs $o(1)$ by the same marginal argument at bounded dyadic exponents.

Use the angular comparison LF (3) with these $L_i$, common phase $b$, and $|j_i|=O(\sqrt x)$. Now take the descent fraction $\theta=d\eta/4$, $d=1-\alpha/2$. As in LF add a common integer to the indices, adjusting $b$, to make $j_i$ and $p_i=\lfloor b+\log_2 L_i(w)+\alpha j_i\rfloor$ nonnegative. We use a slightly larger common addition to ensure a positive delay after removing binary powers of the rows $B_i$, as detailed below.

On each piece of constant floors set $u=2^{y+b}w$ and split into complete intervals of length $2^{\sigma x}$ as in §1, discarding a negligible combined remainder. Use the one or two scalar shifts $z,z'$ of RP §2. In the first copy the starts for the parity experiment are
$$
            \left\lfloor3^{j_i}2^{-p_i}
                    (\lambda_i u+\lambda_i z+2^{y+b}\tau_i)\right\rfloor .
$$
Proceed to compare them with the expression with $\lambda_i u$ replaced by
$$
                           \lambda_i u_0+B_i\mathbf U .           \tag{3}
$$

Take $P=\lfloor\eta x\rfloor$. Under the coupling, (3) changes each input before flooring by at most $O(2^{-4\eta x})$ apart from an additive multiple of $2^{P-p_i}$, since $3^{j_i}2^{-p_i}$ is bounded above and below. The probability of a rounding disagreement modulo $2^{P-p_i}$ tends to zero by the bounded nonzero real derivative in $u$. Use the same coupling for the finite list in both copies, independent of the scalar shifts. Here $p_i=o(x)$, and the horizon $T_*=\lfloor\lfloor\theta y\rfloor/d\rfloor$ satisfies $T_*<P-p_i$ for large $x$. Therefore these parity words have the same limiting laws. Surrogate inputs are positive on the intervals used for large $x$ since $2^P\max_i\|B_i\|=2^{\eta x+o(x)}$ is negligible compared to $2^y$.

In the surrogate calculation let $e_i$ be the minimum binary valuation of the nonzero entries in $B_i$ and put $A_i=2^{-e_i}B_i$. Choose the common integer addition above of size $O(1+\sqrt x+\max e_i)=o(x)$ such that $p_i'=p_i-e_i\ge0$. The coefficients on $\mathbf U$ in the surrogate are $3^{j_i}2^{-p_i'}A_i$. These are not assumed bounded, but in every proportional pair the ratio of their sizes is bounded above and below by positive constants. Indeed the projection $\lambda'$ of $\lambda$ onto $W^\perp$ has components within $2^{-c_* x+o(x)}$ of $\lambda_i$. Every proportional row relation holds for $\lambda'$ as well, so ratios between proportional rows of $B$ stay bounded in both directions in absolute value.

## 3. The bracket under the surrogate law

Use LF §§2–3 and AT §3 on the common bits of $\mathbf U$, with delays $p_i'$. The additive constants in the inputs are arbitrary once the shifts are fixed.
The different-copy argument still works, since at fixed $\mathbf U$ the derivatives in the shifts are the **original** bounded nonzero derivatives. Marginal parity words are exactly fair by the fresh bits through the full required precision. Nonproportional rows therefore work by the minor argument of LF. For proportional rows with ratio outside $\mathcal S$, the proof in AT §3 uses only the bounded ratio of real derivative sizes just checked, the odd reduced integer rows of size $2^{o(x)}$, and the delays and initial indices $o(x)$. The congruence argument there allows arbitrary additive constants known on conditioning, since the fresh row is unchanged.

There is one additional case. Pass to subsequences to fix which pairs obey
$$
                      B_j=2^s3^v B_i .
$$
For such a pair $s=e_j-e_i$ and $A_j=3^v A_i$. Since $\lambda_j'/\lambda_i'=2^s3^v$, this ratio is within $2^{-c_*x+o(x)}$ of $\lambda_j/\lambda_i$. By our counterexample assumption
$$
                             |v|/\sqrt x\to\infty .
$$
At common date $l$ the effective powers of three in the two slopes have signed difference
$$
         v+j_j-j_i+q_j(l-p_j')-q_i(l-p_i').
$$
Here $j_j$ denotes the angular index for row $j$. Since $s+\alpha v=O(1)$, the delay difference is $p_j'-p_i'=\alpha(j_j-j_i+v)+O(1)$. By the marginal centered binomial maximal bound, the displayed signed difference is therefore
$$
                      d(v+j_j-j_i)+O_{\Pr}(\sqrt x)
$$
uniformly at common dates. Its absolute value exceeds $\sqrt x$ throughout with probability tending to one. Thus only the large-coefficient part of AT §3 is needed, with no visits to the equal-slope region to control. More precisely the reduced maximum coefficient exceeds $3^{\sqrt x}$ throughout off that event, and the initial $o(y)$ omissions there absorb its log-size since $|v|=o(x)$.

The characteristic-function argument thus gives the independent normal limit for the centered counts in one or two copies, uniformly over intervals and pieces. The coupling gives this limit for the actual starts as well. Consequently the empirical box estimate needed in LF §4 holds in the original scalar variable $u$ on the intervals of length $2^{\sigma x}$.

## 4. Concluding the inverse statement

The remaining steps of LF §4 now give LF (3) with the chosen $\theta$. In particular freezing lower profiles uses the original scalar $u$ and its actual translated arguments. Each affine derivative remains bounded above and below in absolute value. The original angular translations in the lower labels therefore cost $o(1)$ as in that proof. The height-$y$ crossing estimate uses *only* the one-dimensional marginal at that step, independently of the local torus comparison. The common integer addition and phase adjustment can be undone on both sides.

For fixed $\Delta$, iterate this comparison until the deterministic height first lies below $\Delta x$. Only finitely many steps depending on $\Delta,\theta$ are required, and one can stop immediately before that last step if necessary to keep the number deterministic along a subsequence. In either case the terminal height is between $\Delta x/2$ and $2\Delta x$ for large $x$. The summed normals in the scale of $\sqrt x$ are independent and have variances bounded above and bounded away from zero by absolute constants, by telescoping the descent lengths up to bounded rounding errors. As in LF §4 insert angular averages of length $\lfloor\epsilon'\sqrt x\rfloor$. This costs $O(\epsilon')$ uniformly for fixed $\Delta$. For fixed $\epsilon'>0$, the terminal rotation estimate RP (3) makes the integrated discrepancy tend to zero as $x\to\infty$ and then $\Delta\downarrow0$, since the ratio of the averaging length to the square root of the terminal height becomes arbitrarily large. Taking $\epsilon'\downarrow0$ proves convergence to the product of means on each interior interval and hence the whole of $I$. This contradicts the assumed discrepancy, proving (1).

## 5. Fixed slopes and exceptional dilations

For fixed slopes and no ratios in $\mathcal S$, a nonvanishing discrepancy along a sequence requires at least one positive ratio $t$ in the set
$$
 \mathcal E=\bigcup_{k=1}^{\infty}
 \left\{t>0:\
       |t-2^u3^v|<e^{-v^2/k}
       \ \text{for infinitely many distinct } (u,v)\right\}.
$$
Indeed the approximating exponents in (1) must be unbounded and the displayed tolerances follow after increasing $k$. The set has Hausdorff dimension zero. On each compact subinterval of the positive axis there are only boundedly many $u$ for each $v$ that can contribute for large $|v|$, and the radius powers of every positive order are summable. In particular algebraic ratios outside $\mathcal S$ give independence because these approximating rationals have numerator and denominator at most $e^{O(1+|v|)}$, and evaluation of the minimal polynomial gives a lower bound $e^{-O(1+|v|)}$ for their nonzero errors. The same holds outside $\mathcal E$ without any algebraicity assumption.

For a fixed pair with ratio outside $\mathcal S$, the absolute discrepancy has limit inferior zero even for a ratio in $\mathcal E$ and arbitrary allowed translations varying with $X$. Otherwise apply (1) at every sufficiently large $X=2^j$, reversing the ratio if needed with only constant changes in the tolerances. Approximants at neighboring $j$ must agree for large $j$, since distinct candidates have separation at least $e^{-O(\sqrt j)}$ by rational denominators whereas the errors are exponentially small in $j$. This would force the ratio itself to be in $\mathcal S$.

For binary $f$ with $0<h=h(f)<1$ this exceptional set is exact for the unshifted pair. Fix $t>0$, let $n$ be uniform on $[X,2X)$, and put
$$
          C_X(t)=\mathbb E f(n)f(\lfloor tn\rfloor)-h^2 .
$$
Then
$$
  \begin{array}{ll}
  C_X(t)\longrightarrow h(1-h)& t\in\mathcal S,\\
  C_X(t)\longrightarrow0&t\notin\mathcal S\cup\mathcal E,\\
  \liminf_X|C_X(t)|=0,\quad \limsup_X C_X(t)>0
                        &t\in\mathcal E\setminus\mathcal S .
  \end{array}                                                     \tag{4}
$$
For the remaining positive-correlation assertions, write $x=\log_2 X$. Replacing the integer by a continuous uniform input and normalizing both arguments onto the octave gives
$$
       C_X(t)+h^2=
           \int_0^1 g_x(s)g_x(s+\log_2 t)\,2^s\log2\,ds+o(1)
$$
as in §2. If $t\in\mathcal E$, take the approximants above and choose $x=v^2/(2k\log 2)$. Then $|\log_2 t-(u+\alpha v)|\ll_t 2^{-2x}$, so replacing $\log_2 t$ by $\alpha v$ costs $o(1)$ by counting the $O(2^x)$ jumps. For $t\in\mathcal S$ use its fixed exponents directly at all heights. The weight in this integral may be replaced by one to within $o(1)$. Indeed by RP (4) rotating both factors by any fixed number of multiples of $\alpha$ costs $o(1)$. Average over an arbitrarily long fixed finite list of consecutive rotations and then use equidistribution on the bounded piecewise smooth weight.
Now RP (1) gives $h(1-h)\operatorname{erfc}(d^{3/2}a)$ for the limiting covariance, where $a=\sqrt{2k\log 2}$ on the chosen sequence and $a=0$ for a fixed exact ratio. This proves (4). In particular the dimension-zero exceptions cannot all be dropped in a result that allows $0<h<1$. For each fixed $k$, the limsup of the indicated open intervals is a dense $G_\delta$ by density of the tails of the irrational rotation, and remains nonempty after removing the countable set $\mathcal S$.
