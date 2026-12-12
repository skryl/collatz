# Adding three starts with finite deadlines

[Integer test](../formal/Collatz/AdditiveCompare.lean) · [Limit](../formal/Collatz/AdditiveMixed.lean) · [Representation theorem](../formal/Collatz/AdditiveDeadline.lean) · [Fourier estimate](../formal/Collatz/AdditiveFourier.lean) · [Independent checks](../checks/results/additive.txt) · [Plan 028](../plans/028-dilations-sums-and-coverage.md)

**Every sufficiently large integer is a sum of three positive starts that each reach 1 early.** The statement holds for a deadline any fixed number of standard deviations before the ordinary first-visit center. Lean proves a pointwise asymptotic for the number of ordered representations. It applies at every sufficiently large sum, with no averaging over the sum.

Write $C$ for ordinary Collatz and $T$ for the shortcut. Let $h$ be the natural density of starts reaching 1. For a prescribed sum $N$ put
$$
 X=N+1,\quad x=1+\lfloor\log_2 X\rfloor,\quad
 c=\frac3{2-\log_2 3},\qquad
 k_t=\max(0,\lfloor cx+t\sqrt{x}\rfloor).
$$
Let $A_t$ consist of the positive starts visiting 1 by $k_t$ ordinary steps, including time zero. Use the denominator
$$
 V_N=(N+1)(N+2)/2,
$$
the number of ordered **nonnegative** triples with sum $N$. A qualifying triple always has positive coordinates. For fixed real $t$ the [first limit](../formal/Collatz/AdditiveDeadline.lean) is
$$
 \frac{\#\{i+j+k=N:\ i,j,k\in A_t\}}{V_N}
        \longrightarrow \big(h\Phi(t/\sigma)\big)^3 ,
 \tag{1}
$$
where $\Phi$ is the standard normal distribution function and $\sigma^2$ is the ordinary variance per bit in the [clock law](CollatzGaussianClocks.md). The right side is positive since $h>0$. Separate offsets $t$ for the three summands give the product of the three individual limits.

## 1. A finite test of the conjecture

Put $v=\lfloor723x/100\rfloor$. Write $S_N$ for the number of positive ordered triples with sum $N$ for which the first two summands visit 1 by $k_0$ but the third has no visit by $v$. Lean proves
$$
 \frac{S_N}{V_N}\longrightarrow (h/2)^2(1-h).
 \tag{2}
$$
Thus each of the following conditions is equivalent to universal convergence.

* The limit in (1) at $t=0$ equals $1/8$.
* For every pair of natural numbers $d,L$ there is an $N\ge L$ with
$$
                 2dS_N<(N+1)(N+2).
 \tag{3}
$$

Indeed $h=1$ is [equivalent to Collatz](../formal/Collatz/MeanCoverage.lean). Since $h>0$, even a subsequence along which the left side of (2) tends to zero suffices. Neither condition has been established.

The [integer formula](../formal/Collatz/AdditiveInteger.lean) for $k_0$ is the largest $j\le8x$ with $4^j\le2^{3x}3^j$. Take logarithms and use $c<8$. The [executable count](../formal/Collatz/AdditiveCompare.lean) loops over $i,j$, sets $k=N-i-j$ when $i+j<N$, and uses the Boolean [ordinary visit test](../formal/Collatz/DeadlineCheck.lean). Only integer operations occur on the left of (3).

For example $S_{29}=1$. The exceptional triple is $(1,1,27)$, and both deadlines are 36. At $x=35$ the two deadlines first differ. For the sum $17423073281=1+2^{34}+243204096$, the last summand first visits 1 at time 253. It misses the center at 252 but meets the later deadline, so this triple contributes zero to $S_N$. Lean checks the boundary times. A finite miss can come from a convergent start.

## 2. Shift and dilation estimates

Here is the common input to both limits. Let $f_i$ be any family of functions from the nonnegative integers to $[0,1]$. Assume
$$
       \sup_i\frac1M\sum_{n<M}|f_i(Tn)-f_i(n)|\longrightarrow0.
 \tag{4}
$$
This holds for all labels invariant above a common finite threshold. It also holds for the indicators of hitting a fixed positive target with arbitrary deadlines in the ordinary, shortcut or odd-input clock. For the ordinary clock a shortcut step changes the required budget by at most two outside a finite set. The discrepancy is bounded by the mass of hits in a band of bounded width. The [uniform clock law](../formal/Collatz/ClockAllWidths.lean) and uniform continuity of the Gaussian distribution function make the [band mass](../formal/Collatz/AdditiveBoundary.lean) tend to zero uniformly in the deadline. The [step argument](../formal/Collatz/AdditiveClock.lean) treats all three clocks.

Say two arguments agree in mean if the analogue of (4) for those arguments holds. This property survives restriction to each fixed arithmetic progression by nonnegativity. Splitting into even and odd inputs gives stability under precomposition by $T$. Consequently $T^j n$ agrees in mean with $n$ for fixed $j$. For a fixed $r\ge0$, the fraction with $T^j n\ne T^j(n+r)$ becomes arbitrarily small by first taking $j$ large and then $M$ large, by the [fixed block merger](../formal/Collatz/BlockTail.lean). The triangle inequality gives agreement for $n+r$ and $n$.

Now $T(2n)=n$ and $T(2n+1)=3n+2$. Combining the shift and step estimates gives agreement for both $2n$ and $3n$ with $n$. Composition on fixed progressions gives the [dilation law](../formal/Collatz/AdditiveNear.lean)
$$
 \sup_i\sum_{n<M}|f_i(qn+r)-f_i(n)|=o(M)
 \quad(q=2^a3^b,\quad a,b,r\in\mathbb N\text{ fixed}).
 \tag{5}
$$
Conversely (5) gives (4) by the same even and odd formulas. The [Lean interface](../formal/Collatz/AdditiveRegular.lean) uses (5).

## 3. The uniform Fourier estimate

Write $\mu_{i,X}=X^{-1}\sum_{n<X}f_i(n)$. With $F(n)=f_i(n)-\mu_{i,X}$ and $P_M(z)=\sum_{n<M} F(n)z^n$, we have
$$
                 \sup_{i,\,|z|=1}|P_X(z)|=o(X).
 \tag{6}
$$
For invariant labels one can replace $\mu_{i,X}$ by the [natural mean](CollatzNaturalDensity.md) uniformly at a fixed threshold. For first visits one can use the [Gaussian approximation](../formal/Collatz/AdditiveTransition.lean) uniformly over all deadlines.

We first give the estimates near and far from $z=1$.

* The [prefix estimate](../formal/Collatz/AdditivePrefix.lean) gives $\sup_{M\le X,i}|P_M(1)|=o(X)$. Indeed average (5) over the $q$ residues to compare means at lengths $qM$ and $M$. Ratios of the allowed $q$ form a dense set. A fixed finite grid of ratios compares means at all lengths within one octave with arbitrarily small error. Iterate over a fixed number of octaves and use $|F|\le1$ for shorter prefixes. By [summation by parts](../formal/Collatz/AdditiveSlow.lean),
$$
 |P_X(z)|\le (1+X|1-z|)\max_{M\le X}|P_M(1)|.
$$
This suffices when $X|1-z|$ stays bounded.
* Subtract $zP_X(z)$ and shift the summation index. Then $|1-z|\,|P_X(z)|\le2+\sum_{n<X}|F(n+1)-F(n)|$. This suffices when $|1-z|$ is bounded below.

For the remaining frequencies fix $\delta>0$, choose an integer $m$ with $m\delta^2>2$, and take $m$ distinct allowed dilations $q$ in $[Q/(1+\delta),Q]$. Such a [set $S$](../formal/Collatz/AdditivePowers.lean) exists. For example choose a ratio of powers $v/u>1$ so close to one that $(v/u)^m\le1+\delta$, and take $q=v^j u^{m-j}$ for $1\le j\le m$, $Q=v^m$.

Set $M=\lfloor X/Q\rfloor$. We can assume $Q|1-z|\le1/2$ and $X|1-z|\ge8Qm$. Since $X\le2QM$ for $X\ge Q$, we have $M|1-z|\ge4m$. For $1\le d\le Q$,
$$
 \left|d-\sum_{j<d}z^j\right|\le dQ|1-z|\le d/2,\qquad
 |1-z^d|\ge|1-z|/2.
$$
Hence the [off-diagonal bound](../formal/Collatz/AdditiveGeometric.lean) for distinct $q,r\in S$ is
$$
     \left|\sum_{n<M}z^{qn}\overline{z^{rn}}\right|
            \le4/|1-z|\le M/m .
$$
Cauchy–Schwarz and $2|ab|\le|a|^2+|b|^2$ now give
$$
              \sum_{q\in S}|P_M(z^q)|^2\le M(M+m\cdot M/m)=2M^2 .
$$
Indeed [expand the squared norm](../formal/Collatz/AdditiveEnergy.lean) of a linear combination of the $m$ geometric sequences. Use the diagonal norm squared $M$ and the preceding bound on every cross term. Pair this combination with $F$ using the conjugate correlations as coefficients. There is a [choice of $q$](../formal/Collatz/AdditiveSeparate.lean) for which $|P_M(z^q)|\le\delta M$.

[Group by residue](../formal/Collatz/AdditiveResidues.lean) in the first $qM$ terms and apply (5) simultaneously on the fixed finite list. For large $X$,
$$
 |P_X(z)|\le q\big(|P_M(z^q)|+\delta M\big)+X-qM\le4\delta X .
$$
The remainder is at most $\delta qM+Q$, and eventually $Q\le\delta X$. This proves [the assertion in Lean](../formal/Collatz/AdditiveFourier.lean).

## 4. From one small Fourier factor to three summands

Let $F,G,H$ be complex weights bounded by one on $[0,X)$ and suppose $\sup_{|z|=1}|P_X(z)|\le\eta X$ for $F$. Uniformly in $t\ge0$,
$$
 \left|\sum_{i+j+k=t} F(i)G(j)H(k)\right|\le\eta X^2.
 \tag{7}
$$
Use an integer period $M>3X+t$ with primitive root $\zeta$. Denote the other two polynomials by $Q_X,R_X$. [Orthogonality](../formal/Collatz/AdditiveTriple.lean) gives the sum as
$$
 \frac1M\sum_{\ell<M} \zeta^{-t\ell}
       P_X(\zeta^\ell)Q_X(\zeta^\ell)R_X(\zeta^\ell).
$$
The congruence selects exactly the desired equation. Parseval bounds each of the last two normalized sums of squares by $X$. Cauchy–Schwarz proves (7).

Replace three weights by their respective centers one at a time. The other two weights stay bounded by one. With uniform cancellation at each replacement the [total error](../formal/Collatz/AdditiveProducts.lean) is $o(X^2)$. The estimate applies also to
$$
            ai+bj+r=ck+t,\qquad a,b,c\ge1,\quad r,t\ge0
$$
with arbitrary integer coefficients, even varying with $X$. Choose $M>(a+b+c)X+r+t$. The three separate [Parseval calculations](../formal/Collatz/AdditiveForms.lean) still hold because each of the maps $i\mapsto ai,j\mapsto bj,k\mapsto ck$ is injective modulo $M$ on the input range. This includes $i+j=2k$. The error is absolute on the scale $X^2$ and need not be small relative to a sparse solution count.

Another consequence of (6) is [cancellation on progressions](../formal/Collatz/AdditiveProgression.lean). For any modulus $m>0$ and any $|w|=1$,
$$
 \sum_{r<m}\left|\sum_{\substack{n<X\\ n\equiv r\bmod m}}F(n)w^n\right|^2
 \le \sup_{|z|=1}|P_X(z)|^2 .
$$
Apply Parseval on the $m$ residue classes. At a fixed modulus every class therefore has the same limiting mean for an invariant label. For growing moduli the error here is measured against $X$.

## 5. At a prescribed sum

Take $X=N+1$. Before excluding zero coordinates, the number of triples with sum $N$ is $\sum_{i=0}^N(N+1-i)=V_N$. Give each positive start its event indicator and put the value zero at input zero. This [counts the representations exactly](../formal/Collatz/AdditiveCounts.lean). Centering in the three coordinates now gives the following conclusions.

* For three fixed sets invariant above finite thresholds and of densities $u,v,w$, the [proportion of representations](../formal/Collatz/AdditiveWays.lean) tends to $uvw$. If all three densities are positive, every sufficiently large integer has such a representation. Under a counterexample this would hold for all eight choices between hitting and failing to hit 1.
* For the Gaussian transition use the [three clock centers](../formal/Collatz/AdditiveCenters.lean) evaluated at the prescribed deadlines. Since $(k_t-cx)/\sqrt x\to t$, each tends to $h\Phi(t/\sigma)$. The density and the Gaussian lower tail are both positive. This proves (1).
* In (2) the first two factors each tend to $h/2$. For the third, $723/100>c$ so the centered offset tends to $+\infty$ and the hit probability approaches $h$. Complementing the hit event on positive inputs changes the centered Fourier sum to its negative with an endpoint correction bounded by one. The last factor therefore tends to $1-h$. This proves (2).

The argument controls the three-term sum because after taking out one small Fourier factor there are two factors left for Cauchy–Schwarz. The [two-term estimate in Lean](CollatzTwoTerms.md) uses the third weight to bound a mean absolute error. A [separate paper proof](CollatzClockPairs.md) treats the two-term sum pointwise.

## 6. Exact numerical checks

[The independent verifier](../checks/verify_additive.py) groups totals by the bit length of $N+1$. Within each group let $A(z)$ have coefficient one at the positive inputs reaching 1 by $k_0$, and $B(z)$ coefficient one at positive inputs missing the deadline $v$. It extracts the coefficients of $A^3$ and $A^2B$ by evaluating at a power of 256 larger than the square of the number of coefficient slots. Every coefficient before and after truncation fits in one slot, since the first two indices fix the third.

The [results](../checks/results/additive.txt) cover all $N\le65536$, with direct enumeration through 256 using a separate clock. The program also checks 108 weighted equations by Fourier inversion modulo 257, verifies the exact deadline inequalities through 2048 bits and tests three individual triples at 35 bits. The limits in (1) and (2) come from the proofs. These finite counts do not estimate $h$ at a controlled error.
