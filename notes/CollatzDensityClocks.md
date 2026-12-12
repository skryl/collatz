# Natural density and Gaussian first-hit clocks from finite progressions

Let $C$ halve even inputs and send odd $n$ to $3n+1$. Its shortcut $T$ also performs the next halving on the odd branch. Put
$$
      \alpha=\log_2 3,\qquad d=1-\alpha/2,\qquad
      \lambda=\log(4/3)=2d\log 2 .
$$
Unmarked logarithms are natural. All starts are positive integers. For $M=C,T$ let $\tau_M$ be the first visit time to a fixed positive target $b$, including time zero and assigning $\infty$ on failure. Write $\Phi$ for the standard normal distribution function.

## Results and prior work

**Theorem 1.** If $0\le f\le1$ and $f(Tn)=f(n)$ for all sufficiently large $n$, then $f$ has a natural mean $h$. In particular each binary invariant label has a natural density. The logarithmically weighted octave mean satisfies
$$
          \int_0^1 f(\lfloor 2^{x+s}\rfloor)\,ds
                  =h+O_f(x^{-1/4}\log x).                            \tag{1}
$$

**Theorem 2.** Let $h_M$ be the density of starts visiting $b$ under $M$. Put
$$
  (m_T,v_T)=\left(\frac2\lambda,\frac{2(\log 3)^2}{\lambda^3}\right),
  \qquad
  (m_C,v_C)=\left(\frac3\lambda,\frac{2(\log 6)^2}{\lambda^3}\right).
$$
For uniform starts in $[X,2X)$ or in $[1,X]$, and every fixed real $z$,
$$
      \Pr\{\tau_M\le m_M\log X+z\sqrt{v_M\log X}\}
                           \longrightarrow h_M\Phi(z).                \tag{2}
$$
For $b=1$ the basins coincide, whereas for some even targets an intermediate ordinary step can reach the target without a shortcut visit.

**Corollary.** For $b=1$ let $p(n)$ be the number of odd inputs before the first visit. For every $\varepsilon>0$ the visiting starts satisfying
$$
      |p(n)-\log n/\lambda|>\varepsilon\log n
$$
have natural density zero.

These results give another proof of density and clock laws studied in the literature. See David Leen, [*A Gaussian law for Collatz total stopping times*](https://doi.org/10.5281/zenodo.23046896), [*Joint laws and local synchronization for Collatz minima and arrival times*, §7.2](https://doi.org/10.5281/zenodo.23268759), and [*Brownian motion in Collatz orbits*, Corollary 1.3 and Remark 7.6](https://doi.org/10.5281/zenodo.23269488). Lucas Valbuena, [*Collatz basin densities and canonical traces from first-passage stabilization*, Theorem 16](https://raw.githubusercontent.com/x1xhlol/collatz-two-coordinate-obstruction/v2026.09.28.5/paper/tao-basin-densities.pdf), proves natural density for every union of tail components. For invariant sets see also Aleksandar Petojević and Shunya Tamura, [*Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*](https://arxiv.org/abs/2611.39424v1).

The proof uses only the [elementary progression estimate, §6](CollatzProgressions.md) and [Leen’s fair pair bounds, reproved here in §3](CollatzFairPairProof.md) for its Collatz inputs. We use neither clock limits nor critical rotation limits in deriving these results. No value of the visiting density is assumed or computed.

## 1. One change of scale

For real $x$ write $Y=2^x$. Use either uniform integers in $[Y,2Y)$ or the logarithmic sample $\lfloor 2^{x+s}\rfloor$ for $s$ uniform on $[0,1)$. Let $\mu(x)$ be the mean of $f$ for the logarithmic sample. Let $\mathcal L_M(x)$ be the law of $\tau_M$ for the uniform integer sample.

Take $1\le k\le x/100$ integer and $p\sim\mathrm{Bin}(k,1/2)$. Write
$$
     x_p=x-k+\alpha p,\quad a_T(k,p)=k,\quad a_C(k,p)=k+p,
     \qquad E(x)=x^{-1/4}\log x .
$$
Uniformly over these $k$,
$$
 \begin{aligned}
   \mu(x)&=\mathbb E_p\mu(x_p)+O_f(E(x)),\\
   \mathcal L_M(x)&=\mathbb E_p\big[a_M(k,p)+\mathcal L_M(x_p)\big]
                              +O_{\mathrm{TV},b}(E(x)).
 \end{aligned}                                                       \tag{3}
$$
Here adding a number to a law translates it, fixing infinity. The second error is in total variation.

To verify (3), split the integers by their low $k$ bits. Writing $n=2^k q+r$, $0\le r<2^k$, gives
$$
            T^k(n)=3^p q+c_r,\qquad 0\le c_r<2\cdot3^p,
$$
where $p$ is the odd count of that residue. The bound follows by dividing the affine formula by $3^p$ and bounding the intercept contribution by $\sum_{i=1}^k2^{i-1-k}<1$. Every parity word occurs once, since increasing the input by $2^i$ preserves the first $i$ parities and flips the next one. All starts remain above the target and any exceptions to invariance through $k$ steps for large $x$, since each step decreases the input by at most a factor two. The same holds for intermediate ordinary states.

Put $Q=Y/2^k$. For each residue the range of $q$ differs by at most two terms from the integers in $[Q,2Q)$. For the logarithmic sample use the weights $1/(q\log 2)$ on this interval, multiplied by $2^{-k}$ for each residue. The total error is $O(1/Q)$ by integration on each input cell and rounding the ends. For the uniform sample the corresponding weights are $1/Q$ times $2^{-k}$, with the same error.

Partition the $q$ interval into runs of $L=\lfloor 2^{3x/4}\rfloor$ consecutive integers, discarding a remainder and freezing each weight at the start of its run. The total cost is $O(L/Q)$. On a run starting at $q_0$, the [progression estimate, Theorem 2](CollatzProgressions.md) compares the progression of stride $3^p$ with the full interval of length $3^pL$ starting at $3^p q_0+c_r$, with error $O(E(x))$ since $p\le0.02\log_2 L$. Shifting that interval to start at $3^p q_0$ costs at most $2/L$. These errors are averaged over the residues and runs. The full intervals carry exactly the averages of the corresponding tests at $\lfloor3^p u\rfloor$ for $u$ uniform on $[q_0,q_0+L)$. Restoring the weights and rounding the ends therefore gives the required octave of log-size $x_p$, with the indicated costs.

The progression estimate is stated for invariant functions and first visits to 1. Its proof covers the present extension directly. In the coupling of §6.3 the number of comparison steps is $n'=\lfloor b'\log_2 L\rfloor$ with $b'<1$ fixed. Discard list anchors of index at most $B2^{n'}$, where $B$ bounds the target and exceptions to invariance. This costs $O_B(2^{n'}/L)$, exponentially small in $x$. Every remaining path in either list stays above $B$ until the balanced merger, including intermediate ordinary states. At a merger both elapsed ordinary times are equal because the odd counts are equal. Thus the same error controls first visits to $b$ and labels invariant above $B$.

## 2. Convergence of octave means

Define $g_x(s)=f(\lfloor2^{x+\{s\}}\rfloor)$ on the circle. For every integer $0\le l\le x/2$,
$$
      \|g_{x+l}-g_x\|_1\ll_f(1+l)/\sqrt x,\qquad
      \|g_x(\cdot+\alpha)-g_x\|_1\ll_f 1/\sqrt x .                    \tag{4}
$$
For the first bound the higher integer is $2^l n+r$ with $n=\lfloor2^{x+s}\rfloor$. Its $l$-step image is $3^j n+c_r$ with $j\le l$ and $c_r<2\cdot3^j$. For each $r$ apply [pair bound (3)](CollatzFairPairProof.md) to this image and $n$ through $\lfloor x/2\rfloor$ more bits. Each $(n,r)$ cell has mass $O(2^{-x-l})$, and all paths stay above the exceptional range. For the second bound, multiply the rotated integer by 2 or 4 to undo its octave reduction. The result is $3n+e$ for one of finitely many bounded integer offsets $e$ and has the same label as the rotated integer. Apply the same pair bound for each offset. In each application the two partial binary periods cost $O(2^{-x/2})$.

For real $|z|\le x/4$, splitting according to the at most two possible values of $\lfloor s+z\rfloor$ and using the first bound of (4) at the smaller scale gives
$$
             |\mu(x+z)-\mu(x)|\ll_f(1+|z|)/\sqrt x .                  \tag{5}
$$
Indeed compare $g_{x+z}(s)$ with $g_x(s+z)$ and integrate.

To remove the binomial fluctuation in (3), take $k$ in $[x/400,x/200]$ and set
$$
              w=x-dk-8\sqrt{x\log x}.
$$
Except with probability $O(x^{-4})$, $|p-k/2|\le2\sqrt{x\log x}$ by Hoeffding. On this event $x_p-w$ is positive and $O(\sqrt{x\log x})$. Apply (3) again at $x_p$ for $k'=\lfloor(x_p-w)/d\rfloor$ steps, which is in its allowed range for large $x$. The resulting scale is $w+z$, where $z$ is a bounded rounding error plus $\alpha(p'-k'/2)$, $p'\sim\mathrm{Bin}(k',1/2)$. Thus $|z|=o(x)$ deterministically and $\mathbb E|z|\ll(x\log x)^{1/4}$. By (5) its expected cost is $O_f(E(x))$. Consequently
$$
                         |\mu(x)-\mu(w)|\ll_f E(x).                 \tag{6}
$$

For every sufficiently large $x$ and every $v\in[(1-d/2000)x,x]$, use the common target $w=(1-3d/800)x$. Both scales $z_0=x,v$ admit an integer $k$ in $[z_0/400,z_0/200]$ for which $z_0-dk-8\sqrt{z_0\log z_0}$ differs from $w$ by at most one. Indeed $(z_0-w)/(d z_0)$ lies between $0.003$ and $0.004$, leaving ample room for the vanishing correction and rounding. By (5)–(6), $|\mu(x)-\mu(v)|\ll_f E(x)$. Compare any two sufficiently large scales by geometric steps of ratio $1-d/2000$ and one final shorter step. The errors sum to $O_f(E(\min(x,v)))$ by geometric summation. This proves convergence with the error in (1).

To identify the natural mean, for each nonzero integer frequency $j$ the second bound in (4) gives
$$
       |1-e^{2\pi i j\alpha}|\,|\widehat g_x(j)|\ll_f x^{-1/2}.
$$
The factor is nonzero by unique factorization. Approximate the fixed weight $(\log2)2^s$ in $L^1[0,1]$ by trigonometric polynomials. The mean against this weight tends to the limit of $\mu(x)$, since the weight has integral one and $|g_x|\le1$. This is the ordinary uniform octave mean up to $O(1/Y)$ by change of variables. Summing over finitely many dyadic octaves below $X$ and then bounding the remaining initial segment by its length proves Theorem 1. All comparisons are uniform over $0\le f\le1$ with the same exceptional threshold $B$, since the approximating polynomial is chosen for a single fixed weight.

## 3. The two first-hit clocks

The indicator of visiting $b$ under either map is invariant under $T$ above $b$. Hence Theorem 1 gives $h_M$ and convergence of the uniform octave visiting probabilities to $h_M$.

Fix a large cutoff $U$. Start at $x=\log_2 X$ and apply the second relation of (3) repeatedly with $k=\lfloor x_i/100\rfloor$ at current scale $x_i\ge U$. Draw each $p_i$ from the next $k$ bits of one infinite stream of independent fair bits, set $x_{i+1}=x_i-k+\alpha p_i$, and accumulate the costs $a_M(k,p_i)$. On $|p_i-k/2|>x_i^{2/3}$ stop and discard that branch. Otherwise $0.98 x_i\le x_{i+1}\le (1-d/200)x_i$ for sufficiently large $U$. On every retained branch stop when the scale first falls below $U$, at $x_*\in[U/2,U]$, and append a sample from $\mathcal L_M(x_*)$ independently given that scale, using randomness independent of the whole bit stream.

The discarded probability at each step is $O(\exp(-c x_i^{1/3}))$. Both this loss and the total variation errors in (3) sum to $O_b(E(U))$ uniformly in $x$, since along each retained history there are boundedly many scales in each dyadic range. Formally, the discrepancy for each event obeys the one-step error plus the conditional average of the remaining discrepancies, since translations preserve total variation. Iterating this inequality charges each visited scale once. One may assign an arbitrary terminal value on discarded branches.

Write $K$ for the total number of bits used before appending the terminal sample and $S_j$ for the sum of the first $j$ bits less $j/2$. On retained branches,
$$
        dK=x-x_*+\alpha S_K,\qquad
        |K-x/d|\ll U+x^{2/3}.                                        \tag{7}
$$
The second bound follows by summing the allowed deviations on geometrically decreasing scales. For fixed $U$, the maximal inequality for the fair walk on either side of $j_0=\lfloor x/d\rfloor$ gives
$$
    \Pr\{\text{retained},\ |S_K-S_{j_0}|>\varepsilon\sqrt x\}
       \ll_\varepsilon (U+x^{2/3}+1)/x=o(1).
$$
This uses the unconditioned stream over a deterministic range of indices, so no independence of $K$ and the bits is required.

For fixed $U$ every finite terminal clock is bounded by a constant depending only on $U,b$, since its start is at most $2^{U+1}$. The terminal probability of a finite clock is $h_M+o_{U\to\infty}(1)$ uniformly over retained histories. The accumulated shortcut cost is $K$, and the ordinary cost is $3K/2+S_K$. By (7), up to errors negligible on the $\sqrt x$ scale for fixed $U$, these are respectively
$$
          x/d+(\alpha/d)S_{j_0},\qquad
          3x/(2d)+((1+\alpha)/d)S_{j_0}.
$$
The central limit theorem gives $S_{j_0}/\sqrt x\Rightarrow\mathcal N(0,1/(4d))$ for the original bit stream. Restricting to retained histories alters the subprobability by at most the discarded mass. More explicitly, squeeze each finite-clock event in (2) between the corresponding normalized stream tests at $z\pm\varepsilon$ times the uniform terminal success probabilities, with errors $O_b(E(U))+o_{x\to\infty}(1)$. Take $x\to\infty$ first, then $U\to\infty$ and $\varepsilon\downarrow0$. Conversion from $x=\log_2 X$ to natural logarithms gives the constants of Theorem 2. Dyadic summation gives the prefix assertion because changing $X$ by any fixed factor moves the normalized threshold by $o(1)$.

Finally at $b=1$, $\tau_C=\tau_T+p$ on every visiting start. Both normalized finite-clock laws are tight on their visiting mass by (2) and Theorem 1. Subtracting the two clock estimates on each octave yields the corollary by dyadic summation.
