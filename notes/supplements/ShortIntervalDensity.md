# The density of convergent starts in shrinking relative intervals

Write \(G(X)=\#\{n\le X:n\text{ reaches }1\}\), and let \(h>0\) be the ordinary natural density of this basin. Using the passage estimates of Leen’s September 2026 preprint and the published linear-form bound of Bondareva, Luchin and Salikhov, one obtains, for every fixed \(0<c<1/(2\cdot4.116201)\),
\[
G(X)=hX+O_c\bigl(X(\log X)^{-c}\bigr).
\]
In particular, for \(H=X/(\log X)^{0.12}\), the fraction of convergent starts in \((X,X+H]\) tends to \(h\) as \(X\to\infty\), with no exceptional intervals. The proof adapts the cited preprint’s estimates. It does not determine \(h\) or an effective numerical cutoff. [Leen, *A Gaussian law for Collatz total stopping times*, version 1](https://doi.org/10.5281/zenodo.23046896) · [Bondareva, Luchin and Salikhov, Theorem 1](https://doi.org/10.22405/2226-8383-2018-19-1-15-25)

## Rotation discrepancy

Take \(\beta=2-\log_2 3\) and \(\tau=4.116201\). The 2018 theorem applied with zero constant term, and nearest integer to \(m\log_2 3\) as the other coefficient, gives \(\|m\beta\|\gg m^{-\tau}\) for every positive integer \(m\). Finitely many small denominators are absorbed in the constant by irrationality. For \(M<m\le 2M\), the points \(m\beta\) modulo 1 have pairwise distances at least \(c_0(2M)^{-\tau}\) and are at least this far from zero. Ordering their distances from zero therefore gives
\[
 \sum_{M<m\le2M}\frac1{\|m\beta\|}\ll M^\tau\log(2M).
\]
For a rotated block of \(N\) consecutive multiples of \(\beta\), the geometric exponential sum at frequency \(m\) has absolute value at most \(1/(2\|m\beta\|)\). Sum the Erdős–Turán bound by dyadic frequency intervals to get normalized discrepancy
\[
 D_N\ll H^{-1}+N^{-1}H^{\tau-1}\log(2H).
\]
Taking \(H\asymp (N/\log(2N))^{1/\tau}\) gives Leen’s Proposition 3.3 with any \(\gamma<1/\tau\), uniformly in the starting phase and tested arc. [2018 linear-form theorem](https://doi.org/10.22405/2226-8383-2018-19-1-15-25) · [Leen, Proposition 3.3 and Section 4](https://doi.org/10.5281/zenodo.23046896)

## Published comparison

Supplement C96, “Choice of interval length,” already gives the stated range of exponents from the same Diophantine hypotheses. Its equation (1) also gives the rotation estimate used on favorable denominator ranges. The calculations here identify how the conclusions follow through Leen’s passage kernel. [Paper 265, supplement C96](https://rstation.ai/problems/collatz/papers/265/v1)

## Passage estimate at frequency zero

Let \(L=\log x\), \(\alpha=1001/1000\), and let \(m(y)\) be the fraction of odd starts in \([y,2y)\) that reach 1. For the bounded landing test given by the basin indicator, the zero-frequency expectation in Leen’s Theorem 5.3 is exactly \(m(y)\). The theorem compares this expectation with a single functional independent of \(y\), uniformly for \(x^\alpha\le y\le x^{\alpha^2}\).

With Leen’s original phase exponent \(10/143\), Theorem 5.3 gives a comparison error \(O_c(L^{-c})\) for every \(c<5/143\). Using the stronger discrepancy estimate above, with the original terminal length \(\ell=\lfloor L^{4/5}\rfloor\), the four error estimates in his proof give \(O(L^{-1/10}\log L)\). The following change of terminal length improves the exponent further; the time window and shell tolerance stay as in the original proof.

* Set \(\ell=\lceil L^{3/4}\rceil\). In Section 5 the prefix length \(k=n-\ell\) satisfies \(k\asymp L\) and \(k\le0.02L\) for all large \(L\). Hence \(k^{3/4}\le\ell\le k\), precisely the range of the conditioned mixing input in Proposition 3.2.
* In the proof of Lemma 5.1 the comparison of conditioned and unconditioned suffixes has relative error \(O(\sqrt{\ell/k}\log k)=O(L^{-1/8}\log L)\). This follows from the displayed expansion of the negative-binomial density ratio for central totals. Its excluded tails are still \(O_A(L^{-A})\) in total mass, and the mixing remainder \(O(\ell^{-A'})\) can be made that small by increasing \(A'\).
* Lemma 5.2 bounds reciprocal sums over terminal states in each residue class. It uses \(3^\ell=x^{o(1)}\), \(4^\ell=x^{o(1)}\) and \(d\ell-L^{7/10}>0\), where \(d=\log(4/3)\). All hold for the revised length. The first-passage reduction uses \(L^{3/5}\ll L^{7/10}\ll\ell\) to separate a possible early crossing from the terminal shell. The original time window of half-width \(L^{4/5}\) continues to contain the centered kernel window of width \(O(\sqrt L\log L)\), including its possible center displacement \(O(L^{7/10})\).
* The Gaussian phase estimate and its shrinking-arc bound from Section 4 have error \(O(L^{-\gamma/2})\). The source-boundary exceptions in the proof of Theorem 5.3 cost \(O(x^{-1/2}+L^{-\gamma/2})\). At frequency zero the time-phase comparison is exact. The other absolute errors are \(O_A(L^{-A})\).

This gives a relative error \(O(L^{-1/8}\log L+L^{-\gamma/2})\) against the nonnegative terminal mass, plus an arbitrarily small inverse power of \(L\) in absolute error. As in Corollary 5.4, testing first with the constant 1 shows that the total terminal mass is \(1+o(1)\). Testing next with the basin indicator gives the additive comparison \(O_c(L^{-c})\) for any \(c<\min(1/8,1/(2\tau))\). Here the smaller number is \(1/(2\tau)\). [Leen, Propositions 3.2–3.3, Sections 4–5 and Corollary 5.4](https://doi.org/10.5281/zenodo.23046896)

## From odd octaves to intervals of integers

If \(b\le u\le\alpha b\), use \(x=e^{b/\alpha}\) in the preceding comparison at both \(e^b\) and \(e^u\). The common landing functional cancels, giving \(|m(e^u)-m(e^b)|\ll_c b^{-c}\). Comparison at \(b,\alpha b,\alpha^2 b,\ldots\) costs at most \(C_cb^{-c}/(1-\alpha^{-c})\), including a last partial step. Letting the upper endpoint go to infinity yields \(m(y)=h+O_c((\log y)^{-c})\). This is the tail estimate in Leen’s proof of Lemma 6.1. [Leen, Lemma 6.1 and Proposition 6.2](https://doi.org/10.5281/zenodo.23046896)

Sum odd dyadic octaves down to \(\sqrt X\); the smaller starts contribute \(O(\sqrt X)\). The odd convergence count through \(X\) is \(hX/2+O_c(X(\log X)^{-c})\). Each integer is \(2^v\) times an odd integer in the same basin. Sum this estimate over \(2^v\le\sqrt X\), whose errors form a geometric majorant. The remaining starts are all divisible by a power of two greater than \(\sqrt X\) and contribute \(O(\sqrt X)\). This proves the claimed count for all positive integers. For every \(1\le H\le X\), subtraction gives
\[
 G(X+H)-G(X)=hH+O_c\bigl(X(\log X)^{-c}\bigr).
\]
Choosing \(c\) strictly between \(0.12\) and \(1/(2\tau)\) gives the interval assertion.

## Directly restricting the source interval

There is also a direct proof of the local statement. It keeps Leen’s original terminal length. It gives more than subtracting global counts when a stronger bound for the irrationality exponent is available.

Take \(0<t\le1\) and weight the uniform odd source \(W_y\) by the additional indicator of \(J=[y,y(1+t))\). Leave the source normalized by the full octave for now. For \(M\) in the terminal shell and \(k\) prefix steps put \(u=\log_2(2y3^k/M)\). In the inverse-fiber formula, away from the rounding boundary one has total valuation \(s=\lfloor u\rfloor\) and source value
\[
v=2y\,2^{-\{u\}}(1-F_k/M),\qquad 0<F_k/M\ll x^{-1/2}.
\]
Thus the additional condition selects \(A_t=[1-\log_2(1+t),1)\) in the phase circle, outside neighborhoods of length \(O(x^{-1/2})\) of its two endpoints. The kernel test becomes \(f_t(r)=2^{-r}\mathbf{1}_{A_t}(r)\) on \([0,1)\). Its total variation is bounded uniformly in \(t\) and its integral is exactly \(t/(2\log 2)\). Hence the proof of Lemma 4.2 gives the main kernel \(t/(2d)+O(L^{-\gamma/2})\). Its companion arc estimate bounds the two endpoint neighborhoods by \(O(x^{-1/2}+L^{-\gamma/2})\), also allowing the neighboring integer totals at a boundary. [Leen, Lemmas 4.1–4.2 and the inverse-fiber formula in Section 5](https://doi.org/10.5281/zenodo.23046896)

The prefix, noncentral and absolute mixing errors in Theorem 5.3 remain \(O_A(L^{-A})\), because their bounds sum absolute masses and the additional indicator only removes terms. The relative perturbation from Lemma 5.1 is at most \(C L^{-1/10}\log L\) times the **restricted** nonnegative kernel. Its absolute contribution is therefore at most
\(C L^{-1/10}\log L\,(t+L^{-\gamma/2})\) times the bounded terminal mass. With the basin landing test, this gives
\[
\Pr(W_y\in G\cap J)
=t H_x(\mathbf{1}_G)+O\!\left(tL^{-1/10}\log L+L^{-\gamma/2}\right).
\]
The broad-octave comparison gives \(H_x(\mathbf{1}_G)\to h\). Now divide by \(\Pr(W_y\in J)=t+O(y^{-1})\). For \(t=(\log y)^{-a}\) this proves convergence to \(h\) whenever \(a<\gamma/2\). One may choose \(x=y^{1/\alpha}\), so \(L\) is comparable to \(\log y\).

For arbitrary positive starts in \([X,X(1+t))\), sum over powers of two up to \(\sqrt X\). These odd source intervals all have relative width \(t\) and logarithms comparable to \(\log X\), making the error uniform. Larger powers of two contribute at most \(O(t\sqrt X+1)\) starts by divisibility. Thus the same interval result holds for all positive integers.

The 2018 input allows every \(a<1/(2\cdot4.116201)\) in this proof. A separate dependency gives a sharper conclusion. Chudnovsky’s October 2026 preprint, Theorem 11.1, states \(\mu(\log 3/\log 2)\le3\). For each \(\epsilon>0\) this gives \(\|m\beta\|\gg_\epsilon m^{-2-\epsilon}\). The discrepancy estimate above now allows any \(\gamma<1/2\). Consequently the direct argument gives the proportion \(h\) in every interval of length \(X/(\log X)^a\) for every fixed \(a<1/4\). This strengthening uses the later preprint as a mathematical input. [Chudnovsky, Theorem 11.1](https://arxiv.org/abs/2610.28079)

### Selected scales near convergent denominators

One can take shorter intervals along selected scales without an irrationality-measure estimate. If \(p/q\) is a continued-fraction convergent of \(\beta\), then any block of \(q\) consecutive rotation phases has unnormalized interval discrepancy bounded by an absolute constant. Indeed, after translating the block's initial phase, each of the first \(q\) points lies within \(1/q\) of the corresponding point of the \(p/q\) grid. Only a bounded number of grid points near either endpoint can change interval membership. The same bounded discrepancy holds for the weighted arc test \(f_t\) by summation by parts.

For the Gaussian weights in Leen’s Section 4, the sum of all block oscillations is at most the total variation, which is \(O(L^{-1/2})\). In each consecutive block of \(q\) indices, the sum of \(f_t\) is its mean times \(q\) plus \(O(1)\), so it is \(O(qt+1)\). Replacing the weights by their block averages and then averaging the test introduces total error
\[
O\left(q^{-1}+(qt+1)L^{-1/2}\right).
\]
Here \(q^{-1}\) comes from the block discrepancy times the sum of block-average weights. The argument works for the small boundary arcs as well. In the central range the negative-binomial weights differ from the Gaussian ones by a multiplicative \(1+O(L^{-1/2}(\log L)^{3/2})\); outside it the tails are smaller than any fixed inverse power after choosing the cutoff. Thus this multiplicative error tends to zero even after restricting the phase test.

In particular, select any sequence of convergent denominators \(q\to\infty\), with source \(\log X=q^2(\log q)^4\) and \(t=(\log q)/q\). Throughout the relevant odd source scales \(L\asymp\log X\). Then \(q=o(\sqrt L)\), \(qt\to\infty\), and the displayed error is \(o(t)\). The density in \([X,X(1+t))\) tends to \(h\) at this relative width of order \((\log\log X)^3/\sqrt{\log X}\).

At the smaller width \(t=C_0/q\) with a large absolute constant \(C_0\), a lower bound remains at sources with \(\log X\asymp q^2\), with fixed constants of comparison. Inside a central index block of length \(q\) the true negative-binomial weights are \(\gg 1/q\). A fixed interior subarc of \(A_t\) then supplies \(\gg tq\) phases, with a margin from both endpoints much larger than \(x^{-1/2}\). Restrict to these positive terms before estimating the relative perturbation. This gives a restricted main term \(\gg t H_x(\mathbf 1_G)\), with the absolute remainders still \(O_A(L^{-A})\). Applying the same calculation to the complementary landing indicator gives a lower bound for failing starts if there is a counterexample: that terminal mass tends to \(1-h>0\), since the total terminal mass tends to 1. These lower bounds concern positive fractions; they do not identify the proportions at this smaller width. [Leen, Lemmas 4.1–4.2, Theorem 5.3 and Corollary 5.4](https://doi.org/10.5281/zenodo.23046896) · [Mazur, Corollary 1.2](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf)

## Arithmetic progressions in the same intervals

For \(I=(X,X+H]\), write \(G_a^{[d]}(I)\) for the number of convergent starts in \(I\) congruent to \(a\bmod d\). If \(d\) is odd and \(H/d\ge4\), the following estimate compares each class with the overall basin proportion in that very interval:
\[
 \left|\frac dH G_a^{[d]}(I)-\frac{G(I)}H\right|
 \ll\sqrt{\frac{\log(2+d)}{\log(H/d)}}+\frac dH .
\]
Indeed, for any two classes choose \(0\le c<d\) carrying the first to the second. Translating the endpoints of the interval by \(c\) costs at most two members of the translated class. A difference of basin membership between \(n\) and \(n+c\) requires failure of balanced coalescence by shortcut time \(u=\lfloor\log_2(H/d)\rfloor\). The exceptional set is periodic modulo \(2^u\); the exceptional fraction for shift \(c\) is \(\ll\sqrt{\log(2+c)/u}\). Along a progression of odd difference, every full period visits each residue modulo \(2^u\) once. Its at most \(\lceil H/d\rceil\) members fit in at most three periods, so the exceptional fraction is bounded by an absolute constant times the same estimate. Average the resulting pairwise bound over the second residue class. [Leen, Theorem 2.11 and Proposition 9.2](https://doi.org/10.5281/zenodo.23268751) · [Petojević and Tamura, equation (12.17)](https://arxiv.org/html/2611.39424v1#S12.SS11)

For arbitrary \(d=2^k m\) with \(m\) odd, fix the class modulo \(d\), hence also a parity trajectory of length \(k\) for the shortcut map \(T\). If the trajectory contains \(s\) odd steps, then \(T^k n=\lambda n+B\) throughout the class, with \(\lambda=3^s/2^k\) and \(0\le B\le 3^s\). The image consists exactly of the integers in one class modulo \(D=3^s m\) in the interval \(I'=(\lambda X+B,\lambda(X+H)+B]\). The exact step identity gives the same basin membership for source and image. Its interval length is \(H'=\lambda H\), and \(H'/D=H/d\). Also \(D\le d^{\log_2 3}\). [Petojević and Tamura, proof of Theorem 12.40](https://arxiv.org/html/2611.39424v1#S12.SS11)

Take \(H=X/(\log X)^a\) for any of the uniform local-density exponents proved above. For fixed \(0<\eta\le1/2\) and all \(d\le X^\eta\), the left endpoint of \(I'\) tends uniformly to infinity, its logarithm is comparable to \(\log X\), and \(B/(\lambda X)\le 2^k/X\le X^{\eta-1}\). Its relative width is therefore bounded above and below by constant multiples of its left endpoint's logarithm to the power \(-a\). The local-density estimate is uniform on that range of widths. Applying the odd-modulus estimate in \(I'\) gives
\[
 \limsup_{X\to\infty}\max_{d\le X^\eta}\max_{a_0\bmod d}
 \left|\frac dH G_{a_0}^{[d]}(I)-h\right|\ll\sqrt{\eta}.
\]
In particular, for every \(\varepsilon\in(0,1)\) one may take \(\eta=c\varepsilon^2\) with sufficiently small absolute \(c>0\). For comparison, Petojević and Tamura’s Theorem 12.40 gives a cumulative count through \(X\) for every fixed invariant set, with its displayed range exponent of order \(\varepsilon^4/\log(1/\varepsilon)\) as \(\varepsilon\) tends to zero. The present deduction concerns the convergent basin in a shrinking relative interval. [Petojević and Tamura, Theorem 12.40 and Remark 12.14](https://arxiv.org/html/2611.39424v1)
