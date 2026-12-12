# A Gaussian first-arrival clock for Collatz blocks in shrinking intervals

Let \(C\) be the ordinary Collatz map and \(T\) the shortcut map, with \(T(n)=(3n+1)/2\) for odd \(n\). Write \(\tau_C(n)\) and \(\tau_T(n)\) for the respective first hitting times of 1, with value infinity on failure. Write \(h>0\) for the natural density of the basin of 1, and \(\Phi\) for the standard normal distribution function. All unlabeled logarithms are natural.

Take \(0<a<1/4\), \(H=X/(\log X)^a\), and \(I_X=[X,X+H)\). Let the prescribed positive integer width \(D=D(X)\) satisfy \(\log(D+1)=o(\sqrt{\log X})\). Define \(d=\log(4/3)\) and
\[
 m_C=3/d,\qquad v_C=2(\log 6)^2/d^3.
\]
For every fixed real \(z\), the number of anchors \(n\) whose entire block lies in \(I_X\) and satisfies
\[
 \tau_C(n)=\cdots=\tau_C(n+D-1)
 \le m_C\log X+z\sqrt{v_C\log X}
\]
is \((h\Phi(z)+o(1))H\). The same statement holds for the shortcut clock, with \(m_T=2/d\) and \(v_T=2(\log 3)^2/d^3\). At width one this is a distribution law in each shrinking source interval. It describes probabilities at square-root-logarithmic scales. Convergence of first moments or probabilities for a single specified integer clock would require additional estimates.

The exponent \(1/4\) uses Chudnovsky's preprint bound \(\mu(\log_2 3)\le3\). The 2018 linear-form bound of Bondareva, Luchin and Salikhov gives the same argument for \(a<1/(2\cdot4.116201)\). The probability inputs are Leen’s first-passage estimates and Gaussian law for dyadic source intervals, together with Jivatmanx’s counted-fusion theorem. The local clock deduction below is a written argument. [Chudnovsky, Theorem 11.1](https://arxiv.org/abs/2610.28079) · [Bondareva, Luchin and Salikhov](https://www.chebsbornik.ru/jour/article/download/422/362) · [Leen, September 2026 preprint](https://doi.org/10.5281/zenodo.23046896) · [Jivatmanx, December 3, 2026](https://raw.githubusercontent.com/Jivatmanx/open-math-agents/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf)

## A shorter proof using affine pairs, and extension to other targets

The same theorem holds with 1 replaced by any fixed positive target \(b\), and \(h\) replaced by the natural density of its predecessor set for the chosen map. These densities can differ between the two clocks for an even target. The following argument needs only the global target clock law and the affine fusion estimates in supplements C89 and C96. It adapts C96’s rotation comparison to a clock rather than just a visit indicator. C96 itself already gives the \(a<1/4\) range for the untimed comparison under the October preprint input. [C89 and C96, primary supplement](https://rstation.ai/api/v1/papers/collatz_265/versions/1/supplement) · [Leen, Corollary 1.3 and Remark 7.6](https://doi.org/10.5281/zenodo.23269488) · [Leen, ordinary fixed-target clocks in Section 7.2](https://doi.org/10.5281/zenodo.23268759)

Fix the clock, let \(\tau_b\) denote its first arrival, and let \(P(b)\) be its visiting starts. Write \(m,v\) for the applicable constants above and \(h_b\) for the density of \(P(b)\). For a fixed real \(\omega\), put \(\theta=\omega/\sqrt{v\log X}\). On the circle \([0,1)\) define
\[
 g(s)=\mathbf1_{P(b)}(n)\exp(i\theta(\tau_b(n)-m\log X)),
 \qquad n=\lfloor X2^s\rfloor ,
\]
taking value zero when \(n\notin P(b)\). Set \(R(s)=s+\log_2 3\pmod1\), \(n'=\lfloor X2^{R(s)}\rfloor\), and \(j=\lfloor s+\log_2 3\rfloor\). Then \(j=1\) or \(2\) and \(2^j n'=3n+e\) for an integer \(-3\le e\le2\). These relations hold for an arbitrary real base \(X\); C96 writes its base as \(2^k\).

Let \(t=\lfloor(\log_2 X)/2\rfloor\). C89 at initial count gap 1 bounds by \(O(2^t/\sqrt{\log X})\) the bad residues of \(n\bmod 2^t\) for each of the six offsets. Off these residues, \(n\) and \(3n+e\) fuse by shortcut time \(t\) with the second trajectory credited one initial odd count. Every pre-fusion value exceeds \(b\) when \(X\) is large, including intermediate ordinary values. Both trajectories therefore visit \(b\) or neither does. For visits, the first-hit clock difference between \(n\) and \(3n+e\) is zero in shortcut time and one in ordinary time, because their actual pre-fusion odd counts differ by one. Removing the initial \(j\) halvings of \(2^jn'\) changes either clock by \(j\). Thus \(|\tau_b(n)-\tau_b(n')|\le3\) on the visiting good set.

On an arc of length \(u\gg (\log X)^{-a}\), each residue occurs at most \(1+O(uX/2^t)\) times for each of the at most two ordinary pieces of the arc, and each integer has angular weight \(O(1/X)\). Consequently the bad fraction is \(O((1+2^t/(uX))/\sqrt{\log X})\). The good points contribute \(O(|\theta|)\) to the mean absolute change of \(g\); on the other points use the bound 2. Uniformly on arcs \(J\) of length \(u\asymp (\log X)^{-a}\) this proves
\[
 \int_J|g(s)-g(Rs)|\,ds\ll_\omega u/\sqrt{\log X}.
\]
Telescope through \(R^i\), average over \(0\le i<Q\) for a convergent denominator of \(\log_2 3\), and use the uniform \(Qu+O(1)\) grid count for visits of these rotations to a translated arc. Integration against \(|g|\le1\) gives
\[
 \left|u^{-1}\int_Jg-\int_0^1g\right|
 \ll_\omega \frac{Q}{\sqrt{\log X}}+\frac1{Qu}.
\]
Take \(a<a'<1/(2s_0)\) with \(\|m\log_2 3\|\gg m^{-s_0}\) for positive integers \(m\). The first convergent denominator above \((\log X)^{a'}\) is \(O((\log X)^{a's_0})\) by the continued-fraction bound for the previous denominator. Both errors tend to zero. Take \(s_0>2\) arbitrarily close to 2 under Chudnovsky, or \(s_0=4.116201\) under the 2018 input.

The full-circle mean tends to \(h_b e^{-\omega^2/2}\). Indeed, the global fixed-target CLT gives that limiting characteristic function on every fixed relative subinterval of \([X,2X]\) by subtracting its two endpoint measures. Centering at \(m\log X\) and scaling by \(\sqrt{v\log X}\) is equivalent there by tightness, since \(|\log n-\log X|\le\log2\). Approximating \(X/n\) by step functions on finitely many such subintervals gives the assertion for the logarithmic average \((\log 2)^{-1}\sum_{X\le n<2X}g(\log_2(n/X))/n\), or equivalently for the circle integral by the change of variables \(x=X2^s\) and integer rounding. In this sum one can use the clock test at integer \(n\) directly. Taking \(J=[0,\log_2(1+H/X))\) now proves the same limit on the short interval. Its logarithmic and unweighted normalized averages differ by \(O(H/X+1/H)\). The finite-measure continuity theorem gives the singleton deadline law. The fusion argument at the end of this note applies to \(b\) once \(X/2^t>b\). This proof needs no moments of the hitting-time distribution.

## Restricting the timed passage kernel

Use Leen’s Syracuse map \(S(v)=(3v+1)/2^{\nu_2(3v+1)}\) on odd integers. Let \(W_y\) be uniform over the odd integers in \([y,2y)\). Fix \(\alpha=1001/1000\), put \(x=y^{1/\alpha}\), \(L=\log x\), and \(\ell=\lfloor L^{4/5}\rfloor\). Denote by \(J_x\) the first Syracuse time at or below \(x\) and by \(P_x\) the odd landing value. Let \(w\) be a relative width in \((0,1]\), with \(w\asymp L^{-a}\), and put \(I=[y,y(1+w))\). We first keep the probability normalized by the full odd octave, so \(\Pr(W_y\in I)=w+O(1/y)\).

Let \(\beta=2-\log_2 3\). The rotation by \(\beta\) has normalized discrepancy \(O_\gamma(N^{-\gamma})\) uniformly for every \(\gamma<1/2\) under the preprint input. Indeed, \(\|m\beta\|\gg_\epsilon m^{-2-\epsilon}\). On \(M<m\le 2M\), separation on the circle bounds \(\sum\|m\beta\|^{-1}\ll_\epsilon M^{2+\epsilon}\log(2M)\). Dyadic summation in the Erdős–Turán inequality with frequency cutoff approximately \((N/\log N)^{1/(2+\epsilon)}\) gives the claim. The 2018 input substitutes \(4.116201\) for \(2+\epsilon\), giving every \(\gamma<1/4.116201\). Choose \(2a<\gamma\).

For a bounded complex test \(|g|\le1\) on odd landing values at most \(x\), define
\[
 E_I(\theta,g)=\mathbb E\big[\mathbf1_I(W_y)e^{i\theta(J_x-c_y)}
           g(P_x)\,;\,J_x<\infty\big],\quad c_y=\log(2y/x)/d .
\]
Let \(E_{\rm oct}\) omit the interval indicator. For each fixed \(\Theta\), uniformly for \(|\theta|\le\Theta L^{-1/2}\) and such tests,
\[
 E_I(\theta,g)-w E_{\rm oct}(\theta,g)
   =O_{\Theta,\gamma}\!\left(L^{-\gamma/2}
        +w L^{-1/10}\log L\right)+O_{A,\Theta}(L^{-A})
   =o(w)                                                     \tag{1}
\]
where the last equality takes \(A>a\). This comparison uses a single common source scale. We give the change to Leen’s Theorem 5.3 explicitly.

In that proof \(M\) runs over the terminal shell \(\mathcal M_x\) of equation (13), \(n\) over candidate passage times, and \(k=n-\ell\). A prefix of length \(k\), total valuation \(s\) and affine offset \(F_k\) has inverse source \(v=2^s3^{-k}(M-F_k)\). Here \(0<F_k<3^k\le x^{0.03}\) and \(M\ge x\). Write \(u_M=\log_2(2y/M)\), \(u=u_M+k\log_2 3\). Away from \(O(x^{-1/2})\) of an integer, \(s=\lfloor u\rfloor\) and
\[
 v=2y\,2^{-\{u\}}(1-F_k/M).
\]
The extra condition \(v\in I\) therefore selects the arc \(A_w=[1-\log_2(1+w),1)\), up to neighborhoods of width \(O(x^{-1/2})\) of its two endpoints. At an integer boundary retain all three totals \(\lfloor u\rfloor+j\), \(j=-1,0,1\), as in Leen’s proof. Endpoint conventions are absorbed by those neighborhoods.

Replace \(2^{-r}\) in Leen’s Lemma 4.2 by the periodic test \(f_w(r)=2^{-r}\mathbf1_{A_w}(r)\) for \(0\le r<1\). It has uniformly bounded variation and integral \(w/(2\log 2)\). The twist remains in the sum. Put \(N=\lfloor u_M/\beta\rfloor\asymp L\) and \(p_k(s)=\binom{s-1}{k-1}2^{-s}\). Lemma 4.1 already bounds the discrepancy of a bounded-variation test against Gaussian weights multiplied by \(e^{i\theta k}\), uniformly for \(|\theta|=O_\Theta(N^{-1/2})\). The negative-binomial-to-Gaussian replacement has absolute error \(O(N^{-1/2}(\log N)^{3/2})\), absorbed in \(O(N^{-\gamma/2})\). Thus in the same central range \(\mathcal K=\mathcal T_y-\ell\) as Lemma 4.2,
\[
 \sum_{k\in\mathcal K} e^{i\theta k}f_w(\{u\})p_k(\lfloor u\rfloor)
 =\frac{w}{2d}e^{i\theta u_M/\beta}
       e^{-\theta^2N/\beta^2}+O_\Theta(L^{-\gamma/2}).
\]
The untwisted arc estimate (11) of that lemma bounds the mass of either boundary neighborhood, including the shifted totals, by \(O(x^{-1/2}+L^{-\gamma/2})\). In particular the restricted nonnegative kernel has size \(O(w+L^{-\gamma/2})\).

To see how these local errors sum, use the positive terminal mass from Leen’s equations (13)–(15),
\[
 H_x(1)=\frac{2}{d}\sum_{M\in\mathcal M_x}\frac{D_\ell(M\bmod 3^\ell)}M=1+o(1).
\]
The full and restricted calculations both have the terminal factor
\[
 e^{-\sigma_J^2\theta^2\log(2y/x)/2}\widehat H_x^\theta(g),\qquad
 \sigma_J^2=2(\log 2)^2/d^3,\qquad
 \widehat H_x^\theta(g)=\frac2d\sum_{M\in\mathcal M_x}
 \frac{D_\ell(M\bmod 3^\ell)}{M}\,
 e^{i\theta(\ell-\log(M/x)/d)}g(P_x(M)).
\]
Its coefficient in the restricted calculation is \(w\). The replacement of \(N\) by \(c_y\) in the Gaussian factor costs \(O_\Theta(wL^{-1/5})\), since \(N=c_y-\ell+O(L^{7/10}+1)\). The residue-mixing factor \(1+\eta\) in Leen’s proof satisfies \(|\eta|\ll L^{-1/10}\log L\). Removing it costs at most this bound times the restricted **nonnegative** kernel times \(O(H_x(1))\); the complex factor has modulus at most one. The boundary and rotation errors sum against the same bounded positive mass. On the complement of the boundary arcs the additional selector depends only on \((M,k)\), so there is no assumption of mixing conditional on a partial set of words. On the boundary arcs use the original unrestricted positive upper bound. The discarded prefixes, noncentral totals and absolute mixing remainders are bounded by the same absolute sums as in steps (1)–(3) of Leen’s proof, \(O_A(L^{-A})\) after increasing its internal exponents. This gives the restricted formula. The full formula uses \(w=1\); multiplying it by \(w\) and subtracting cancels the terminal factor and proves (1). [Leen, Lemmas 4.1, 4.2 and 5.1, Theorem 5.3 and Corollary 5.4](https://doi.org/10.5281/zenodo.23046896)

## From the passage clock to the first hit of 1

Write \(B\) for the basin of 1 and \(J(v)\) for an odd start’s first Syracuse time to 1. Take the landing test \(g(v)=e^{i\theta J(v)}\) on \(B\) and zero elsewhere. A successful source reaches the barrier before or upon reaching 1, and \(J(W_y)=J_x(W_y)+J(P_x(W_y))\) on that event. Multiplication by the deterministic unit phase \(e^{i\theta c_y}\) therefore turns (1) into a comparison of full first-hit characteristic functions. Set \(\theta=\omega/(\sigma_J\sqrt{\log y})\) for arbitrary fixed real \(\omega\) and center at \((\log y)/d\). Division by \(w+O(1/y)\) transfers Leen’s full-odd-octave Proposition 7.2 to the restricted odd interval. Its convergent-source subprobability has characteristic function tending to \(h e^{-\omega^2/2}\). At \(\omega=0\) the mass tends to \(h\); normalizing by this mass and using Lévy’s continuity theorem gives the asserted Gaussian distribution for the odd-step count.

For an odd \(v\in B\), Leen’s equation (36) and Lemma 8.1 give
\[
 \tau_T(v)=\log_2 v+(\log_2 3)J(v)+e(v),
 \qquad 0\le e(v)\le\log_2(J(v)+1),\qquad
 \tau_C(v)=\tau_T(v)+J(v).
\]
Tightness of the normalized \(J\) on this subprobability makes \(e(v)/\sqrt{\log y}\) tend to zero in probability. These identities give the stated constants for both clocks. In the full integer interval decompose starts as \(n=2^r v\), \(v\) odd. At each fixed \(r\), the new odd interval has base \(X/2^r\) and the same relative width, and each clock gains exactly \(r\) steps. The change after centering and division by \(\sqrt{\log X}\) tends to zero. The fraction of all starts with this valuation tends to \(2^{-r-1}\). The remaining starts with \(r\ge R\) are multiples of \(2^R\) and their proportion is at most \(2^{-R}+O(1/H)\). Taking \(X\to\infty\) and then \(R\to\infty\) proves the singleton assertion. [Leen, Proposition 7.2 and Section 8](https://doi.org/10.5281/zenodo.23046896)

## From one anchor to its entire block

In any interval of \(\lfloor H\rfloor+O(1)\) anchors, the fraction that have not achieved counted fusion of their entire \(D\)-block by shortcut time \(s\) is at most \(C(1+\log D)/\sqrt{s+1}+O(2^s/H)\) for \(D\ge2\). Take \(s=\lfloor(\log_2 H)/2\rfloor\). The error tends to zero in the stated range. Through shortcut time \(s\) every state is at least \(X/2^s>1\) for large \(X\). Thus no member visited 1 before fusion. Equal odd counts and equal shortcut endpoints give a common ordinary time as well. All members have exactly the same subsequent first-arrival clocks, and a failing anchor on this event has only failing block members. Discarding the last \(D-1=o(H)\) anchors keeps blocks inside the interval. The count with the common deadline can differ from its singleton count by only \(o(H)\). [Jivatmanx, pp. 1 and 5](https://raw.githubusercontent.com/Jivatmanx/open-math-agents/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf)

At the critical width one still gets a positive-fraction conclusion with a chosen deadline. For any fixed \(z_1<z_2\) and target with positive density \(h_b\), the singleton fraction in the normalized clock band tends to \(p=h_b(\Phi(z_2)-\Phi(z_1))>0\). The same fusion estimate bounds the exceptional fraction for \(D=\lfloor\exp(c\sqrt{\log X})\rfloor\) by \(C'c+o(1)\). Fix \(c>0\) sufficiently small that \(C'c<p/2\). Every sufficiently large source interval of the stated width then has a positive fraction of blocks whose members all make their first visit at the same time inside the prescribed band. The argument at this width gives a lower bound; the exact limiting proportion above uses the little-oh width hypothesis.

Leen’s Proposition 7.2 supplies a Gaussian first-arrival law for each full odd octave. The fixed-target local visitor estimate in supplement C96, also stated in rStation paper 275, supplies a positive visiting fraction at relative widths at least \((\log Y)^{-1/10}\). Jivatmanx uses it to obtain a positive fraction of synchronized first arrivals even at the larger critical block width \(\exp(c\sqrt{\log Y})\) for a sufficiently small constant. The calculation above locates the first-arrival distribution in the shorter source intervals and in the subcritical block-width range. C96 also explains how the October irrationality input enlarges its untimed exponent range. The two local clock proofs here use that comparison or restrict the timed kernel itself. They leave the value of \(h\), including whether \(h=1\), unresolved. [rStation paper 265](https://rstation.ai/problems/collatz/papers/265) · [rStation paper 275](https://rstation.ai/problems/collatz/papers/275) · [Jivatmanx](https://raw.githubusercontent.com/Jivatmanx/open-math-agents/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf)
