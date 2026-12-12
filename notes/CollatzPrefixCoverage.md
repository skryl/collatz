# Runs selected by rare Collatz prefixes

[Biased mergers](CollatzBiasedMerger.md) (BM) · [Every residue](CollatzUniformResidue.md) (UR) · [Early range](CollatzEarlyRange.md) (ER) · [Progressions](CollatzProgressions.md) (AP)

For a positive integer interval of $D$ starts call the run synchronized if they all reach 1 for the first time at the same ordinary time and also at the same shortcut time. Write $M_X(D)$ for the proportion of anchors through $X$ whose whole forward run of length $D$ fails to reach 1. We give two applications of the merger probabilities in BM.

* For any fixed $0<\lambda\le.000512$, the estimate $M_X(\lfloor X^\lambda\rfloor)=O(X^{-\lambda/100})$ along an unbounded sequence of $X$ would imply Collatz. This enlarges the sufficient range through $.0000157$ in AP §5. Proving such an estimate remains open.
* Unconditionally, for any $0<\lambda<1/(57\log2)=.0253104\ldots$, every fixed Gaussian band of first arrival times contains $\gg\sqrt{\log X}$ distinct ordinary times, each shared by $\gg X^{1-3\lambda}/\sqrt{\log X}$ synchronized length-$\lfloor X^\lambda\rfloor$ runs from the octave $[X,2X)$. Count runs by anchor.

These results hold even in prescribed odd smooth residue classes after allowing a corresponding reduction of the width exponent. Their constants are ineffective through the Subspace Theorem in UR. We use natural logarithms unless marked.

## 1. The coverage criterion

Take positive integer $X$. Optionally impose any prescribed class of anchors modulo an odd integer $q$ whose prime factors come from a fixed finite set, and let $M_{X,q}(D)$ be the proportion of missed runs among those anchors through $X$. We suppress the choice of class. Let $f$ denote the indicator of failure to reach one and $\rho$ its natural mean. Under any counterexample $\rho>0$ by the [positive-density result cited in AP](CollatzProgressions.md#5-binary-prefixes-and-coverage), or by the component law in [Terminal branches](CollatzTerminalBranches.md).

Fix $\eta>0$, take $N$ with $q2^N\le X^{1-\eta}$ and let $\Pi_{D,N}$ be the balanced merger probability for a uniform binary prefix of length $N$, in BM notation. Then
$$
                  M_{X,q}(D)\ \ge\ (\rho-o(1))\Pi_{D,N}.             \tag{1}
$$
Indeed in every one of the $2^N$ binary classes, jointly with the chosen odd class, the anchor has conditional failure proportion $\rho+o(1)$ by UR §5. Each binary class has conditional weight $(1+o(1))2^{-N}$ by elementary counting. When the prefix merges the run, all its labels agree. The errors are uniform even when $\Pi_{D,N}$ is exponentially small in $N$. The same reasoning applies on $[X,2X)$ and to any binary invariant label with the corresponding mean.

For $D\to\infty$ one thus obtains under failure
$$
       M_{X,q}(D)\ge(\rho-o(1))D^{-2.427},
       \qquad qD^{55.73\log 2}\le X^{1-\eta},                     \tag{2}
$$
using BM (1) with ceiling and slightly shrinking $\eta$ in (1). This applies up to every fixed polynomial width exponent below $.0258872$ when $q=1$.

More generally take $q\le X^\beta$ for fixed $0\le\beta<1$ and $D=\lfloor X^\lambda\rfloor$. For any permitted pair in BM (2),
$$
    \limsup_{X\to\infty} \frac{-\log M_{X,q}(D)}{\log D}
        \le\frac{g(I(\theta)+I(\delta))}{2\theta}
   \quad\text{if}\quad
        (C_0+g/\theta)\lambda\log2<1-\beta,                     \tag{3}
$$
with constants as there. Take $N=\lceil C\log D\rceil$ with $C>C_0+g/\theta$ preserving the strict margin, apply BM (2), then send the cost slack to zero. In particular $\delta=0$, $\theta=.001898$ give
$$
 C_0+g/\theta<2817.21,\qquad
 g I(\theta)/(2\theta)<.009999,\qquad
 2817.21\cdot.000512\log2<1.
$$
Hence $0<\lambda\le.000512(1-\beta)$ suffices for the criterion above with $M_{X,q}$, even along changing moduli and changing classes.

For $\log D=o(\log X)$ and $(\log D)/\sqrt{\log X}\to\infty$ the corresponding consequence of the moderate deviation law of ER §5 is
$$
  \limsup_{X\to\infty}\frac{-\log M_{X,q}(D)}{(\log D)^2/\log X}
          \le \frac{\Gamma_0^2}{(1-\beta)\log 2}
          =\frac{19.23575116\ldots}{1-\beta}.                     \tag{4}
$$
Indeed take $N=\lfloor(1-\beta-\eta)\log_2X\rfloor$, apply (1), then let $\eta\downarrow0$. This improves the coefficient $92.694\ldots$ of AP §7 at $q=1$. It is an upper bound on a logarithmic cost under a hypothetical counterexample.

## 2. Merging with exactly half the inputs odd

Put $L=\log D$, $N=\lceil57L\rceil$. We claim
$$
 \Pr\{T_D\le N,\ q_N=\lfloor N/2\rfloor\}\ge D^{-3}              \tag{5}
$$
for large $D$, where $q_N$ denotes the odd count of the anchor. Apply the changed law of BM through $N_1=\lceil56.992 L\rceil$ with $(\theta,\delta)=(.344,.25)$. Here $C_0+g/\theta=56.99146286\ldots$.

In this experiment the initial extremes at $t_1$ of BM §3 have range $G=(g+o_{\Pr}(1))L$ and midpoint $B_*=t_1/2+(B+o_{\Pr}(1))L$. To see the exact leading term, couple the fair preparation to a hypothetical fair extension through $\lceil44L\rceil$. With high probability $t_1<44L$ and polynomially many class representatives suffice then at $t_1$. Conditional binomial tails give simultaneous centered increments $o_{\Pr}(L)$ through the later date. Thus the extremes at $t_1$ have the same centered leading terms as in ER (1) at that date, as claimed. The coupling changes nothing through $t_1$.

By BM §6, under the changed law success has probability tending to one, the log likelihood relative to fair bits is at most $(2.993715+o_{\Pr}(1))L$, and
$$
    q_{N_1}-N_1/2=(B-\delta g/(2\theta)+o_{\Pr}(1))L
                  =(-.0015982057\ldots+o_{\Pr}(1))L.
$$
In particular the discrepancy from the half count is smaller than $.003L$ with high probability.

We have fair mass at least $D^{-2.994}$ of successful prefixes meeting this discrepancy bound. Each can be continued for the remaining $.008L+O(1)$ steps with the number of odd inputs bringing the final count to $\lfloor N/2\rfloor$, by prescribing one common parity word as in BM. The cost is $2^{-(N-N_1)}$ and $2.994+.008\log2<3$. This proves (5).

## 3. Many shared exact clocks in every central band

Write $x=\log_2 X$, $\alpha=\log_2 3$ and $d=1-\alpha/2$. Let $c=3/(2d)$ and $\sigma=(1+\alpha)/(2d^{3/2})$ be the ordinary constants of [Gaussian clocks](CollatzGaussianClocks.md), GC. Take any fixed $z_1<z_2$, fixed $\eta>0$ and integer $D\to\infty$ with
$$
                     qD^{57\log2}\le X^{1-\eta}.
$$
For any prescribed class modulo $q$ as in §1, at least $c_1\sqrt x$ distinct ordinary times in
$$
         [cx+z_1\sigma\sqrt x,\ cx+z_2\sigma\sqrt x]                \tag{6}
$$
each occur as the **common first** arrival time at one in at least
$$
                     c_2 X/(qD^3\sqrt x)
$$
synchronized runs of length $D$ anchored in the chosen class in $[X,2X)$. The positive constants can depend on the fixed parameters. At any one of these times the runs all have the same shortcut time and odd count as well. One can require disjointness by dividing the run bound by $1+D/q$ and decreasing $c_2$, selecting from left to right.

Use $N$ as in §2 and let $p=\lfloor N/2\rfloor$. Restrict the anchors to prefixes counted in (5). By the Chinese remainder theorem there are at least $(1-o(1))X/(qD^3)$ such anchors. All members of each chosen run stay above 1 through time $N$ since $X/2^N\to\infty$. Thus if the anchor eventually reaches 1 the run is synchronized.

By UR (9) at $R=1$, the law of the anchor's ordinary first time in this population, including nonarrival, is within $o(1)$ in total variation of the first time on uniform integers in $[Y,2Y)$, shifted by $N+p$, where
$$
       Y=3^p2^{-N}X,\qquad y=\log_2 Y=x-dN+O(1).
$$
Indeed each prefix has the same reference law and the error is uniform even over all sets of times. Passing from floors of a real uniform variable to a uniform integer costs $O(1/Y)$.

Here $N+p+cy=cx+O(1)$ and $y/x\in[\alpha/2-o(1),1]$. Hence the reference law assigns mass bounded away from zero to (6) by GC. Apply the two prefix laws at $2Y,Y$ and subtract, taking subsequences with convergent $y/x$ in this compact range. The density of starts reaching 1 is positive and every resulting normal interval has strictly positive mass. Moreover by [Exact clocks](CollatzExactClock.md) (2), each finite reference atom has probability $O(1/\sqrt x)$, by enlarging the sample to the prefix through $2Y$.

Discard actual times in (6) with conditional probability below $c_3/\sqrt x$. For $c_3>0$ sufficiently small this removes at most half the mass in the band because the band has $O(\sqrt x)$ times. By total variation the remaining set must still have reference mass bounded away from zero, so has $\gg\sqrt x$ distinct times. The lower bound on the number of anchors follows. If desired one may remove the last $D$ anchors of the octave so each run lies inside it, since $D=o(X/(qD^3\sqrt x))$.

Finally if $n\in[X,2X)$ first reaches one at ordinary time $k$ with $a$ odd departures, then
$$
   k=\log_2 n+(1+\alpha)a+\frac{R}{\log2},
   \qquad R=\sum_{u\text{ odd departure}}\log(1+1/(3u)).
$$
By [Simple correction](CollatzSimpleCorrection.md) §3, $0\le R<.996<\log 3$. Thus $\log_2 n+R/\log 2$ varies by less than $1+\alpha$, forcing $a$ to be unique at fixed $k$. The shortcut time is then $k-a$, as claimed.
