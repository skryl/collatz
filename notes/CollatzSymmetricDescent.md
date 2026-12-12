# Descent with a symmetric divisor and a shorter separation

[Lean statement](../formal/Collatz/SymTheorem.lean) · [Plan 031](../plans/031-first-landings-and-separation.md) · [Previous estimate](CollatzStoppedBlocks.md)

Let $C$ be the ordinary Collatz map and put $x=1+\lfloor\log_2 X\rfloor$ for $X\ge1$. Write $T(2n)=n$, $T(2n+1)=3n+2$ for the shortcut and $N_i(n)$ for the number of odd inputs in its first $i$ steps.

**Theorem.** There is a common absolute constant $K$ such that for all integers $B,X\ge1$,
$$
 \#\{1\le n\le X\mid C^j(n)>B\ \text{for every }84j\le7535x\}
       \le K X B^{-0.05155}.                                           \tag{1}
$$
On every interval $[s,s+2^k)$ of nonnegative integers, for every $t$ with $32t\ge239k$,
$$
 \#\{(T^t n,N_t(n))\mid s\le n<s+2^k\}\le K(1.929796)^k.              \tag{2}
$$

The [audit](../formal/Audit.lean) checks (1) with the map expanded and (2) with the two coordinates explicit. The previous Lean powers in these two statements were $0.05084$ and $\log_2(1.930748)$, with time coefficients $8768/84$ and $998/121$. **Neither conclusion settles the coverage problem.** For example, (1) with $B=1$ still allows a positive proportion of failures.

## 1. The translated count

Let $m=\lfloor k/6400\rfloor$, $P=1000m$, $0\le G\le27m$ and
$$
       D=\lfloor11m/5\rfloor+G,\qquad \nu=0.964898 .
$$
The [counting theorem](../formal/Collatz/SymRate.lean) bounds the number of starts in $[s,s+2^k)$ satisfying
$$
         2^i\le3^{N_i(n)}2^D\quad(0\le i\le k+P)
$$
by
$$
                    O(2^k\,2^{\lceil3G/4\rceil}\nu^k).               \tag{3}
$$
The constant is uniform in $k,G,s$. The range $m<1000$ is bounded and can be absorbed in the constant.

At $m\ge1000$ the [symmetric binomial divisor](CollatzSymmetricDivisor.md) supplies a common factor in both coefficients of a rational approximation. In [the separation proof](CollatzSymmetricSlide.md) the size of the reduced difference matters twice. A larger difference requires a smaller coefficient in the approximation, but also leaves fewer powers of two and three to remove from the original pair. The six degree choices pay for both requirements at once. In particular they apply since
$$
                    200(k-D)\ge1274160m .
$$
The [alternative proof](CollatzChargedSlide.md) uses prime powers and unequal degrees.

This is the only change in the selection of the [two stopped blocks](CollatzStoppedBlocks.md) in §§1–2 there. The same fourth moment and record count apply. Keep the extra slope cost separate at the last step. As $2\cdot1.403^4<8$,
$$
        (2\cdot1.403^4)^D\le 98^m 2^{3G}\le98^m 2^{4\lceil 3G/4\rceil}.
$$
After the [fourth root](../formal/Collatz/TritPrice.lean) this gives the exponent of two in (3). With $z$ from §3 of the stopped block proof, we have
$$
 \begin{gathered}
 k\le6408m,\qquad 0.001235\le0.9275244^{89}
       \le 0.9989556^{6408},\\
 z\cdot0.9989556\le1.9318132\cdot0.9989556
       \le2\cdot0.9648979 .
 \end{gathered}
$$
Here $6408=72\cdot89$. The [common summation proof](../formal/Collatz/YStage.lean) absorbs the polynomial in $k$ by increasing $0.9648979$ to $\nu$.

## 2. A growing threshold and exact first landings

The [deadline calculation](CollatzSymmetricClocks.md) applies (3) at successive scales. For each $r>\nu$ the fraction of $1\le n\le X$ missing $[1,2^R]$ by $55x$ shortcut steps is $O_r(r^R)$. In particular
$$
      \nu<0.964899<2^{-1031/20000},\qquad 1031/20000=0.05155 .
$$
The ordinary clock conversion and rounding give (1).

For $X\ge2^R$ also reject a start if its *first* landing is in a prescribed finite set $A$. For every $c>1$ the rejected fraction is
$$
              O_c\!\left(c^R(\nu^R+|A|2^{-R})\right).                 \tag{4}
$$
The [landing proof](../formal/Collatz/PacedSymLanding.lean) uses a separate estimate on the sites. The [power sums](../formal/Collatz/PacedSymPowers.lean) of the branch densities and of the component densities converge for $0.94845\le p<1$. In the [collision bounds](../formal/Collatz/PacedSymMoment.lean) the exponent on the measured gap is $1031/21031$.

If there is a counterexample, the failing sites themselves have positive natural density. Applying (4) to those sites leaves their density as an unknown.

## 3. Both coordinates of the image

For (2) the [schedule](../formal/Collatz/SymImage.lean) starts with four binary rounds. They cost $4k$ steps and give a base-two exponent at most
$$
        21374/22500+(1126/22500)(7/20)^4<0.950707.
$$
For each [additional round](../formal/Collatz/SlopeImage.lean) let $G=\lfloor dk/10^6\rfloor$. The time cost is $k+P\le37k/32$. At $m\ge1$ the choices $d\le2100$ give $G\le27m$ since $k<6400(m+1)$. At $m=0$ use the trivial bound.

The starts in (3) cost at most $O((2\nu\cdot 2^{3d/(4\cdot10^6)})^k)$. For the others, record the time and odd count at the first violation. For each such record the [affine estimate](../formal/Collatz/StrongImage.lean) puts the states in a translated interval of rank $k-D+1$. The remaining time is sufficient for the preceding round on that interval. If the preceding exponent was $a$, every exponent strictly above
$$
                       a(1-(343+d)/10^6)
$$
absorbs the polynomial number of records, since $k-D+1\le k(1-(343+d)/10^6)+6$. Taking account of the cost of (3) as well gives the following choices in order of increasing time.

| Extra parameter $d$ | Preceding exponent | New exponent |
| ---: | ---: | ---: |
| 1135 | 0.950707 | 0.949303 |
| 309 | 0.949303 | 0.948685 |
| 0 | 0.948685 | $\log_2(1.929796)$ |

In the last row keep the exact base $2\nu$. Its exponent lies between $0.94844$ and $0.94845$. The total time coefficient is $4+3\cdot37/32=239/32$.

The [inverse tests](../formal/Collatz/SymTrace.lean) on octave $k$ use $\lceil239(k+2)/32\rceil$ shortcut steps. Both the retained number of values and the comparison depth are $O(1.929796^k)$, hence $o(2^{(H_2(\log_3 2)-1/665)k})$. The two required comparisons remain open. The same image estimate bounds the number of periodic points in the interval. For visits by an arbitrary orbit segment without repetition one can add $8k$ to the image bound.
