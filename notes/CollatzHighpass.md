# Angular concentration by sparse frequencies

Use [Sparse tails](CollatzSparseTail.md) (ST), [Parity windows](CollatzParityWindows.md) (PW), [Syracuse digits](CollatzSyracuseDigits.md) (SD), [Angular concentration](CollatzAngularConcentration.md) (AC) and the rotation discrepancy in [Supercritical coverage](CollatzSupercritical.md) §3.2. Let $T(2n)=n$, $T(2n+1)=3n+2$, $\alpha=\log_2 3$ and $f$ a $[0,1]$-valued invariant label on the positive integers. Write
$$
 g_y(s)=f(\lfloor2^{y+\{s\}}\rfloor),\qquad
 V_y(s)=\frac1J\sum_{j=0}^{J-1}g_y(s+j\alpha).
$$
All norms are in the circle variable $s$, with normalized Lebesgue measure. Logs without subscripts are natural.

**Theorem.** There exists an absolute $\delta>0$ such that, for each $B>0$, all sufficiently large real $y$ and all integers $J\ge\sqrt y$,
$$
 V_y-\int V_y=P+L,\qquad
 \|P\|_\infty\ll_B(\log J)^{-B},\qquad
 \|L\|_1\ll_B J^{-\delta}+(\sqrt y/J)^{1/2}.                      \tag{1}
$$
The fixed power is independent of $B$. The central input here is the exponential exceptional mass in ST (1). No entropy estimate on the number of large Fourier coefficients would by itself give the same error.

Only a one-step error needs to be sparse at each height. Its mean over **every** sufficiently long interval is tiny by trit smoothing. Its high frequencies can be retained on very few narrow intervals, and the overlaps of their dilates have small average by discrepancy.

## 1. The local residual

Write $\mathcal F(v)=f(\lfloor v\rfloor)$ for $v\ge1$, and set
$$
               D(v)=\mathcal F(v)-
                           \tfrac12\mathcal F(v/2)-\tfrac12\mathcal F(3v/2).
$$
If $I$ is any real interval with left endpoint at least two and length $H\to\infty$, then for every fixed $A>0$,
$$
                    \left|H^{-1}\int_I D(v)\,dv\right|
                                     \ll_A(\log H)^{-A}.             \tag{2}
$$
Indeed apply the one-bit comparison of PW §1 with $\ell=\lfloor(\log_2 H)/4\rfloor$ subsequent steps and use invariance at the resulting endpoints. All states in the comparison start positive. Equivalently in PW (3) take $K=\ell+1$, $R=\ell$. In its error proof the digit estimate can be used with any desired inverse power of $\ell$. At count $p\ge\ell/4$ apply SD (I) to depth $p+1$ with $p$ occupied positions read in reverse order. Their last position $s_p$ is retained, so truncation at $s_p\le\ell$ and weighting by $2^{-(\ell-s_p)}$ costs no increase in the unnormalized digit error. Smaller counts cost exponentially little by the binomial bound. All other one-step errors are exponentially small. This proves (2).

## 2. Spectral localization of the high frequencies

Use interval discrepancy $O(J^{-\sigma})$ for rotation by $\alpha$, $0<\sigma\le1$. Fix
$$
 c_0=\sigma/4,\qquad
 y\ge c_0\log J,\qquad Y=2^y,\qquad
 \ell=\lfloor c_0(\log J)/100\rfloor,\qquad H=2^{\ell/4}.
$$
Let $\mathcal F_Y$ agree with $\mathcal F$ on the integer cells of an interval from
$\lfloor Y/4\rfloor$ through $\lceil 5Y\rceil$, and vanish elsewhere. Form $D_Y$ as above with $\mathcal F_Y$ in place of $\mathcal F$. Set
$$
                  E(v)=D_Y(v)-H^{-1}\int_0^H D_Y(v+z)\,dz .
$$
On $[Y,2Y)$ we have $D=E+O_A((\log J)^{-A})$ by (2).

Use Fourier frequency $\xi$ on the real line in cycles per unit. We claim that for some absolute $c>0$ there is a union $S$ of at most $2^{.05\ell}$ intervals of length $O(2^{-\ell})$ contained in $|\xi|\ge2^{-\ell/2}$ such that
$$
  Y^{-1}\int_{\mathbb R\setminus S}|\widehat E(\xi)|^2\,d\xi
                                       \ll 2^{-c\ell}.              \tag{3}
$$
Indeed apply ST (1) with precision $\ell$ and $\epsilon=.01$ on the chosen integer interval of length $X\asymp Y\ge2^{10\ell}$. The Fourier transform of $\mathcal F_Y$ is the unnormalized trigonometric sum times the transform of the unit interval, of modulus $\ll(1+|\xi|)^{-1}$. On every unit band use the ST list translated by the appropriate integer, up to frequency magnitude $2^{.01\ell}$. The normalized integrated loss sums to $O(2^{-c_{.01}\ell})$ by the squared decay of this multiplier. All remaining bands together cost $O(2^{-.01\ell})$ by Parseval for the trigonometric sum. The three dilations in $D_Y$ scale these lists by fixed factors. Finally the high-pass operator defining $E$ has multiplier of modulus $\ll\min(1,H|\xi|)$, so deleting the portion $|\xi|<2^{-\ell/2}$ costs $O(2^{-\ell/2})$ in normalized squared norm. This proves (3).

## 3. Rotation averages of the high frequencies

Suppose $\beta_j\in[1/2,2]$ are constants with each $\beta_j=2^{\{j\alpha\}}$ or $2^{\{j\alpha\}-1}$, independently of $v$. For any subset $I\subseteq\{0,\ldots,J-1\}$ we have
$$
          Y^{-1}\int_{\mathbb R}
            \left|J^{-1}\sum_{j\in I} E(\beta_j v)\right|^2\,dv
                                  \ll J^{-c_1}                       \tag{4}
$$
for an absolute $c_1>0$. Indeed delete all frequencies off $S$ before dilation, losing $O(2^{-c\ell})$ in the same squared norm by Jensen and (3). Each retained function has normalized squared norm $O(1)$. At any $\xi$ the fraction of indices with $\xi\in\beta_j S$ is at most
$$
                O\big(2^{.05\ell}(2^{-\ell/2}+J^{-\sigma})\big).
$$
For each interval of $S$, membership restricts $\beta_j$ to length $O(2^{-\ell/2})$ by the interval length and the lower bound on $|\xi/\beta_j|$. Apply rotation discrepancy to each of the two possible branches. The displayed fraction is $O(J^{-c_1})$ for some absolute $c_1>0$, which we can decrease to absorb the previous loss. Cauchy–Schwarz at each frequency using this multiplicity, followed by Plancherel, proves (4).

For $v=2^{y+s}$, $s\in[0,1)$, write
$$
      2^{y+\{s+j\alpha\}}=\beta_j(s)v,\qquad
      \beta_j(s)=2^{\{j\alpha\}-\lfloor s+\{j\alpha\}\rfloor}.
$$
Partition the $s$-interval into $O(J^\tau)$ equal pieces of length at most $J^{-\tau}$ with
$0<\tau<\min(\sigma,c_1/2)$. On each piece discard indices whose branch changes, at a pointwise cost $O(J^{-\tau}+J^{-\sigma})$ by discrepancy and boundedness of $E$. For the others use (4), since the angular weight is $O(1/Y)$. Summing over pieces still saves an absolute power of $J$ in squared norm. Consequently
$$
               V_y-\tfrac12 V_{y-1}-\tfrac12 V_{y-1+\alpha}
                                      =P_y+L_y,\qquad
        \|P_y\|_\infty\ll_A(\log J)^{-A},\quad
        \|L_y\|_1\ll J^{-c_2},                                     \tag{5}
$$
with $c_2>0$ absolute, throughout $y\ge c_0\log J$. The two lower heights here use exactly the same angular arguments. In particular the change of sign of the height decrement on the odd branch is allowed.

## 4. Summing the residuals

Center (5) by subtracting integrals, at most doubling each error. For any fixed $B_0>1$ and $y\le(\log J)^{B_0}$ iterate the centered formula until height falls below $c_0\log J$. The walk of heights has increments $-1,-1+\alpha$ with equal probabilities and strictly negative mean $-d$, $d=1-\alpha/2$. The number of steps until crossing from above has expectation $O((\log J)^{B_0})$ by the drift and overshoot at most one, first stopping at a bounded horizon and then passing to the limit. The centered functions are bounded, so the iteration is justified by truncation. At all terminal heights and also if starting below the cutoff, discrepancy costs $O(2^{c_0\log J}J^{-\sigma})\ll J^{-\sigma/2}$ in supremum norm by variation. Thus taking $A>B+B_0+1$ proves (1) here with a fixed power, since the polylogarithmic number of steps is absorbed by halving $c_2$.

For $(\log J)^{B_0}<y\le100J$ first use AC (10) until reaching that range. Its steps decrease height to between a third and a half of the previous height, with $O(y^{-a})$ error in supremum and $O(\exp(-c y^b))$ in $L^1$ for absolute $a,b,c>0$. Choose $B_0>\max((B+1)/a,2/b)$, so the geometric error sums meet (1). Above $100J$ apply the last paragraph of AC §4.1, costing $O(J^{-1/800}+(\sqrt y/J)^{1/2})$ in $L^1$. These operations average errors and contract both norms. This proves (1).
