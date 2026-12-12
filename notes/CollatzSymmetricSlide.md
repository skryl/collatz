# Sliding with the reduced difference and a symmetric binomial divisor

The [Lean theorem](../formal/Collatz/SymSlide.lean) is `Collatz.Barrier.Strong.Sym.full_slide`. We state the version used for two variable block lengths.

**Theorem.** Put $P=1000m$, $B_0=1002m$, where $m\ge1000$ is an integer. Let $0\le L,R\le P$, $D\ge0$ and $200(K-D)\ge1274160m$. Suppose the nonnegative integers $s_b$, indexed by $L\le b\le K-R$, have increments zero or one and satisfy
$$
 2^P\le3^{s_L}\le 2^{P+B_0},\qquad 2^K\le 3^{s_{K-R}}2^D .
$$
At some $b$ in this interval, with $r_b=K+P-b$, all integers $V,W$ satisfy
$$
 |V|\le4\cdot2^{r_b-P},\quad |2^{r_b}W-3^{s_b}V|\le2^{P-12}
 \quad\Longrightarrow\quad 2^{r_b}W=3^{s_b}V. \tag{1}
$$
The Lean statement uses $U=R$, $k=K+R-L$ and $s'(i)=s_{L+i-R}$ on $R\le i\le k-R$, extended constantly outside this interval. Then $k+P-i=r_{L+i-R}$.

For instance take $D=\lfloor11m/5\rfloor+G$ with $G\le27m$, $K\ge6400m$, and $N_i$ the odd count in $i$ shortcut steps from any starting integer. Assume $2^i\le3^{N_i}2^D$ through $K+P$. With $H=631m$, choose $L$ by stopping after $H$ odd inputs, or at length $P$ if earlier. Define $R$ in the same way, scanning back from time $K$. Set $s_b=\min(N_{b+P},N_b+H)$. The right endpoint is $N_K$. At the left endpoint $s_L\le2H$ and $2^P\le3^H\le2^{1001m}$. Also $L\ge H\ge D$, so $2^P\le3^{N_{L+P}}$. This verifies both hypotheses.

## 1. Account for the size of the reduced difference

Suppose every date violates (1). As in [Translated barrier](CollatzTranslatedBarrier.md) §2, write $X_b=2^{r_b}|W|$ and $Y_b=3^{s_b}|V|$ for a violating pair. The two terms are nonzero and have like sign. The consecutive determinant is divisible by $2^{r_b-1}3^{s_b}$ and has magnitude at most
$2^{P-12}(Y_b+Y_{b+1})<2^{r_b-1}3^{s_b}$. Consequently $(X_b,Y_b)=D_b(x,y)$ with $D_b$ positive integers and $x,y$ coprime.

Put $\delta=|x-y|>0$, $d=\lfloor\log_2\delta\rfloor$. Then $d\le P-12$. At every date $D_b\delta\le2^{P-12}$, hence $D_b\le2^{P-d}$. As $X_L/2^{r_L}\le2^{B_0+10}$ by the upper bound on $s_L$, and $Y_{K-R}/3^{s_{K-R}}\le 4\cdot2^R$, we can write
$$
 x=2^a u,\qquad y=3^c v,\qquad 1\le u,v\le2^{B_0+10},\qquad
 2^{r_L}\le2^a2^{P-d},\qquad 3^{s_{K-R}}\le3^c2^{P-d}.
$$
Indeed at the left endpoint take $a=\min(r_L,\nu_2(x))$. Then $2^{r_L-a}\mid D_L$ and $u\mid X_L/2^{r_L}$. Apply the same argument to $y$ at the right endpoint. Using $r_L\ge K$ and $3^{200}\le2^{317}$ now gives
$$
                 5370m+d\le a,\qquad 1074160m+200d\le317c. \tag{2}
$$
The [key point](../formal/Collatz/BarrierSlide.lean) is to charge only $P-d$ **bits** to the common factor at the ternary endpoint, while retaining the small size $2^{d+1}$ for the discrepancy in the coefficient estimate.

## 2. Separate estimates for the two coefficients

Use one of the rows below with $d/m$ in the indicated interval. Set $N=2(A+B)$ and $r=s=A$, so $p=N-s$ and $q=N-r$ coincide at $A+2B$. Each $A$ is odd. Take
$$
 \ell_0=\min(\lfloor a/(3p)\rfloor,\lfloor c/(2q)\rfloor)
$$
and choose $\ell=\ell_0$ or $\ell_0-1$ so $x-y=(-1)^{r\ell}\delta$. At degrees $(N,r,s)\ell$ let $M_0,E_0$ denote the two nonnegative coefficients of [Translated barrier](CollatzTranslatedBarrier.md) §3. Its identity gives
$$
   9^{q\ell}\mid 8^{p\ell} M_0+(-1)^{r\ell} E_0 .
$$
With $x=8^{p\ell}U$ and $9^{q\ell}\mid y$, this says that
$\delta M_0+U E_0$ is divisible by $9^{q\ell}$. Also $M_0>0$.

The parameters below give separate estimates
$$
                 2^{M\ell} M_0\le9^{q\ell},\qquad
                 2^{E\ell} E_0\le8^{p\ell}.
$$

| $d/m$ | $A$ | $B$ | $p$ | $T$ | $M$ | $E$ | $w$ | $J$ |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| $[0,685]$ | 369 | 137 | 643 | 4077 | 108 | 230 | 23 | 1218 |
| $[685,901]$ | 317 | 125 | 567 | 3595 | 138 | 169 | 22 | 1038 |
| $[901,969]$ | 187 | 75 | 337 | 2137 | 89 | 95 | 21 | 610 |
| $[969,990]$ | 355 | 143 | 641 | 4064 | 173 | 178 | 21 | 1158 |
| $[990,996]$ | 253 | 102 | 457 | 2898 | 124 | 126 | 22 | 825 |
| $[996,1000]$ | 213 | 86 | 385 | 2441 | 105 | 106 | 21 | 694 |

For the [main coefficient](../formal/Collatz/ZPadeWeight.lean), the summand at $i\le A\ell$ contains $\binom{2A\ell-i}{A\ell}$. Bound this binomial times $7^{A\ell}6^{A\ell-i}$ by $13^{2A\ell-i}$. Summing the resulting binomial series gives
$$
 M_0\le\left(\frac{13^{2A}8^A110^N}{7^A6^A104^N}\right)^\ell .
$$
For the remainder, use $\binom{i-A\ell-1}{A\ell}w^{A\ell}\le(w+1)^{i-A\ell}$. The corresponding bound is
$$
 E_0\le\left(\frac{(w+9)^N}{(w+1)^A w^A}\right)^\ell.
$$
Checking the two fractions against $9^p/2^M$ and $8^p/2^E$ uses integer comparisons at scale one.

## 3. Apply the symmetric common divisor

In every row $6p\le T$, $3^{4p}\le2^T$ and
$$
                 2^J(A^A B^B2^{2B})^8\le ((A+B)^{A+B})^8 .
$$
Since $a\le3p\ell+T$ or $c\le2p\ell+4p$, the respective bound on $x$ or $y$, with $x\le y+\delta$ in the second case, gives $x\le 9^{p\ell}2^{T+B_0+11}$. Put
$$
 g=J/8-(A+B)/10000,\quad j=\lfloor g\ell-30\rfloor .
$$
Here are the rational scale checks. For $h=d/m$ in the interval of the row, (2) gives
$$
 \ell\ge m t(h),\qquad
 t(h)=\frac{1074160+200h}{634p}-\frac2{1000}.
$$
Indeed $(5370+h)/(3p)$ exceeds the first fraction and $m\ge1000$. In each row check
$$
 gt(h)\ge 30/1000,\qquad
 (M+g)t(h)\ge h+33/1000,\qquad
 (E+g)t(h)\ge1002+(T+43)/1000
$$
at both endpoints. Linearity suffices in between. These give $\ell\ge1$, $j\ge0$, $M\ell+j\ge d+3$ and $E\ell+j\ge B_0+T+13$. The [Lean certificates](../formal/Collatz/SymSlide.lean) check the latter inequalities directly by integer arithmetic for each row.

By the [symmetric divisor bound](CollatzSymmetricDivisor.md) there is an integer $F\ge2^j$ coprime to three dividing both coefficients. Thus
$$
                  9^{p\ell} F\mid\delta M_0+U E_0 .
$$
But $\delta\le2^{d+1}$ gives $2\delta M_0<F9^{p\ell}$, and
$2U E_0\le2x\,2^{-E\ell}<F9^{p\ell}$. This contradicts the positive divisibility, proving (1). The [split certificate](../formal/Collatz/SharpObstruction.lean) and its [application](../formal/Collatz/SymAmplify.lean) allow other degree choices and other common factors.
