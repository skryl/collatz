# An asymmetric choice of the two Padé coefficients

This alternative to the [symmetric proof](CollatzSymmetricSlide.md) allows different coefficient indices. It uses the [prime power bound](CollatzPadeDivisor.md). The Lean result is [Z.full_slide](../formal/Collatz/ZSlide.lean). The symmetric argument requires a shorter separation. This proof gives an independent check on the separation step for $G\le70m$ at $K=7320m$.

## 1. Reduction

Use the notation and hypotheses of the [symmetric proof](CollatzSymmetricSlide.md) with the size requirement on $K-D$ replaced by
$$
                K\ge7320m,\qquad 200(K-D)\ge1449560m .
$$
These hold for $D=\lfloor11m/5\rfloor+G$ with $G\le70m$ and $K\ge7320m$. We prove the same conclusion (1). Suppose every candidate fails. The determinant and primitive reduction in §1 there give
$$
 \delta=|x-y|,\quad d=\lfloor\log_2\delta\rfloor\le1000m-12,\quad
 x=2^a u,\quad y=3^c v,\quad 1\le u,v\le 2^{1002m+10}.
$$
The new endpoint bounds follow from $a\ge K-P+d$ and $317c\ge200(K-D-P+d)$,
$$
                 6320m+d\le a,\qquad 1249560m+200d\le317c. \tag{2}
$$

## 2. Separate estimates for the two coefficients

Use one of the rows below with $d/m$ in the indicated interval. Define $p=N-s$ and $q=N-r$. Each $r$ is odd. Take
$$
 \ell_0=\min(\lfloor a/(3p)\rfloor,\lfloor c/(2q)\rfloor)
$$
and choose $\ell=\ell_0$ or $\ell_0-1$ so $x-y=(-1)^{r\ell}\delta$. At degrees $(N,r,s)\ell$ let $M_0,E_0$ denote the two nonnegative coefficients of [Translated barrier](CollatzTranslatedBarrier.md) §3. Its identity gives
$$
   9^{q\ell}\mid 8^{p\ell} M_0+(-1)^{r\ell} E_0 .
$$
With $x=8^{p\ell}U$ and $9^{q\ell}\mid y$, this says that
$\delta M_0+U E_0$ is divisible by $9^{q\ell}$. Also $M_0>0$.

The parameters in this table give separate estimates
$$
                 2^{M\ell} M_0\le9^{q\ell},\qquad
                 2^{E\ell} E_0\le8^{p\ell}.
$$

| $d/m$ | $N$ | $r$ | $s$ | $M$ | $E$ | $A$ | $C$ | $w$ | $T$ |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $[0,588]$ | 572 | 217 | 197 | 75 | 150 | 11 | 8 | 22 | 2251 |
| $[588,828]$ | 372 | 139 | 126 | 66 | 85 | 11 | 8 | 21 | 1478 |
| $[828,929]$ | 788 | 293 | 265 | 154 | 171 | 11 | 8 | 21 | 3139 |
| $[929,974]$ | 817 | 303 | 274 | 166 | 173 | 11 | 8 | 20 | 3259 |
| $[974,991]$ | 764 | 283 | 256 | 157 | 160 | 11 | 8 | 20 | 3050 |
| $[991,997]$ | 818 | 303 | 274 | 169 | 171 | 11 | 8 | 20 | 3266 |
| $[997,1000]$ | 716 | 265 | 240 | 148 | 149 | 11 | 8 | 20 | 2860 |

For the [main coefficient](../formal/Collatz/ZPadeWeight.lean), the summand at $i\le s\ell$ contains $\binom{(r+s)\ell-i}{r\ell}$. Bound this binomial times $A^{r\ell}C^{s\ell-i}$ by $(A+C)^{(r+s)\ell-i}$. Summing the resulting binomial series gives
$$
 M_0\le\left(\frac{(A+C)^{r+s}8^s(C+8(A+C))^N}
     {A^r C^s(8(A+C))^N}\right)^\ell.
$$
For the remainder, use $\binom{i-s\ell-1}{r\ell}w^{r\ell}\le(w+1)^{i-s\ell}$. The corresponding bound is
$$
 E_0\le\left(\frac{(w+9)^N}{(w+1)^s w^r}\right)^\ell.
$$
Checking the two fractions against $9^q/2^M$ and $8^p/2^E$ uses integer comparisons at scale one.

## 3. Apply the common divisor

In every row $s,N-r-s\le r\le N/2$, $8^p\le9^q$, $6p\le T$ and $3^{4q}\le2^T$. Since $a\le3p\ell+T$ or $c\le2q\ell+4q$, the respective bounds on $x$ or $y$, with $x\le y+\delta$ in the second case, give $x\le 9^{q\ell}2^{T+B_0+11}$. Put
$$
 j=\left\lfloor\frac{(795N-1924r)\ell-240000}{1200}\right\rfloor.
$$
For clarity, all scale checks follow by substituting the left endpoint $\alpha$ and right endpoint $\beta$ of the row into (2). In detail,
$$
 \ell\ \ge\ m\min\!\left(\frac{6320+\alpha}{3p},
 \frac{1249560+200\alpha}{634q}\right)-2\ \ge\ m t,\qquad
 t=\min\!\left(\frac{6320+\alpha}{3p},
 \frac{1249560+200\alpha}{634q}\right)-\frac2{1000}.
$$
It suffices to check $rt\ge10$,
$$
 (M+(795N-1924r)/1200)t\ge \beta+203/1000,
 \qquad (E+(795N-1924r)/1200)t\ge1002+(T+213)/1000.
$$
Also $(795N-1924r)t\ge240$. Since $m\ge1000$, these give $\ell\ge1$, $r\ell\ge10000$, $j\ge0$, $M\ell+j\ge d+3$ and $E\ell+j\ge B_0+T+13$. The [Lean certificates](../formal/Collatz/ZCertificates.lean) check the latter inequalities directly by integer arithmetic for each row.

Apply the [common divisor proposition](CollatzPadeDivisor.md) with $(N,r,s,B)$ there equal to $(N,r,s,r)\ell$. Obtain $F\ge2^j$ coprime to three dividing both coefficients. Thus
$$
     9^{q\ell} F\mid\delta M_0+U E_0.
$$
But $\delta\le2^{d+1}$ gives $2\delta M_0<F9^{q\ell}$, and
$2U E_0\le2x\,2^{-E\ell}<F9^{q\ell}$. This contradicts the positive divisibility, proving (1). The [split certificate](../formal/Collatz/SharpObstruction.lean) and its [application](../formal/Collatz/ZAmplify.lean) allow other degree choices and other common factors.
