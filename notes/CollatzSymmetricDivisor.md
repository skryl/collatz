# A symmetric binomial factor for the Padé slide

Use the two nonnegative coefficients of [Translated barrier](CollatzTranslatedBarrier.md) §3,
$$
 M=\sum_{i=0}^s\binom Ni\binom{r+s-i}r8^{s-i},\qquad
 W=\sum_{i=s+1}^N\binom Ni\binom{i-s-1}r8^{N-i}.
$$
For $N=2(A+B)$ and $r=s=A$, **the reduced numerator** of
$$
                 \binom{A+B}A\big/\binom{2B}B                      \tag{1}
$$
divides both coefficients. In this symmetric case the ratio replaces the prime interval in [Padé divisor](CollatzPadeDivisor.md). The argument uses the elementary carry formula for binomial valuations and applies at every scale.

## 1. A carry in each term

Fix a prime power $d=p^j$ with $j\ge1$. The corresponding contribution to $\nu_p\binom{n}{k}$ for $0\le k\le n$ is one if $(k\bmod d)+((n-k)\bmod d)\ge d$, zero otherwise. This follows by subtracting the three factorial valuations. Write $R=A\bmod d$, $H=B\bmod d$, $I=i\bmod d$. A positive contribution to the valuation of (1) requires
$$
               R+H\ge d,\qquad 2H<d.
$$
Then $N\bmod d=2R+2H-2d$. Unless $\binom Ni$ already has a carry, we must have $I\le N\bmod d$, hence
$$
                            I+d<2R.                              \tag{2}
$$

For a term of $M$, the second binomial is $\binom{2A-i}A$. Since $i\le A$, we have $I+((A-i)\bmod d)\ge R$. Together with (2) this implies $R+((A-i)\bmod d)\ge d$, giving a carry.

For a nonzero term of $W$, put $u=i-A-1\ge A$. Without a carry in $\binom uA$ we have $U=u\bmod d\ge R$. But $I\equiv R+U+1\pmod d$, with $2R+1\le R+U+1<2d$. This forces $I+d\ge2R+1$, contradicting (2).

Summing over $j$ yields, for each binomial product $T$ in either sum,
$$
                 \binom{A+B}A\ \bigg|\ \binom{2B}B T .
$$
Zeros are automatic. The divisibility in (1) follows. Remove any power of three from its reduced numerator to obtain a common divisor $G$ coprime to three. This costs a factor at most $A+B+1$, since at most $\lfloor\log_3(A+B)\rfloor$ powers contribute for $A+B>0$. The [Lean proof](../formal/Collatz/SymPadeCarry.lean) gives this bound in `Pade.symmetric_factor`.

## 2. Size from the modal binomial mass

Write $A=a\ell$, $B=b\ell$ with $a,b>0$, and $n=(a+b)\ell$. In the expansion of $(a+b)^n$ the largest summand is at index $a\ell$. Indeed the ratio of the term indexed $i+1$ to the term indexed $i$ is $(n-i)a/((i+1)b)$, at least one for $i<a\ell$ and at most one from then on. Consequently
$$
   (a+b)^n\le(n+1)\binom{n}{A} a^A b^B.
$$
Using $\binom{2B}B\le2^{2B}$ and the cost of removing the power of three gives
$$
 G\,(n+1)^2\ge
       \left(\frac{(a+b)^{a+b}}{a^a b^b 2^{2b}}\right)^\ell .     \tag{3}
$$
For example $a=5$, $b=2$ give over $.1458N$ bits before the polynomial loss.

For integer comparisons choose $D>0$ and $J\ge0$ with
$$
             2^J(a^a b^b 2^{2b})^D\le ((a+b)^{a+b})^D.
$$
Then $G\ge 2^j$ for every nonnegative integer $j$ with
$$
            D(10000j+300000+n)\le10000J\ell .
$$
Indeed if $t=\lfloor n/20000\rfloor$ then $n+1\le20000(t+1)\le2^{t+15}$ by induction. Hence $(n+1)^{20000}\le2^{300000+n}$, and the conclusion follows by raising (3) to power $10000D$. Lean verifies [the full inequality](../formal/Collatz/SymPade.lean) in `symmetric_divisor`.
