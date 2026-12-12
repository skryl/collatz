# A large common factor in the Padé coefficients

Use the two nonnegative integers in [Translated barrier](CollatzTranslatedBarrier.md) §3, writing $r,s$ for the two coefficient indices,
$$
 M=\sum_{i=0}^s\binom Ni\binom{r+s-i}r 8^{s-i},\qquad
 W=\sum_{i=s+1}^N\binom Ni\binom{i-s-1}r 8^{N-i}.
$$

**Proposition.** Suppose $N,r,s,B,j$ are nonnegative integers with
$$
  10000\le B,\qquad 2B\le N,\qquad r,s,N-r-s\le B,\qquad
 1200j+240000+1924B\le795N .
$$
There is an integer $G\ge2^j$ coprime to three dividing both $M$ and $W$. In particular $(N,r,s,B)=(57,21,19,21)l$ permits $j=4l$ for every $l\ge10000$. This provides four extra binary digits per unit of scale beyond the previous eleven in both coefficient bounds. In the signed divisibility argument, cancel $G$ by coprimality and use the smaller coefficients. The [Lean theorem](../formal/Collatz/ZPadeGCD.lean) is `Collatz.Barrier.Strong.Pade.large_divisor_general`.

## 1. A carry in every summand

Write $L(x)=\operatorname{lcm}(1,\ldots,\lfloor x\rfloor)$. For each prime power $d=p^i$ with $B<d\le N/2$, we have $2d\le N<3d$. Both sums are divisible by $p$. We use the carry test for binomial coefficients, in which $p$ divides $\binom nk$ if $(k\bmod d)+((n-k)\bmod d)\ge d$.

In $M$ take a summand of index $i'\le s<d$. If $N-i'<2d$, the first binomial has a carry since $d\le N-i'<2d$. Otherwise $r+s-i'\ge 2d-B>d$ and $r,s-i'<d$, so the second binomial has a carry.

A nonzero summand of $W$ has $i'\ge r+s+1$. If $i'<2d$, apply the first case above to $N-i'\le B-1<d$ and use symmetry. Otherwise $i'-s-1\ge d$, while $r,i'-s-1-r<d$, giving a carry in the second binomial.

Since $N\le3B$, the interval contains at most one power of each prime. The ratio $L(N/2)/L(B)$ is squarefree and divides both coefficients. Remove its possible factor of three to get $G$.

## 2. A Chebyshev estimate with integer constants

The following estimates use the classical Chebyshev factorial quotient
$$
 K(n)=\frac{(30n)!\, n!}{(15n)!(10n)!(6n)!}.
$$
For each prime power $d$, with $z=\lfloor 30n/d\rfloor$, its contribution to the associated prime valuation is
$$
 z+\lfloor z/30\rfloor-\lfloor z/2\rfloor-\lfloor z/3\rfloor-\lfloor z/5\rfloor .
$$
This is zero or one by reduction modulo 30, and one if $1\le z\le5$. Consequently $K(n)$ is integral and
$$
                     K(n)\le L(30n)\le K(n)L(5n).
$$
The consecutive ratio is
$$
 \frac{K(n+1)}{K(n)}=1007769600000
       \frac{\prod_{i\in U}(30n+i)}{\prod_{i\in V}(30n+i)},\qquad
 \begin{aligned}
 U&=\{1,7,11,13,17,19,23,29\},\\
 V&=\{6,10,12,15,18,20,24,30\}.
 \end{aligned}
$$
Interlacing bounds the fraction between $(30n+1)/(30n+31)$ and 1. Denote the integer multiplier by $a$. Thus $a^n/(30n+1)\le K(n)\le a^n$. We have $2^{797}\le a^{20}$, $a\le2^{40}$, and $(30n+1)^{20}\le2^n$ for $n\ge320$ by $600(q+1)\le2^q$ at $q=\lfloor n/20\rfloor\ge16$. Hence
$$
       K(n)\le 2^{40n}\quad(n\ge0),\qquad
       2^{796n}\le K(n)^{20}\quad(n\ge320).
$$

For a crude closure, $L(x)\le2^{3x}$ at integer $x\ge0$. Indeed $L(x)$ divides
$\binom{x}{\lfloor x/2\rfloor} L(\lceil x/2\rceil)$ by the carry test. Induction follows from $x+3\lceil x/2\rceil\le3x$ for $x\ge2$.

Put $u=\lceil B/30\rceil$, $v=\lceil u/6\rceil$, $w=\lceil v/6\rceil$, $x=\lceil w/6\rceil$. By four applications of the quotient bound and the crude closure,
$$
 L(B)\le2^b,\qquad b=40(u+v+w+x)+15x,
 \qquad 300b\le481B+52500 .
$$
The last inequality follows by inserting $u\le B/30+1$, $v\le B/180+1$, $w\le B/1080+1$, $x\le B/6480+1$ using the nested ceilings. At $n=\lfloor N/60\rfloor\ge333$, our hypotheses imply $20(j+2+b)\le796n$. Indeed
$$
 20(j+2+b)\le 13.25N-460,\qquad
 796n\ge796(N-59)/60,\qquad N\ge20000 .
$$
Now $3\cdot2^j L(B)\le K(n)\le L(N/2)$ as claimed. These comparisons are formalized in [the quotient](../formal/Collatz/ZPadeKernel.lean), [the consecutive ratio](../formal/Collatz/ZPadeBounds.lean) and [the scale estimate](../formal/Collatz/ZPadeScale.lean).
