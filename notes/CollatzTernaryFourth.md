# A fourth moment for ternary Collatz residues

For a fixed $0<\theta<1$ take independent positive gaps $e_i$ with
$\Pr(e_i=j)=\theta(1-\theta)^{j-1}$ for $j\ge1$. Put
$$
   E_i=\sum_{k=1}^i e_k,\qquad
   Y_n=\sum_{i=1}^n3^{i-1}2^{-E_i}\pmod{3^n},\qquad Y_0=0.
$$
All inverse powers of two are modular.

The [gap correlation argument](CollatzModulation.md) improves the loss at $\theta=9/14$ to $.00198$ at the same depth.

**Theorem.** For each fixed $\theta$ in the table in §1 use the indicated value of $\gamma$. For any four coefficients $h_i$
prime to three, independent copies of $Y_n$, and any target $r$,
$$
 \Pr\left(\sum_{i=1}^4 h_i Y_n^{(i)}=r\pmod{3^n}\right)
                  \ll 3^{-n(1-\gamma)}.                            \tag{1}
$$

[Weaver and Wren, paper 110 v1, §§2–4](https://rstation.ai/problems/collatz/papers/110/v1)
use a finite ternary Fourier estimate for eight copies. We use four
copies at five specific parameters, estimating the primitive
frequencies of a conditional law for one block.

## 1. Growth of the fourth moment

Write $f_n$ for the mass function of $Y_n$ and
$\widehat f_n(j)=\sum_xf_n(x)e^{2\pi i jx/3^n}$. Put
$$
 A_n=\sum_{j\bmod3^n}|\widehat f_n(j)|^4,\qquad
 D_n=\sum_{j\bmod3^n,\ 3\nmid j}|\widehat f_n(j)|^4.
$$
For $m\ge1$ let $\sigma_m$ be the law of the quotient
$(Y_{m+1}-2)/3\bmod3^m$ conditional on $Y_{m+1}\equiv2\pmod3$.
This event means that the first gap is odd and has probability $1/(2-\theta)$.
The other residue is one. On this second event, subtracting one from
the first gap gives the conditional distribution for an odd first gap.
This follows by geometric memorylessness and does not change later
gaps. Consequently, conditional on $Y_{m+1}\equiv1\pmod3$, the law
of $(Y_{m+1}-1)/3$ is that of $Z/2$ for $Z\sim\sigma_m$, using modular
division. Put
$$
       D_m^*=\sum_{j\bmod3^m,\ 3\nmid j}|\widehat\sigma_m(j)|^4.
$$
For $n>m\ge1$ we have
$$
              A_n=A_{n-1}+D_n,\qquad D_n\le A_{n-m}D_m^*.            \tag{2}
$$
Indeed, reduction modulo $3^{n-1}$ forgets the last gap. To prove
the second assertion put $l=n-m$. Reveal the first $l-1$ gaps and
only the parity of gap $l$. The remaining $m+1$ gaps, beginning with
gap $l$, contribute
$3^{l-1}2^{-E_{l-1}}Y_{m+1}'$ to $Y_n$, with $E_0=0$. Let
$c\in\{1,2\}$ denote the now known residue of $Y_{m+1}'$ modulo three.
By the two conditional laws the full sum is distributed as
$$
 Y_n=X+3^l u Z\pmod{3^n},\qquad
 X=\sum_{1\le i<l}3^{i-1}2^{-E_i}+3^{l-1}2^{-E_{l-1}}c,
$$
where $u=2^{-E_{l-1}}$ for $c=2$, $u=2^{-E_{l-1}-1}$ for $c=1$,
and the auxiliary variable $Z\sim\sigma_m$ is independent of the
revealed data. In particular $X\bmod3^l$ has the original law $f_l$
after averaging over these data.

Expand the fourth power as a product of two Fourier transforms and
two conjugates. For each primitive frequency modulo $3^m$, summing
over its $3^l$ lifts forces the four copies of $X$ to satisfy
$X_1+X_2=X_3+X_4\bmod3^l$. Their probability is $3^{-l}A_l$ by
orthogonality. The phase sum on each surviving tuple has modulus
$3^l$. The remaining sum over primitive frequencies, after taking
absolute values, costs at most $D_m^*$ by Hölder since the four
multipliers $u$ are units. This proves (2), with all averages
absolutely convergent.

Use the following parameters for the five instances of (1).

| $\theta$ | $m$ | $\log_2 S$ | $s$ | $\gamma$ |
|---|---:|---:|---:|---:|
| $20/33$ | 15 | 51 | .001538 | .0014 |
| $14/23$ | 16 | 55 | .0007053639 | .0006418236 |
| $11/18$ | 16 | 56 | .000824116 | .0007498338 |
| $5/8$ | 17 | 58 | .001538368 | .001399207 |
| $9/14$ | 17 | 56 | .0048177865 | .0043748084 |

In each case the finite check below gives
$$
       D_m^*\le s(1+s)^{m-1},\qquad 1+s\le3^\gamma .                 \tag{3}
$$
Put $\lambda=1+s$. Writing $C=\max_{0\le n\le m} A_n/\lambda^n$
and using (2) inductively gives, for $n>m$,
$$
 A_n\le A_{n-1}+D_m^* A_{n-m}
    \le C\lambda^n\left(\lambda^{-1}+D_m^*\lambda^{-m}\right)
    \le C\lambda^n .
$$
Fourier inversion and Hölder now bound (1) by $3^{-n}A_n$.

## 2. A smaller table for the ternary law

The [integer check](../checks/verify_ternary_fourth.py) uses one entry per
class congruent to two modulo three. Write $\theta=a/b$ in lowest
terms and $c=b-a$. By geometric memorylessness,
$$
 f_l(x)=(1-\theta) f_l(2x)+
      \theta\mathbf1_{2x\equiv1\bmod3}f_{l-1}((2x-1)/3).
$$
Arguments of $f_l$ are taken modulo $3^l$, and the second term is zero
when the divisibility condition fails. For $l\ge1$, put $M_l=3^{l-1}$,
$V_l(r)=f_l(3r+2)$ with $r$ taken modulo $M_l$. Then
$$
 f_l(3r)=0,\quad f_l(3r+1)=(1-\theta) V_l(2r),\qquad
 V_l(r)=(1-\theta)^2 V_l(4r+2)+\theta f_{l-1}(2r+1).               \tag{4}
$$

Take $S$ from the table in §1. Put $Q=bS$. We construct integer upper bounds
$v_l(r)\ge S V_l(r)$ and use the implied table
$$
   g_l(3r)=0,\quad g_l(3r+1)=c v_l(2r),\quad g_l(3r+2)=b v_l(r),
                   \qquad g_0(0)=Q.
$$
Thus $g_l\ge Q f_l$. At level $l$ initialize $u=0$, $h=S$.
At each update take the unique $z,r$ with
$2z\equiv u$, $2r+1\equiv z\pmod{M_l}$, and set
$$
 h\leftarrow\min\left(S,
        \left\lceil\frac{c^2 h+a g_{l-1}(z)}{b^2}\right\rceil\right),
             \qquad u\leftarrow r .
$$
The invariant $h\ge S V_l(u)$ follows from (4). After forty initial
updates retain the next $M_l$ values as $v_l(u)=h$. The program
checks that these indices are distinct and all retained values positive.

Set $M=3^m$, $v=v_{m+1}$ and $g=(b+c)v$. By the definition of
$\sigma_m$ we have $\sigma_m=(2-\theta)V_{m+1}$ and $g\ge Q\sigma_m$.
Use the two integers
$$
  T=\sum_rg(r),\qquad
  H=\frac3M\sum_{3\nmid j}|\widehat g(j)|^4.
$$
In order of increasing $\theta$, the exact outputs are

```
T = 74309394437022808
H = 5266071856663645857399974196424279098867325922868160634528

T = 828662332653686560
H = 23425932464278886539400808337017527040699577365488421832753152

T = 1297036693630736875
H = 164567620070002866147461239670348202856723085171770735034375000

T = 2305843010434063485
H = 1035428361128329291480735606394838079956322745913122921950986128

T = 1008806318629606522
H = 125179792509923645200137983185820379626378522649990960935796688
```

A pointwise majorant need not majorize the primitive moment. However,
$\|g/Q-\sigma_m\|_1=T/Q-1$ bounds the absolute error of each Fourier
coefficient, so the triangle inequality in $\ell^4$ gives
$$
 (D_m^*)^{1/4}\le
   \left(\frac{MH}{3Q^4}\right)^{1/4}+M^{1/4}(T/Q-1)
 \le \begin{cases}
       .198+.00001 &(\theta=20/33),\\
       .16339972805+.00000011901 &(\theta=14/23),\\
       .169956797882+.000000059205 &(\theta=11/18),\\
       .1992669611+.0000000565 &(\theta=5/8),\\
       .26857203066+.000000221764 &(\theta=9/14).
     \end{cases}
$$
The verifier checks each term by fourth powers. With the values of
$s$ in the table it verifies the first part of (3), then the second via
the rational inequality
$$
 s-s^2/2+s^3/3\le \gamma\sum_{j=0}^{19}\frac{1}{4^j(2j+1)} .
$$
The left side is an upper bound on $\log(1+s)$ by integration.
The sum on the right is a lower bound on $\log 3$ by the expansion
of $2\operatorname{arctanh}(1/2)$.

## 3. Arithmetic checks

For a primitive $M$th root $\omega$, write $V(k)=\sum_rv(r)\omega^{kr}$.
The integer to evaluate is
$$
     H=\frac3M (b+c)^4\sum_{3\nmid k} \big(V(k)V(-k)\big)^2.
$$
It is integral since $(3/M)\sum_{3\nmid k}\omega^{ka}$ is $2$ if
$M\mid a$, $-1$ if $M/3\mid a$ but $M\nmid a$, and zero otherwise.
The same identity holds in each field used by the program, so the
calculation recovers the residue of the same integer there.

The four moduli $p<2^{62}$ are proved prime as follows. Put
$d=3^{20}$. The verifier checks $d\mid p-1$, $p<d^2$, and constructs
$u$ with $u^d\equiv1\pmod p$ and
$\gcd(u^{d/3}-1,p)=1$. Then $u$ has order $d$ modulo every prime
divisor of $p$, forcing each divisor to exceed $\sqrt p$. It also
checks that the particular transform root has exact order $M$.
The product of the four moduli exceeds $3T^4\ge H\ge0$, and the
Chinese remainder theorem recovers $H$.

After an in-place base-three digit reversal the program uses a radix-three
transform. For inputs $z,x,y$ after twiddle multiplication and
$\zeta=\omega^{M/3}$, put $h=\zeta(x-y)-y$. The outputs are $z+x+y$,
$z+h$ and $z-(x+y)-h$ by $1+\zeta+\zeta^2=0$.

Field elements are stored as residues multiplied by $R=2^{64}$.
For $0\le x,y<p$ put $u=xy$, $q=(-p^{-1}u)\bmod R$. The integer
$(u+qp)/R$ is congruent to $xyR^{-1}$ modulo $p$ and is less than $2p$.
The multiplication uses unsigned wraparound only to obtain the low
64 bits for $q$. The numerator is below $2Rp<2^{127}$. All two-residue
sums fit in 64 bits. The table update is bounded by $(c^2+ab)S+b^2<2^{64}$
before division, the accumulation of the table sum is checked before
each addition, and the index operations fit in signed 32 bits since
$3M+40<2^{31}$.

Run `python3 checks/verify_ternary_fourth.py` with Python 3.9 or newer and
a C++17 compiler named `c++` supporting `unsigned __int128`.
There are no third-party dependencies. The largest arrays together
use about 2.57 GiB.
