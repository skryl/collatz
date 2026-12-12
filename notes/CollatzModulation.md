# Exploiting the gap sums in ternary conditional collisions

Use the notation of the [ternary conditional estimate](CollatzTernaryFourth.md). We sharpen its exponent to $\gamma=.00198$ at $p=9/14$ using the same conditional depth $m=17$.

For $j$ a unit modulo $3^m$, write $F(j)=|\widehat\sigma_m(j)|$. Define
$$
    C(d)=\sum_j F(j)^2 F(2^d j)^2\qquad(d\in\mathbb Z).
$$
This is the autocorrelation under dilation by two. It is nonnegative and bounded by $C(0)=D_m^*$. Fix an upper bound $D\ge C(0)$, $D>0$, and write $w=C/D$. For $L$ independent positive geometric gaps of parameter $p$ let $E_L$ be their sum, and $E'_L$ an independent copy. Take
$$
   q\ge \mathbb E w(E_L-E'_L),\qquad 0<q<1 .
$$
For every integer $z$ the same inequality applies to $\mathbb E w(z+E_L-E'_L)$. Indeed this latter expectation is, up to the common factor $1/D$, the autocorrelation of $j\mapsto\mathbb E F(2^{E_L}j)^2$ under dilation by $2^z$.

**Recurrence.** Choose $\lambda>1$, set $y=\lambda^{-L-1}$ and $b=(\lambda-1)\lambda^{m-1}/D$. Assume
$$
  b>q,\qquad b^2-(2qy+1-y)b+q^2 y>0 .                         \tag{1}
$$
Then $D_n\le K(\lambda-1)\lambda^{n-1}$ and $A_n\le K\lambda^n$ for a constant $K$.

Choose $K\ge1$ for the first bound through $m+L+1$. Since $A_0=1$ and $A_n=A_{n-1}+D_n$, the second bound follows at every stage by summation. For the induction step put $l=n-m$. Use the conditional decomposition of the cited proof. Its prefix $X$ has the original law of $Y_l$ modulo $3^l$ and the multiplier $u=2^{-e}$ where
$$
                e=E_{l-1}+\mathbf1_{\{\text{last prefix gap even}\}}.
$$
Thus $e$ is retained together with $X$ from the revealed data, without any assertion of independence. In the expansion over four independent copies, the lift sum again forces $X_1+X_2=X_3+X_4$ modulo $3^l$. On these tuples use Cauchy on pairs $(1,3)$ and $(2,4)$ in the remaining frequency sum. It costs at most
$$
 \sqrt{C(e_1-e_3)C(e_2-e_4)}
            \le (C(e_1-e_3)+C(e_2-e_4))/2 .
$$

On $\mathbb Z/3^l\mathbb Z$ with normalized counting measure let $g(t)=3^l\Pr(X_1-X_3=t)$ and
$$
      f(t)=3^l\mathbb E[\mathbf1_{\{X_1-X_3=t\}} w(e_1-e_3)] .
$$
Then $0\le f\le g$, $\|g\|_2^2=A_l$ and $D_n\le D\langle f,g\rangle$ by the two equal pair terms. Write $P$ for orthogonal projection onto functions of the residue modulo $3^{l-L-1}$. We have
$$
     0\le Pf\le qPg,\qquad \|Pg\|_2^2=A_{l-L-1}.
$$
The second identity follows by reducing $X$ to that precision. For the first, condition on the first $l-L-1$ gaps of each copy and separately on the parity of the last gap. The residue is determined by this information. There remain $L$ independent fresh gaps in each $e$, giving precisely the shift estimate above.

Divide all inner products by $K\lambda^l$, and let $s,a$ be the normalized values of $\langle f,g\rangle$ and $\langle Pf,Pg\rangle$. Thus $a\le qy$ and
$$
   (s-a)^2\le(1-y)(s-a^2/y).
$$
Indeed the complementary squared norm of $g$ is bounded by the sum of the last $L+1$ increments $D_i$ from the induction hypothesis. For $f$ use $\|f\|_2^2\le\langle f,g\rangle$ and Cauchy on its projection. If $s\ge b>q$, the difference between the two sides is decreasing in $a\in[0,qy]$ since its derivative is $2(a/y-s)$. Substitution of $qy$ gives $s^2-(2qy+1-y)s+q^2 y\le0$. The quadratic at $s=q$ equals $-q(1-q)(1-y)<0$, so (1) forbids $s\ge b$. Thus $D_n\le DK\lambda^l b$, as required.

## Reproduction

Run [the checker](../checks/verify_modulation.py) beside [the original integer check](../checks/verify_ternary_fourth.py). It imports the C++17 law and transform code from there, with modular multiplication and the four prime-field checks unchanged. The parameters are $p=9/14$, $m=17$, $M=3^m$, $L=45$, $D=.005203$, $q=.2711$, $\lambda=1.002177$. Condition (1) and $\lambda\le3^{.00198}$ are checked by rational arithmetic. The latter uses the positive terms for $\log 3$ as in the original script.

Use the original integer majorant at scale $Q=14\cdot2^{56}$ with normalized transform magnitude $F_0$. On primitive frequencies $\|F_0\|_4\le U=.268572031$ and $\|F_0-F\|_4\le E=.000000222$, the latter by bounding every discrepancy by the excess of total mass. Thus $(U+E)^4\le D$ is enough. Replace $F$ by $F_0$ to define $C_0$. The check evaluates $3Q^4 C_0(d)/M$ for $0\le d\le40$. These are integers by summing primitive roots of unity, since their sum vanishes or belongs to $(M/3)\mathbb Z$. They lie between zero and three times the fourth power of the unnormalized total, less than the product of the four primes. The multiplicative orbit of two lists each unit once up to sign through its first $M/3$ terms. Indeed its order is $2M/3$ by the two modular exponentiation checks. Opposite frequencies have equal squared magnitude. This explains the inner product of shifted copies of the array in the check.

Hölder and the triangle inequality give $C(d)^{1/2}\le C_0(d)^{1/2}+2UE+E^2$. For $e_t=\binom{L+t-1}t p^L(1-p)^t$ put
$$
 V=C_0(0)+\sum_{0\le d\le40}(2-\mathbf1_{d=0})(C_0(d)-C_0(0))
                                    \sum_{0\le t\le150-d}e_t e_{t+d}.
$$
Since $C_0(d)\le C_0(0)$, this upper bounds $\mathbb E C_0(E_L-E'_L)$. The check verifies $(\sqrt V+2UE+E^2)^2\le qD$, sufficient by Minkowski. This proves the recurrence at the stated constants. Fourier inversion and Hölder yield the four-copy theorem with arbitrary unit coefficients as in the original estimate.

## Application to barriers at four times

Use [the shift estimates, §4](CollatzBarrierShifts.md) with the following replacement table in its notation. The parameters $\gamma,\eta$ are displayed in millionths as there.

| Row | Ordinary probability | Partner probability | $10^6\gamma$ | $10^6\eta$ |
|---|---:|---:|---:|---:|
| U2 | $11/18$ | $8/13$ | 750 | 82 |
| M2 | $9/14$ | $15/23$ | 1980 | 1270 |
| UB | $119/195$ | $119/195$ | 10 | 32 |
| MB | $9/14$ | $9/14$ | 160 | 1070 |

The new exterior parameter is $p=119/195$, shared by $C$ with $\gamma_b=.000010$. For M2 the ordinary parameter on the ternary side now uses the preceding theorem. The two additional binary bounds and the arithmetic below are checked by [the extended rate script](../checks/verify_barrier_rates.py), run beside `verify_barrier_shifts.py` and `verify_binary_barrier.py`. Use the same weight $1/3$ in all three blocks and set
$$
        c_E=.001305,\qquad c_2=.001314 .
$$
The four row costs are all below $c_2$ and the exterior cost is below $c_E$. U2 has increment less than $1/36$, M2 has increment greater than $5/36+.001980/6$, UB has zero increment and MB exceeds $1/9$. Thus the same cancellation by $R_H$ applies on every block.

Set $z=.05004447+2c_E-3c_2-.000010/12-.000001$. The proof of (D) gives the exponent
$$
 \left(1-.05004447+c_E-3z/7\right)r+(3z/7)G
                 -\log_3(119/76)D_\ell + O(\log r).
$$
In particular $3z/7<.020877$. The resulting bound for the number of starts meeting the four tests is
$$
                       r^{O(1)}2^{.930385r+.429019G}.
$$
Consequently the finite deadline and landing-set theorem admits $\beta=.06961$ using $G=10^{-7}r+1$ and $\gamma=.069614$ there. The improved bound remains ineffective.
