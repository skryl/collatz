# A trit difference moment and a larger Collatz descent exponent

Use the notation of [Weighted budget](CollatzWeightedBudget.md), WB. Thus $T$ is the shortcut map, $N_t$ counts odd inputs in $t$ steps, $\rho=\log_2 3$, $D_t=\rho N_t-t$ and $a=1/\rho$.

**Theorem.** On every interval of $2^r$ consecutive nonnegative integers and for real $y$,
$$
           \#\{D_{\lfloor7r/4\rfloor}\ge y\}
                   \ll 2^{.91972r+.347(-y)_+-.20(y)_+}.           \tag{1}
$$
The [deadline and landing estimates](CollatzDeadline.md) hold with $\beta=.08027$, by their barrier input with $\eta=10^{-7}$ and $\gamma=.080279$. In particular, uniformly over $X\ge B\ge4$,
$$
       \frac{\#\{1\le n\le X:\min_{j\ge0}T^j(n)>B\}}X
                                   \ll B^{-.08027}.
$$
The constants are ineffective, as WB uses the Subspace Theorem. These estimates leave convergence to one open.

The gain comes from proving a third moment estimate for the **difference distribution** modulo powers of three. This uses six independent copies of a geometric-gap series. The transfer inequality is analogous to [Mixed barrier](CollatzMixedBarrier.md) §1 but has unbounded branches. We give a finite integer check.

## 1. The third moment

Let $p=63/100$, $b=1-p$, and let $Y=\sum_{i\ge1}3^{i-1}2^{-s_i}$ be the ternary series where $s_i$ are consecutive partial sums of independent positive gaps of law $p b^{j-1}$. With $Y'$ an independent copy put
$$
       f_{n,k}(t)=3^n\Pr(Y-2^kY'\equiv t\bmod3^n),
               \qquad k\in\mathbb Z.
$$
For $\eta=.00520$ we prove
$$
   \sum_{t\bmod3^n}\Pr(Y-2^kY'\equiv t\bmod3^n)^3
                             \ll 3^{(-2+3\eta)n}                   \tag{2}
$$
uniformly in $k$.

Fix $d=8$, $R=3^d$, $K=2R/3$ and $N=3R$. For $n\ge d$, let $F_{n,k}(x)$ be the cubic power mean of $f_{n,k}(t)$ over $t\bmod3^n$ reducing to $x\bmod R$. For a table $A(k,x)$ of periods $K,R$ define
$$
 (\mathcal LA)(k,t)=\sum_{i,j\ge1}3p^2 b^{i+j-2}
    {\bf1}_{3\mid 2^it+2^{k+i-j}-1}\,
        A\left(k+i-j,\frac{2^it+2^{k+i-j}-1}{3}\right),
                                                                    \tag{3}
$$
omitting terms failing the divisibility test. The arguments use ternary arithmetic. Its output has periods $3K,N$, since $2^{3K}\equiv1\bmod N$.

It suffices to have a strictly positive table such that for all $k\bmod3K,\ x\bmod R$,
$$
        \sum_{l=0}^2(\mathcal LA)(k,x+lR)^3
                          \le 3\cdot 3^{3\eta}A(k,x)^3.            \tag{4}
$$
Indeed peeling gaps $i,j$ gives (3) as the recurrence for $f_{n,k}$ applied to $f_{n-1,\cdot}$, using the respective full moduli. Given a fixed lift of $x$ modulo $N$, each contributing affine substitution sends uniform inputs in that class to uniform residues modulo $3^{n-1}$ in its designated class modulo $R$, since the numerator has unit multiplier. Thus if $F_{n-1,k}\le C A(k,\cdot)$ for every $k$, Minkowski in each lift followed by (4) gives $F_{n,k}\le3^\eta C A(k,\cdot)$. Absolute convergence follows from boundedness at each fixed depth. At depth $d$ we can take a fixed $C$ since $F_{d,k}\le R$. Induction and averaging over $x$ yield (2).

## 2. A finite check covering the infinite series

Here is how the [integer checker](../checks/verify_trit_cubic.cpp) upper bounds the left side in (4). Use
$$
 U(k,l)=\sum_{j\ge1}3p b^{j-1}
       {\bf1}_{3\mid l+2^{k-j}-1}\,
            A\left(k-j,\frac{l+2^{k-j}-1}{3}\right).
$$
Set $h_k=0$ for even $k$ and $h_k=2$ for odd $k$, and let $z_k$ be the least residue of $2^k$ modulo $N$. With $H(k,t)=U(k+1,3t+h_k)$,
$$
   H(k,t)=3p A(k,t+\lfloor(z_k+1)/3\rfloor)+b^2H(k-2,t).
$$
Indeed precisely the odd $j$ enter. For $l=3t+h$, $0\le h<3$, the value $U(k+1,l)$ is $H(k,t)$ if $h=h_k$, zero if $h=1$, and $b H(k-1,t)$ otherwise. Finally
$$
    (\mathcal LA)(k,x)=p U(k+1,2x)+b(\mathcal LA)(k+1,2x).          \tag{5}
$$
All trit arguments here use their stated periods.

The checker takes the cap $M=10^{10}$ and checks $1\le A\le M$. Then $U,H,\mathcal LA\le3M$. Process $0\le k<3K$ in descending chunks of at most 256 rows. For each chunk compute $H$ forwards starting 60 rows earlier, with both earlier boundary rows bounded by $3M$. Compute (5) backwards, carrying its rows between chunks and beginning at $k=3K+60$ with the bound $3M$. Round up each division. These steps preserve upper bounds by positivity. They also stay at most $3M$ since $p+b=1$, $p+b^2\le1$.

At each of the $3KR$ required rows the check is that the sum of the three cubed upper bounds, times $10^6$, is at most
$$
          3\cdot1017220\cdot A(k,x)^3 .
$$
This suffices for (4) because
$$
        1.017220<(1+1.09861\,\eta)^3<3^{3\eta}.
$$
The comparison uses unsigned 128-bit integers. Both sides are below $10^{38}$, and prior integer recurrence numerators are below $10^{15}$. The first part of the program is a floating search for the table, using successively finer powers of three and merging cyclic lifts in the search. No numerical tolerance or identity specific to the search is used in the verification. Compile the program with a C++17 compiler supporting the unsigned integer type `__uint128_t`.

## 3. Application to the endpoint count

Add one positive-excess option to WB §§2–3. Use the Bernoulli probability $p$ above. On a piece of length $u$ and count $v$, project the numerator $B$ of SF §1 to $B/2^u$ modulo $3^v$. This reads a word of $v$ positive gaps in reverse, with any unused initial zeros omitted. Indeed a one in position $l$, counted from zero, contributes $2^{l-u}$ times three to the power of the number of later ones. If we append fresh independent bits to the reversed Bernoulli sequence and release all length and count restrictions, the resulting sum has the law of $Y$ modulo $3^v$.

The projection is a homomorphism on integer differences. For the difference subprobabilities $w_j(x)$ at the Bernoulli weights, summing over projection classes and using (2) with $k=0$ gives
$$
       \sum_x w_j(x)^3\ll 2^{-(2-3\eta)\rho v}.
$$
Thus in the notation of [Endpoint](CollatzEndpoint.md) §3 and WB the option is
$$
          b_i=\tfrac13,\qquad C_i=c(p)+\eta/2,\qquad
                       s_i=\lambda(p)-\eta/2 .
$$
In fact $(1-1/3)\rho v-(2-3\eta)\rho v/3=\eta\rho v$ in the squared-norm bound before the square root. The count, height and pair rounding errors remain as in WB (2). The conversion to counting measure on words is unchanged since the word probabilities are constant at fixed count.

The [rational checker](../checks/verify_trit_rates.py) verifies WB (6) for $L=7/4$, $A=.91972$, $B=.347$, using this enlarged list with $\beta_0=1/7$. There is strict budget feasibility since $1/8<1/7$. This proves (1).

## 4. Fixed times and compression

The fixed-time conclusions of WB §4 hold for the row of (1). There replace $.87$ by $.88$, since $7/8<.88$ and $.88+\xi<.91972+.694\xi$ when $0\le\xi\le.07$. The shortcut intercept on a continuing branch is bounded by $2^{.65r}$ because $(\rho-1)a(7/4)<.65$.

For an interval $I$ of $n\ge2$ consecutive nonnegative integers and $k=\lceil\log_2 n\rceil$, the rate checker also verifies
$$
      |\{(T^t y,N_t(y)):y\in I\}|\ll n^\nu
                         \qquad(t\ge Ck)
$$
by the schedule of WB §4 using the constants of (1).

| $C$ | $\nu$ | Stages before binary count |
|---:|---:|---:|
| 2 | .93818 | 1 |
| 3 | .92944 | 2 |
| 4 | .92405 | 2 |
| 5 | .92173 | 3 |
| 6 | .92073 | 3 |
| 7 | .92013 | 4 |
| 8 | .91996 | 5 |
| 9 | .91982 | 5 |
| 10 | .91978 | 6 |
| 12 | .919732 | 7 |
| 15 | .9197214 | 8 |
| 18 | .91972015 | 10 |
| 20 | .91972005 | 11 |

In particular $C=18$ improves the depth parameter and octave candidate exponent of [Compression](CollatzCompression.md) §7 to $.91972015$. As in WB, any exponent $\nu>.91972$ suffices for simple trajectory visit counts at a suitable constant time multiplier. These upper bounds do not verify the finite trace comparisons.
