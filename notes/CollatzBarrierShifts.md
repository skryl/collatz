# Saving a factor from the shifts in the barrier estimate

Write $D_i=\rho N_i-i$, $\rho=\log_2 3$, $N_i$ the number of odd inputs in $i$ shortcut steps, and $h=H_2(1/\rho)$. Assume
$$
 0\le G\le .07r,\qquad
 S=\lfloor(r-G-20)/7\rfloor,\qquad P=3S,\qquad \ell=r+P.
$$
In an arbitrary interval of $2^r$ consecutive nonnegative integers, the number of starts with $D_i\ge-G$ throughout $0\le i\le\ell$ is
$$
                         \ll r^{O(1)}2^{.930588 r+.438G}.          \tag{A}
$$
The same conclusion holds if the inequalities are imposed through the first $\lceil P/\rho\rceil$ odd inputs and at the four times $r,r+S,r+2S,\ell$. We use the first of these requirements in §2. This estimate is ineffective.

Consequently the [finite deadline and landing-set theorem](CollatzDeadline.md) holds with $\beta=.06941$. Use $\eta=10^{-7}$, $\gamma=.069411$ in its barrier input. Also the adaptive stopping construction in §§1–3 of [joint image compression](CollatzCompression.md) works with $A=.930588$, $B=.438$, since it stops at the first violation over all times through $\ell$. In particular any fixed exponent strictly greater than $.930588$ is admissible there at sufficiently large constant times $\lceil\log_2 m\rceil$. For the four-time application to candidate values in §5 of that note use (D) below.

## 1. Summing the collision shifts

Use the notation, estimates and block construction of the [one-third precision argument](CollatzStrongBarrier.md), abbreviated SB. Put $\varepsilon=10^{-7}$. For each of its three long blocks $H$ with parts $1,2,3$, lengths $u_i$, counts $v_i$, heights $d_i$ and whole height $d$, write
$$
        R_H=\sum_i d_i-d,\qquad E_H=\sum_i(d_i-u_i).
$$
Thus $R_H\ge0$ by subadditivity. In SB (11), for the chosen partner $A$ one can insert the factor
$$
                              2^{-R_A/3}.                           \tag{B}
$$
All binary sixth-moment estimates used there remain valid with a bounded number of probability changes within a part by the mixed-segment argument of SB §6.

Indeed let $D_i^*$ be the nonnegative integer-difference masses of SB §4. Let $d_i^*(z)$ be their pushforward modulo $2^{u_i}$. Put
$$
 H_i(s)=\sum_x (D_i^*(x)D_i^*(x+s))^3,\qquad
 U_i=\sum_{z\bmod2^{u_i}}d_i^*(z)^6 .
$$
For every residue $b$ modulo $2^{u_i}$,
$$
 \sum_{s\equiv b\bmod2^{u_i}} H_i(s)
 \le \sum_z d_i^*(z)^3d_i^*(z+b)^3\le U_i.
$$
The first inequality groups pairs by their residues and uses $\sum_x p_x^3\le(\sum_x p_x)^3$ on each fiber. The second is Cauchy.

Write $\mathcal H$ for the possible shift vectors $s_i=x_i'-x_i$ from SB (12). Every such vector satisfies
$$
       3^{v_2+v_3}s_1+2^{u_1}3^{v_3}s_2+2^{u_1+u_2}s_3=0.
$$
Thus $s_1\equiv0\bmod2^{u_1}$, $s_2\equiv-3^{v_2}s_1/2^{u_1}\bmod2^{u_2}$, and $s_3$ is uniquely determined by the other two coordinates. Summing in reverse order gives
$$
        \sum_{\mathcal H}\prod_{i=1}^3 H_i(s_i)\le U_1U_2U_3.
$$
For a fixed shift, apply Hölder with three exponents equal to three to the three factors $D_i^*(x_i)D_i^*(x_i+s_i)$ over the triples in SB (13), retaining the same size bounds. The three fiber bounds there give
$$
 O(P^2) 2^{\frac23(\sum_i d_i-3S)+12\varepsilon P}
                         \prod_i H_i(s_i)^{1/3}.
$$
Summing the last product over shifts costs at most $|\mathcal H|^{2/3}(U_1U_2U_3)^{1/3}$ by Hölder. The $U_i$ are bounded by SB (3) as in its proof of (11), by dropping the prescribed counts after reduction modulo $2^{u_i}$. Since $|\mathcal H|\ll P^2 2^{R_A}$ this replaces $R_A$ by $2R_A/3$ in that step, proving (B).

## 2. Paying for unmarked and marked segments

Use the geometric mean over choices of partner in SB §5 with weights $w=63/200$ for the first block and $W=137/400$ for each other block. They sum to one. The words satisfying a fixed shape have the same segment counts throughout the comparison. The parameter on each segment depends on its block and on whether that block is ordinary or the partner. The whole maximizing cut is chosen among the three part cuts. The binary side lies before that whole cut and the ternary side after it. This distinction is used even when the block serves as partner.

In the table U means unmarked and M marked, as defined in SB §2. Use rows U1 and M1 for the whole first block. For either later block use U2 and M2 on the ternary side, UB and MB on the binary side. The loss $\gamma$ is for the ordinary fourth moment and $\eta$ for the partner sixth power of differences.

| Row | Partner weight $x$ | Ordinary probability $p_o$ | Partner probability $p_a$ | $10^6\gamma$ | $10^6\eta$ |
|---|---:|---:|---:|---:|---:|
| U1 | $w$ | $11/18$ | $8/13$ | 750 | 82 |
| M1 | $w$ | $9/14$ | $43/67$ | 4375 | 414 |
| U2 | $W$ | $11/18$ | $8/13$ | 750 | 82 |
| M2 | $W$ | $9/14$ | $13/20$ | 4375 | 840 |
| UB | $W$ | $115/189$ | $115/189$ | 10 | 47 |
| MB | $W$ | $9/14$ | $9/14$ | 160 | 1070 |

Use U1 also on the first $J$ bits outside the first block, interpreting its partner probability as the choice when that block is the partner. Elsewhere on exterior bits and on the last short block $C$ use $p=115/189$ in every choice, with $\gamma_b=.000010$ on $C$. As usual the exterior bits have total mass at most one before taking reciprocal weights.

For $a=1/\rho$ put $c(t)=-a\log_2 t-(1-a)\log_2(1-t)-h$ and $\lambda(t)=\log_3(t/(1-t))$. The base slope is $\lambda=\lambda(p)$. For a table row put
$$
      \mathcal C=(1-x)(c(p_o)+\gamma/4)+x(c(p_a)+\eta/2),
       \qquad b=(1-x)\lambda(p_o)+x\lambda(p_a)-\lambda .
$$
These are the cost per bit over $h$ and slope increment in the reciprocal weight comparison, including the moment losses in the cost. To be precise, after the common factor $2^{-P+(\gamma_b/12+10\varepsilon)P}$ of SB (14), every long block of length $u$ contributes to the exponent
$$
   \sum_{\rm segments}\big((h+\mathcal C)u_s-(\lambda+b)e_s\big)
     +\frac{x}{12}(5E_H-R_H)
     +\sum_{\rm marked\ ternary}\frac{(1-x)\gamma}{4}e_s,           \tag{C}
$$
as an upper bound, where $e_s$ is segment excess. In fact the ordinary ternary loss is proportional to $u_s+e_s$, for which we discard negative excesses. The binary side uses $u_s$ exactly. The term involving $R_H$ is from (B) after taking a fourth root.

Use the constants
$$
    c_E=.001540,\qquad c_1=.001236,\qquad c_2=.001550,\qquad
    \delta=c_E-c_1.
$$
The finite check in §3 gives $c(p)\le c_E$, $\mathcal C\le c_1$ in the first block and $\mathcal C\le c_2$ in the others. For either U1 or U2 the increment is $b\le x/12$, and $b_{\rm U1}>0$. The MB increment exceeds $W/3$, and UB has increment zero. In M1 and M2,
$$
        b\ge 5x/12+(1-x)\gamma/4+
                    \begin{cases}\delta &\text{M1},\\0&\text{M2}.\end{cases}
$$

In either later block the sum of the marked excesses is $E_H$. Further,
$$
     R_H=\sum_{\rm marked\ binary} e_s
                           -\sum_{\rm unmarked\ ternary}e_s .
$$
Indeed $d-u$ is exactly the excess on the ternary side at the maximizing cut, and $R_H=E_H-(d-u)$. Thus (C) requires only $W/3$ per marked binary excess and saves $W/12$ per unit of unmarked ternary deficit. The inequalities above pay for all extra terms because the marked excesses are nonnegative and the unmarked ones nonpositive.

For the first block $H$ let $F=-\min_{0\le i\le t_0} D_i$ as in SB, so $F\le G$ by the barrier through $t_0$. The total unmarked deficit equals
$$
        -\sum_{\rm unmarked}e_s=R_H+d-\rho v
                      \le R_H+D_J+F ,
$$
where $v$ counts all its ones. This uses $d=\rho N_{t_0}-J-\min_{J\le i\le t_0}D_i$. The increment on the exterior prefix of length $J$ contributes $-b_{\rm U1}D_J$. Combining these terms with $-wR_H/12$ in (C) costs at most $b_{\rm U1}G$. The marked increment pays all other extra terms with saving $\delta E_H$. Since $c_1<c_E$ we must retain that saving when replacing the first length by $P$. By SB (4),
$$
      (c_1-c_E)u-\delta E_H=-\delta(u+E_H)
                 \le -\delta d\le(c_1-c_E)P+4\delta\varepsilon P .
$$
For the remaining two lengths the replacement by $P$ uses $c_2\ge c_E$. The exterior bits pay at most $c_E$ per bit over $h$, including the prefix of length $J$ since U1 already satisfies the stronger bound with its moment losses included.

The remaining common slope term is at most $\lambda G$. The full exponent, up to $O(\log r)$, is therefore at most
$$
 h(r+P)+c_E(r-2P)+(c_1+2c_2)P+(\lambda+b_{\rm U1})G
                          -P+(\gamma_b/12+11\varepsilon)P.
$$
Take $k_0=.05004447<1-h$ and $z=k_0+2c_E-c_1-2c_2-\gamma_b/12-11\varepsilon$. Substituting $P=3(r-G)/7+O(1)$, the coefficient of $r$ is at most $1-(k_0+3z/7-c_E)$ and that of $G$ is at most $\lambda+b_{\rm U1}+3z/7$. The first saving is $4858909/70000000>.069412$ and the second coefficient is below $.438$. This proves (A).

## 3. Reproduction

Use the [ternary fourth moment](CollatzTernaryFourth.md) at $11/18$ and $9/14$. Run `python3 checks/verify_barrier_shifts.py` alongside [the original binary script](../checks/verify_binary_barrier.py), with Python 3.9+, a C++17 compiler and GMP development files. The [extra checker](../checks/verify_barrier_shifts.py) computes the necessary binary fourth moments and sixth powers of differences by the exact integer calculation of SB §7. GMP multiplies the two packed nonnegative integers, with the same no-carry width and little-endian byte order. Depths range from 12 through 22. All inequalities, including the slope comparisons and costs, use exact rational comparisons and convergent-series enclosures as in SB.

## 4. Retaining just four checks

If one imposes the barrier only at $r,r+S,r+2S,\ell$, then one can replace (A) by
$$
                   \ll r^{O(1)} 2^{.930625 r+.424042G}.           \tag{D}
$$
This version can be used in the four-time application of the [image compression note](CollatzCompression.md). Use the treatment of the later blocks in §2 on **all three** long blocks. The partner weights are now $x=1/3$ throughout. Replace the base parameter by $p=95/156$ on all exterior bits, including the first $J$ bits and the final $C$. Keep $\gamma_b=.000010$. The new table is

| Row | Ordinary probability | Partner probability | $10^6\gamma$ | $10^6\eta$ |
|---|---:|---:|---:|---:|
| U2 | $11/18$ | $8/13$ | 750 | 82 |
| M2 | $9/14$ | $85/131$ | 4375 | 716 |
| UB | $95/156$ | $95/156$ | 10 | 49 |
| MB | $9/14$ | $9/14$ | 160 | 1070 |

Now $c(p)<c_E=.001471$ and $\mathcal C<c_2=.001482$ throughout the table. The checker verifies the same increment inequalities for later blocks in §2. In particular U2 costs at most $x/12$ per unmarked ternary deficit and MB pays at least $x/3$ per marked binary excess. Thus (C) applies with the same cancellation via $R_H$ on every block, without using $F\le G$. With only the four inequalities, the first block construction itself remains unchanged since $F\le t_0-\lceil P/\rho\rceil$ by counting zeros.

With $c_2>c_E$ there is no cost from any length shortfall. The exponent up to $O(\log r)$ is
$$
  \le h(r+P)+c_E(r-2P)+3c_2P-\lambda(p)D_\ell
                        -P+(\gamma_b/12+10\varepsilon)P.
$$
Set $z=k_0+2c_E-3c_2-\gamma_b/12-10\varepsilon$. Before applying $D_\ell\ge-G$ the bound becomes
$$
 (1-k_0+c_E-3z/7)r+(3z/7)G
             -\log_3(95/61) D_\ell+O(\log r).
$$
Here $3z/7<.020803$, and the individual cost used for the final block $C$ is $(c_E+\gamma_b/4)S$ above its base entropy and slope terms. These comparisons and (D) use the same checker, with additional binary depths 16 and 22 at $95/156$ and $85/131$, respectively.
