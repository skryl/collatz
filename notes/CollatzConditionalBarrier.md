# Conditional difference moments for the Collatz barrier

Use the notation and seven-part construction of [Mixed barrier](CollatzMixedBarrier.md), abbreviated MB. Instead of separately optimizing two norms of a difference measure, we estimate a single fractional moment by conditioning on the binary residues of the differences. This makes the redundancy in concatenating the seven parts a saving at the full dual exponent.

**Theorem.** Fix an integer $r$ tending to infinity and $0\le G\le .07r$. Put
$$
 \rho=\log_2 3,\quad a=1/\rho,\quad
 S=\lfloor(r-G-20)/15\rfloor,\quad P=7S,\quad \ell=r+P,\quad p=105/172.
$$
Write $N_i$ for the number of odd inputs through $i$ shortcut steps, $D_i=\rho N_i-i$, and $t_0$ for the first $i$ with $\rho N_i\ge P$, infinite if there is none. On every interval of $2^r$ consecutive nonnegative integers,
$$
 \#\{D_{r-S}\ge-G,\ D_\ell\ge-G\}
    \le r^{O(1)}2^{.92851r+.432G}.                              \tag{1}
$$
For every real $D$ we also have
$$
 \#\{t_0\le \lceil P+G\rceil,\ D_\ell\ge D\}
    \le r^{O(1)}2^{.92851r+.02273G-\lambda(p)D},
       \qquad \lambda(t)=\log_3(t/(1-t)).                       \tag{2}
$$
In particular one may use $\beta=.07148$ in the [deadline and first-landing bounds](CollatzDeadline.md) by the same reduction as in MB, with $\eta=10^{-7}$, $\gamma=.071489$, $G=10^{-7}r+1$. These estimates retain the ineffective use of the Subspace Theorem in MB. They bound the number of orbits avoiding a growing target and do not show convergence to one.

## 1. Conditional lifting

Retain one long block $A$, its seven parts and the short terminal block $C$ from MB §§2–3, with $\varepsilon=10^{-9}$.
 Fix the shape as there, in particular all counts, cuts and numerator bounds. For a part $i$ use $u_i$ for its length, $v_i$ its count, $d_i$ its height and $B_i$ its numerator. As there write $d$ for the height of $A$, and abbreviate
$$
 R=\sum_i d_i-d,\qquad E=\sum_i(d_i-u_i),\qquad L=L_A.
$$
Here $L_A$ is the total loss in the fiber estimate MB (8), zero unless some wholly binary parts are short. As in MB suppress polynomial factors in all exponential estimates below.

Take the Bernoulli probabilities specified in §2, retaining the local restrictions without renormalizing. For each $i$ let $w_i(x)$ be the mass of pairs with integer difference $x$ of their $B_i$, keeping the restrictions local to that part. Factor it as
$$
 h_i(t)=\sum_{x\equiv t\bmod 2^{u_i}} w_i(x),\qquad
 w_i(x)=\nu_i(x) h_i(x\bmod 2^{u_i}),
$$
taking $\nu_i=0$ on zero-mass classes. Thus $\nu_i$ sums to at most one on each residue class.
Let $D_A(t)$ denote the mass of pairs with difference of the rounded block contributions $Q$ equal to $2^{6S}t\bmod 2^P$, $t\bmod 2^S$. Write $\mathcal X_t$ for the set of actual coordinate differences $(x_1,\ldots,x_7)$ from those pairs.

These sets satisfy two properties.

1. They are disjoint. The $x_i$ fix the concatenated difference $x$ of the two long-block numerators by MB (4), hence the unrounded difference modulo $2^P$. Rounding the two summands down changes that difference by less than one in absolute value, whereas distinct multiples of $2^{6S}$ have circular distance at least $2^{6S}$.
2. For fixed $t$, all vectors in $\mathcal X_t$ give the **same** concatenated difference $x$. This is exactly the balanced collision implication from [Strong barrier](CollatzStrongBarrier.md) §3.
 At the binary split after part one we have $x=3^{v_2+\cdots+v_7}x_1+2^{u_1}x_{2\ldots7}$. Thus $x_1$ is determined modulo $2^{u_1}$, and upon fixing its integer value the remaining difference $x_{2\ldots7}$ is fixed. Continuing gives
$$
             \sum_{\mathcal X_t}\prod_i\nu_i(x_i)\le1.           \tag{3}
$$

Use $\sigma=14/13$ and $q=7\sigma=98/13$. Bound each pair mass from above by the product over the parts. Jensen's inequality with (3), completing the weights to one at zero if necessary, gives
$$
 D_A(t)^\sigma \le
      \sum_{\mathcal X_t}\prod_i \nu_i(x_i)h_i(x_i\bmod2^{u_i})^\sigma.
$$
Sum over $t$. The union of the $\mathcal X_t$ satisfies MB (7), hence at fixed $x_i$ the number of remaining choices is at most
$2^{\sum_{j\ne i}d_j-6S+l_i+25\varepsilon P}$ up to polynomial factors by MB (8). Apply Hölder with seven equal exponents to the sum on that union. Since
$\sum_{x_i}\nu_i(x_i)^7 h_i(x_i\bmod2^{u_i})^q\le \sum_t h_i(t)^q$,
we get
$$
 \sum_t D_A(t)^\sigma
 \ll 2^{(6/7)(\sum d_i-P)+L/7+25\varepsilon P}
                       \prod_i\bigg(\sum_t h_i(t)^q\bigg)^{1/7}.       \tag{4}
$$
The variables $t$ inside the product run over the corresponding binary residues separately.

Use MB §1 with the real exponent $q$ and the table below. In its extension to several Bernoulli probabilities one may avoid any integrality requirement on $q$. Indeed, peel the first segment of length $u$ from the two words and project their difference modulo $2^u$.
 Within every projected residue, the suffix law after division by $2^u$ is a mixture of affine images with odd slopes of the suffix differences at varying exponents $k$. This follows by conditioning on the two prefixes. Its $q$-norm is bounded by the largest such norm by the triangle inequality, since the affine images are permutations. Taking the $q$-th power and summing over projected residues therefore multiplies the prefix and suffix bounds. Iterate. The one-segment argument MB (2) uses only the triangle inequality.

As in MB §4, divide the projected differences by $3^{v_i}$ and then drop the count restrictions. Thus for segment lengths $u_s$ and losses $\eta_s$ we have
$$
 \sum_t h_i(t)^q\ll 2^{-(q-1)u_i+q\sum_{s\subset i}\eta_s u_s}.
$$
Inserting this into (4) and using $\sum u_i=d+R-E$, $d\ge P-4\varepsilon P$, gives
$$
 \|D_A\|_\sigma\ll
   2^{-85P/98+(85E-7R+13L)/98+\sum_s\eta_s u_s+30\varepsilon P}.
$$
At the terminal block use MB (3) for the exponent $14$ and the unscaled difference measure $D_C$, giving
$\|D_C\|_{14}\ll 2^{-13S/14+\eta_C S}$. Their inner product is the squared $\ell^2$ norm of the sum measure of $A,C$. By Hölder and a square root the latter norm is therefore
$$
 \ll 2^{-P/2+(85E-7R+13L)/196+(\sum_s\eta_s u_s+\eta_C S)/2
                         +15\varepsilon P}.                       \tag{5}
$$
All norms here use counting measure.

## 2. Parameters and cost

For the exterior and $C$ use $p=105/172$, with $\eta_C=.000150$. The following table specifies the Bernoulli probabilities $p_o,p_A$ for ordinary and partner segments, and the ordinary fourth-moment loss $\gamma$ and partner loss $\eta$ in millionths.

| Row | Segment | $p_o$ | $p_A$ | $10^6\gamma$ | $10^6\eta$ |
|---|---|---:|---:|---:|---:|
| U | Unmarked ternary | $14/23$ | $.618$ | 108 | 196 |
| UB | Unmarked binary | $p$ | $p$ | 13 | 61 |
| M | Marked ternary | $11/17$ | $.64867$ | 2100 | 432 |
| MB | Marked binary if $L_H=0$ | $9/14$ | $.64867$ | 160 | 432 |
| H | Marked binary if $L_H>0$ | $.675$ | $.64867$ | 22000 | 432 |

Use [Simultaneous projections](CollatzProjection.md) for the two ternary fourth moments. The binary fourth moments are the primitive test of Strong barrier §6 for UB, [Barrier shifts](CollatzBarrierShifts.md) for MB, and the one-bit bound of Mixed barrier for H. For each fixed shape the row choice is the same in all three assignments of a partner.

Proceed as in MB §5 with (5). Write $h=H_2(a)$, $c(t)=-a\log_2 t-(1-a)\log_2(1-t)-h$.
The geometric mean over the three choices of partner gives the ordinary weight $2/3$ and partner weight $1/3$. The row cost and slope increment are
$$
 \mathcal C=(2c(p_o)+c(p_A))/3+(\gamma+\eta)/6,\qquad
 b=(2\lambda(p_o)+\lambda(p_A))/3-\lambda(p).
$$
Put $c_E=.001279$, $c_1=.001297$ and $c_H=.00825$. The cost $c(p)$ is below $c_E$. The checker gives $\mathcal C<c_1$ except in row H, where $\mathcal C<c_H$.

Use baseline $h+c_E$ per bit with subtraction $\lambda(p)$ per unit excess. Each long block $H$ contributes above baseline at most
$$
 \sum_s [(\mathcal C_s-c_E)u_s-b_s e_s]
       +\frac{85 E_H-7R_H+13L_H}{588}
       +\sum_{\text{marked ternary}}\frac{\gamma_s e_s}{6},
$$
after separating out the common saving $P-(\eta_C/14+20\varepsilon)P$. As in MB (10), $e_s$ is the segment excess, $E_H$ is the sum of marked excesses and $R_H=E_{H,b}-\sum_{\text{unmarked ternary}} e_s$ with $E_{H,b}$ the marked binary part of $E_H$.
The certified increments satisfy
$$
 \begin{aligned}
 &b_U<7/588,\quad b_{UB}=0,\quad b_M>85/588+.00210/6,\quad b_{MB}>78/588,\\
 &b_H>78/588+7(c_H-c_1)+1.43(13/588).
 \end{aligned}
$$
Since unmarked excesses are nonpositive, their terms are covered. For the exceptional row use MB (6), $L_H\le1.43 E_{H,b}$ and $P<7E_{H,b}$, to absorb the loss in $L_H$ and the extra length cost. Thus each block contributes above baseline at most $(c_1-c_E)P$.

Put $\kappa_0=.05004447<1-h$ and $z=\kappa_0+2c_E-3c_1-\eta_C/14-100\varepsilon$.
As in MB the final count has exponent bounded by
$$
 (1-\kappa_0+c_E)r-zP-\lambda(p)D_\ell+O(\log r).
$$
The checker gives
$$
 \kappa_0+7z/15-c_E=\frac{13404833}{187500000}>.07149,\qquad
 7z/15<.02273,\qquad \lambda(p)+7z/15<.432.
$$
This proves (1) and (2) by substitution.

## 3. Verification

Run the [checker](../checks/verify_conditional_barrier.py) beside the [binary checker](../checks/verify_binary_barrier.py), with Python 3.9+ and a C++17 compiler. The four transfer tables use depth $10$ except for row U at depth $9$. The search uses floating point to propose positive integer vectors. Every pair of lifts and mixture of bits in MB (2) is then tested by exact integer arithmetic, with $1+.693147\eta$ in place of $2^\eta$. For the rational power $98/13$, the verifier uses
$$
 y^{98/13}\le y^7(6z^7+7y/z^6)/13
$$
at a positive rational $z$ proposed near $y^{1/13}$, by weighted arithmetic–geometric mean. The other ordinary bounds come from the separate checks cited above. The final rate calculations use exact rational logarithm enclosures.
