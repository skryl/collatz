# Adaptive precision for short Collatz descent

Let $N_i$ count odd inputs of the shortcut map $T$ through $i$ steps and put
$\rho=\log_2 3$, $a=1/\rho$, $h=H_2(a)$, $D_i=\rho N_i-i$.
We use [Mixed barrier](CollatzMixedBarrier.md), MB, and [Conditional barrier](CollatzConditionalBarrier.md), CB.

**Theorem.** For $0\le G\le.07r$, in any interval of $2^r$ consecutive nonnegative integers,
$$
 \#\{D_i\ge-G\text{ throughout }0\le i\le\lfloor1.471r\rfloor\}
           \le r^{O(1)}2^{.928318r+.437G}.                    \tag{1}
$$
Consequently [Deadline](CollatzDeadline.md) holds with $\beta=.07168$. Use $\eta=10^{-7}$, $G=\eta r+1$ and $\gamma=.071681$ in its barrier input. The constants remain ineffective.

The precision $P$ will depend on the parity word. We make the three blocks fill the available time up to a terminal constraint. When the blocks have high excess, the larger precision offsets part of the cost of estimating their collision probabilities. A weighted version of the fiber estimate is needed since the third block may start as late as time $r$.

## 1. Choosing the precision

Put $\varepsilon=10^{-9}$, $J=\lceil G+10\varepsilon r\rceil$. Use heights $d$ of MB (4) on intervals of the word, with $d(s,t)$ denoting the height on $[s,t)$ and $d(s,s)=0$. The height is nondecreasing under inclusion. Adding a letter on either end increases it by at most $\rho$, by subadditivity.

For $S\le S_*=\lfloor .471r/7\rfloor$ set $P=7S$, $\ell=r+P$ and define
$$
 F(t)=\max_{J\le b\le t}\min(d(J,b),d(b,t)),\qquad
 M(S)=\max_{J\le t\le r}\min(F(t),d(t,r+6S)).
$$
The cuts and $S$ are integers. Both maxima are taken over nonempty sets for large $r$. The function $F$ is nondecreasing with increments at most $\rho$, and $M$ is nondecreasing. Choose the largest $S\le S_*$ such that
$$
                          M(S)\ge (1-2\varepsilon)P.
$$
This includes at least $S=\lfloor(r-J)/15\rfloor$ since three intervals of length $P$ fit with second endpoint at most $r$. In particular $P>.4r$ for large $r$.

We can take three successive blocks starting at $J$ of heights $d_H$ satisfying
$$
                  P-4\varepsilon P\le d_H\le P-\varepsilon P
$$
with second endpoint at most $r$ and third endpoint at most $r+6S$. Indeed at $S=S_*$ one may stop each block when the threshold is first reached. Such stops fit by the qualifying cuts, monotonicity under inclusion and the bound on single-letter changes.

At $S<S_*$ we have $M(S)\le(1-2\varepsilon)P+7$ by maximality and monotonicity. In the outer maximum take the first $t$ with $F(t)\ge d(t,r+6S)$, or $t=r$ if none. In the crossing case both heights $F(t),d(t,r+6S)$ are within $2\rho$ of $M(S)$, since the two functions cross with bounded increments. Otherwise $F(r)=M(S)$ and we stop the third block from $r$ on reaching the threshold.
In the inner maximum at this $t$ choose the first $b$ with $d(J,b)\ge d(b,t)$. Both values are within $2\rho$ of $F(t)$. Thus all the displayed height bounds hold for large $r$.

Write $\Delta_H=d_H-u_H\ge0$ for each block, $u_H$ its length. When $S<S_*$ the construction gives
$$
       15S\ge r-J+\Delta_1+\Delta_2+\min(\Delta_3,S).       \tag{2}
$$
In the crossing case the three lengths sum to $r+6S-J$ and the heights sum to at most $21S$. In the other case the first two lengths sum to $r-J$ and their heights sum to at most $14S$.

Use the last $S$ steps for $C$. Inside each block take the cuts, marks and sides of MB §2. Fix the shape, including $S$, all cuts, lengths and counts in the indicated segments, and for the collision estimates fix all exterior letters. There are only polynomially many shapes. The source test still uses precision $P$ since $\ell=r+P$. For any block starting at time $s$ with full prefix odd count $n$ through its end, put $m=\ell-s-S$. We have
$$
                 m\ge 6S,\qquad m\ge u_H,\qquad \rho n\ge P.      \tag{3}
$$
Indeed $s\le r$, and the end is no later than $\ell-S$. At any time $v$ within the first block, $\rho N_v\ge v-G\ge(v-J)+10\varepsilon r$. Taking the maximum over these times in the height formula yields $\rho n\ge d_1+10\varepsilon r\ge P$ there. The later counts suffice as well.

## 2. A weighted fiber estimate

The ordinary fourth-moment argument is unchanged. Balanced collisions imply zero concatenated numerator difference by [Strong barrier](CollatzStrongBarrier.md), §3, since $m+S\ge P$, $\rho n\ge P$ and $d_H\le P-\varepsilon P$. For a paired block use the notation $D_A(t),\mathcal X_t,\nu_i,h_i$ of CB §1, and use $u_i,v_i,d_i$ for lengths, counts and heights of **parts** in this section. We replace the fiber bound MB (8) with
$$
 \sum_{(x_j)_{j\ne i}}\prod_{j\ne i}\nu_j(x_j)
       \ll 2^{\sum_{j\ne i}d_j-6S+20\varepsilon P},             \tag{4}
$$
for fixed $x_i$ and vectors in $\bigcup_t\mathcal X_t$. Here and below polynomial factors in $r$ are suppressed.

Recall why the weights matter. For any string of consecutive parts, fixing the concatenated difference modulo two to the power of the string length makes the sum of products of its $\nu_j$ at most one. The first coordinate is determined modulo $2^{u_j}$ by the concatenation formula and $\nu_j$ sums to at most one there. On fixing its integer value the remainder is determined modulo the corresponding power of two, giving the assertion by induction.

In (4) use the strings to the left and right of part $i$. Partition the ranges of their concatenated differences into intervals of lengths
$$
              2^{b_L-10\varepsilon P},\quad 2^{b_R-10\varepsilon P},
           \qquad b_L=(i-1)S,\quad b_R=(7-i)S.
$$
An empty string has just one difference. The height of each nonempty string is at least the corresponding $b-5\varepsilon P$ by MB §2 and at most the sum of its part heights. Hence the number of boxes is bounded by the right side of (4).

We show that all left differences in one box agree modulo the binary power of the left length, and at fixed left difference all right differences agree modulo the binary power of their length. The preceding observation then bounds the mass per box by one.

For two vectors in the box let $x,z$ be the changes in the left and right differences. Put $u=\sum_{j\le i}u_j$, $v=\sum_{j\ge i}v_j$. As in MB (7), a pair with rounded difference divisible by $2^{6S}$ has unrounded source phase within $2^{-P}$ of a multiple of $2^{-S}$. Multiply by $2^S$, subtract for the two vectors and clear the inverse power of three. Thus
$$
 X=3^v x,\quad Y=2^u z,\quad Z=3^n w,\qquad
 X+Y+Z\equiv0\bmod 2^m,\qquad |w|\le2^{m-6S+1}.
$$
From the prefix height bounds,
$\rho v\le P-b_L$ and $u\le P-b_R$. Therefore
$$
               |X|+|Y|\le2^{P-10\varepsilon P+1}.
$$

If $Z=0$, then $2^u\mid x$ since $m\ge u$, and when $x=0$ also $2^{m-u}\mid z$. These suffice by (3). Suppose $Z\ne0$, so $|Z|\ge 2^P$. Apply the rational $S$-adic Subspace Theorem as in MB §3, using only nonzero coordinates. The case $X=Y=0$ needs no proof. Take coordinate forms at infinity and at three. At two replace the $Z$ form by the sum of coordinates. The product is bounded by
$$
              \max(1,|x|)\max(1,|z|)|w|\,2^{-m}
                          \le 2^{1-10\varepsilon P}.
$$
The factor $2^u$ of $Y$ cancels at two since its coordinate form was retained. The height is at most $2^{O(P)}$. Thus some member of a fixed finite list of nontrivial integer relations holds. The coefficient of $Z$ must vanish for large $P$ by size, so there must be two other nonzero coordinates and a relation $a'X+b'Y=0$ with $a'b'\ne0$. This gives $2^u\mid a'x$. Since $u_i\gg S$ by the lower height bound and $d_i\le\rho u_i$, we get $2^{u-u_i}\mid x$ for sufficiently large $P$. This proves both congruence assertions and (4).

Apply Jensen's inequality as in CB §1 with $\sigma=14/13$. Hölder on the union of the disjoint sets $\mathcal X_t$ now uses the measure with mass $\prod_i \nu_i(x_i)$, leaving only the factors $h_i^\sigma$ in the integrand. For the $i$th Hölder factor, (4) applies to the other coordinates, then
$$
         \sum_{x_i}\nu_i(x_i)h_i(x_i\bmod 2^{u_i})^{7\sigma}
                    \le\sum_t h_i(t)^{7\sigma}.
$$
This is CB (4) with $L=0$. Consequently CB (5) holds here with $L=0$ without the original restriction on the start of the third block.

## 3. Costs and conclusion

For $S=S_*$ use exactly the CB parameters. Its cost calculation now applies by §2. In detail, writing
$$
        k_0=.05004447,\qquad
        z_*=k_0+2(.001279)-3(.001297)-.00015/14-100\varepsilon,
$$
the exponent is at most
$$
             (1-k_0+.001279)r-z_* P+\lambda(105/172)G
$$
up to $O(\log r)$, where $\lambda(t)=\log_3(t/(1-t))$. Since $P=.471r+O(1)$ this suffices for (1).

Otherwise use $p=74/121$ for exterior and $C$, $\eta_C=.000185$, and the following table in the notation of CB §2. Moment losses are in millionths.

| Segment | $p_o$ | $p_A$ | $\gamma$ | $\eta$ |
|---|---:|---:|---:|---:|
| Unmarked ternary | $14/23$ | $.61973$ | 108 | 90 |
| Unmarked binary | $p$ | $p$ | 13 | 60 |
| Marked, either side | $11/17$ | $.64528$ | 2100 | 326 |

Use [Simultaneous projections](CollatzProjection.md) on the ternary side. The [checker](../checks/verify_balanced_stopping.py) uses the CB finite transfer routine for the partner and $C$ losses, the binary fourth-moment test of Strong barrier at depths $16,12$ for the unmarked and marked binary segments, respectively, and rational logarithm enclosures for the numerical inequalities. It needs the two preceding checkers for the conditional and binary barriers, Python 3.9+ and a C++17 compiler.

Put $c_E=.001146,\ c_1=.001167,\ \delta=.00875$. The cost and slope calculation of CB §2 uses
$$
   c(t)=-a\log_2 t-(1-a)\log_2(1-t)-h,\quad
   \mathcal C=(2c(p_o)+c(p_A))/3+(\gamma+\eta)/6,\quad
   b=(2\lambda(p_o)+\lambda(p_A))/3-\lambda(p).
$$
Here $c(p)\le c_E<c_1$ and every $\mathcal C<c_1$. For unmarked binary segments $b=0$, for unmarked ternary segments $b<7/588-\delta$, and for marked segments
$$
               b>\max(78/588,\ 85/588+.0021/6-\delta).
$$
By CB §2 with $L=0$, above the baseline $h+c_E$ per bit with subtraction $\lambda(p)$ per unit excess, each long block costs at most
$$
 \sum_s [(\mathcal C_s-c_E)u_s-b_s e_s]
       +\frac{85 E_H-7R_H}{588}
       +\sum_{\text{marked ternary}}\frac{\gamma_s e_s}{6}
       \le (c_1-c_E)P+\delta\Delta_H .
$$
Indeed $R_H$ is the marked binary excess minus the unmarked ternary excess. The marked excesses are nonnegative and the unmarked ones nonpositive. Thus the only extra terms allowed by the slopes are $\delta e_s$ on the ternary side. These sum to $\delta\Delta_H$ since that side is the suffix from the whole maximizing cut.

After summing and writing
$$
                z=k_0+2c_E-3c_1-\eta_C/14-100\varepsilon
$$
the count exponent up to $O(\log r)$ is at most
$$
           (1-k_0+c_E)r-zP+\lambda(p)G
                      +\delta(\Delta_1+\Delta_2+\Delta_3).
$$
But $d_H\le\rho u_H$ implies $\Delta_3\le(1-a)P=7(1-a)S$. Since $\delta\cdot7(1-a)<7z/15$, (2) bounds this exponent by
$$
           (1-k_0+c_E-7z/15)r+\lambda(p)G+(7z/15)J .
$$
This proves (1), using $k_0-c_E+7z/15>.0716821$, $J\le G+10\varepsilon r+1$ and $\lambda(p)+7z/15<.437$.
