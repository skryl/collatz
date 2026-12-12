# Sorting fragments for a stronger Collatz descent bound

Let $N_i$ count odd inputs in the first $i$ shortcut steps, $\rho=\log_2 3$, $a=1/\rho$ and $D_i=\rho N_i-i$. Put $h=H_2(a)$ with binary entropy in bits.

**Theorem.** For $0\le G\le.07r$, in any interval of $2^r$ consecutive nonnegative integers,
$$
 \#\{D_i\ge-G\text{ for every }0\le i\le\lfloor31r/21\rfloor\}
                     \ll 2^{.926968r+.466G}.                    \tag{1}
$$
In particular the [deadline and landing estimates](CollatzDeadline.md) hold with $\beta=.07303$. Take $G=10^{-7}r+1$, $\gamma=.073031$ in their barrier input. The constants are ineffective because of the Subspace Theorem. This result concerns descent to growing targets. It does not imply convergence to one.

We use [Strong barrier](CollatzStrongBarrier.md), SB, [Mixed barrier](CollatzMixedBarrier.md), MB, and [Simultaneous projections](CollatzProjection.md), SP. The key is that disjoint fragments can occupy **arbitrary** positions in the parity word. This allows sorting them by the proportion of odd steps. We use the lowest-slope fragments together in a second moment and leave two other families for fourth moments.

## 1. Disjoint fragments

Fix a sufficiently small $\epsilon>0$. In this note the constants in $O(\epsilon r)$ are absolute. The constants and degrees in polynomial factors in $r$ may depend on $\epsilon$. Write
$$
 J=\lceil G+3\epsilon r\rceil,\qquad
 S=\left\lfloor\frac{r-J}{21}\right\rfloor,\qquad
 P=10S,\qquad \ell=r+P .
$$
Work with words of length $\ell$, numbering positions from zero. Use the full barrier condition up to $\ell$, which is enough for the proof. An interval $[s,s+u)$ of the word has local counts $n_i=N_{s+i}-N_s$, $v=n_u$, and
$$
 B=\sum_{i=0}^{u-1}e_{s+i}2^i3^{v-n_{i+1}},\qquad
 d=\max_{0\le i\le u}\{i+\rho(v-n_i)\},
$$
where $e_j\in\{0,1\}$ is the parity. We have $B\le u2^d$, $d\ge\max(u,\rho v)$. For any piece from $s\ge J$ to $s+u$ put $n=N_{s+u}$. Its contribution to the normalized source modulo one is
$$
      L(B)=\frac{-3^{-n}B\bmod2^{\ell-s}}{2^{\ell-s}} ,
$$
using a modular inverse. This follows directly from the affine identity as in SB §2. Write $Q=\lfloor 2^P L(B)\rfloor$ modulo $2^P$. We also use the same $L$ on signed arguments.

**Separation.** Consider any bounded number of disjoint pieces $[s_j,s_j+u)$ with starts $s_j\ge J$, ordered chronologically, with $n_j=N_{s_j+u}$ fixed. Suppose the sum of their lengths is at most $P$. For a fixed constant $C$, if integers $x_j$ satisfy
$$
 |x_j|\le2^{(1-\epsilon)u},\qquad
           \left\|\sum_j L_j(x_j)\right\|_{\mathbb R/\mathbb Z}
                              \le C2^{-P},                      \tag{2}
$$
then every $x_j=0$ for all sufficiently large $r$. Here and below we take $u\gg_\epsilon r$.

Indeed let $N=N_\ell$ and clear denominators in (2). We get
$$
 X_j=2^{s_j-J}3^{N-n_j}x_j,\quad W=3^N w,\quad
 W+\sum_j X_j\equiv0\pmod{2^{\ell-J}},\qquad
 |w|\le C2^{\ell-J-P}.
$$
The barrier at $s_j+u$ gives $|X_j|\le 3^N 2^{G-J}$. Suppose $w\ne0$ and retain just the nonzero $X_j$.

Apply the rational $S$-adic Subspace Theorem in the form used in SB §3, with places $\infty,2,3$. At infinity and three take the coordinate forms. At two retain the $X_j$ and replace the $W$ form by the displayed sum. The product of all the absolute values is at most
$$
 2^{-(\ell-J)}|w|\prod_j|x_j|\le C 2^{-\epsilon P}.
$$
The height is between $3^N\gg 2^{\ell-G}$ and $2^{O(r)}$, so the vectors satisfy one of finitely many fixed rational linear relations. Each such relation valid for large $r$ must have coefficient zero on $W$ by its dominance over all $X_j$. Eliminate one $X_j$ by the relation, substituting into the form at two. The reduced system has the same coordinate forms except for a form $W+\sum_j c_jX_j$ with fixed rational coefficients at two. This form has the original value at the vector and coefficient one on $W$. Thus the argument repeats with the very same product bound, since the remaining $|x_j|$ are at least one. Induction through the finitely many possible relations leaves just $W$ with $2^{\ell-J}\mid W$, impossible by the bound on $w$. This proves $w=0$. In the resulting congruence the first $x_j$ must be divisible by $2^u$, since the factor of three is odd and all subsequent starts are at least $u$ later. Hence it vanishes, and the same holds successively for every piece. This proves separation.

**Box bound.** Use signed differences of two or balanced sums of four $Q$ values in each piece, and let $x_j$ be the corresponding integer differences or sums of its $B$ values. Require the total rounded sum to be a prescribed residue modulo $2^P$. Then the number of possible vectors of integers $(x_j)$ is at most
$$
             r^{O_\epsilon(1)}
                  2^{\sum_j(d_j-u)+\epsilon P}.                 \tag{3}
$$
Indeed cover $[-4u2^{d_j},4u2^{d_j}]$ by intervals of length $2^{(1-\epsilon)u}$. Two solutions in the same box satisfy (2) on subtraction, rounding contributing only a bounded number of units. This also works when other pieces have fixed integer differences, since these contributions cancel in the unrounded subtraction.

## 2. Choosing and sorting the pieces

Use $31H$ consecutive equal pieces of length $u=\lfloor S/H\rfloor$ starting at $J$, for a bounded positive integer $H$ that may depend on the word. The $J$ initial bits and $O_\epsilon(1)$ terminal bits are called exterior. For each piece put
$$
       e=\rho v-u,\qquad \Delta=d-u,\qquad
                 b=\Delta-\max(e,0)\ge0 .
$$
We can choose $1\le H\le C_\epsilon$ with
$$
                           \sum b\le\epsilon r .                \tag{4}
$$
Here (4) holds for all words, with no survival condition. Indeed $b$ is the amount by which the minimum of the path $D_i$ on this piece lies below the smaller endpoint value. Otherwise take a sequence with $r\to\infty$ for which no $H$ up to an increasing bound works. Rescale $D_{J+t}-D_J$ on $0\le t\le31S$ to $[0,1]$, interpolating linearly and dividing heights by $31S$. Pass to a uniformly converging subsequence by the common Lipschitz bound. For fixed $H$ the normalized sum of the $b$'s converges to that of the limiting Lipschitz function on the equal partition into $31H$ intervals. The floor in $u$ changes each fixed endpoint by $o(1)$ on this scale. But the latter sum tends to zero as $H\to\infty$. On each interval it is bounded in contribution by the integral of the absolute difference between the derivative and its average there. These integrals sum to $o(1)$ by $L^1$ approximation by continuous functions. As $31S\le2r$, this is a contradiction.

Fix a shape, consisting of $H$, all counts in the pieces and the two exterior intervals, and a maximizing cut and count there for the height in each piece. Thus all $d_j$ are fixed, and there are at most $r^{O_\epsilon(1)}$ shapes. Resolve all ties by fixed ordering. Sort the pieces by $e$ from lowest to highest.

* The first $11H$ form the paired family $A$. Divide it into eleven groups of $H$ pieces each.
* The remaining $20H$ form two ordinary families of $10H$ pieces each.

Either further division is arbitrary and need not respect the chronological order. Each ordinary family and each complement of a single group inside $A$ has length $10Hu\le P$.

As in SB, use independent Bernoulli bits, with probabilities specified separately per piece in §4. Restrict each piece to its fixed local data without renormalizing. The full survival condition and any shared restrictions may be dropped after fixing the shape, retaining (4) and all consequences used above for the data. In particular the counts $n_j$ in (2) remain fixed and satisfy the needed inequalities. The source interval allows only $O_\epsilon(1)$ values of the sum of the $Q$'s after fixing the exterior bits because the normalized source lies in an arc of length at most $2^{-P}$, with rounding costing at most one unit per piece.

## 3. The three convolution factors

Use counting measure on the group modulo $2^P$. Let $\mu_1,\mu_2,\mu_A$ denote the restricted laws of the rounded sums in the two ordinary families and the paired family. All are subprobability measures. Fourier Hölder gives
$$
 \|\mu_1*\mu_2*\mu_A\|_\infty
    \le \|\mu_1*\mu_1\|_2^{1/2}\|\mu_2*\mu_2\|_2^{1/2}\|\mu_A\|_2 .
$$
Indeed use exponents $4,4,2$ on the Fourier transforms with the normalized dual measure, then Parseval.

For an ordinary family consider its balanced four-copy collision. Use (3) and fix a signed integer numerator sum for each piece. For $e\le0$ the probability of a given such sum in a piece is
$O(2^{-(1-\gamma_b)u})$ by the binary fourth moment of SB. Indeed divide by $3^v$ modulo $2^u$, then release the count restriction. For $e>0$ it is $O(3^{-(1-\gamma_o)v})$ by SP. Divide by $2^u$ modulo $3^v$ and read the bits backwards through the $v$th one. The positive gaps have the geometric law upon extension by fresh bits, so releasing the length and count restrictions gives this bound. Thus the contribution of each ordinary family to the last display, after a fourth root, is at most
$$
 r^{O_\epsilon(1)}2^{-P/4+O(\epsilon r)+
       \sum_{e\le0}\gamma_b u/4+\sum_{e>0}\gamma_o(u+e)/4}.       \tag{5}
$$
Indeed $\sum\Delta$ in (3) cancels the positive excess term up to (4), and $10Hu=P-O_\epsilon(1)$.

In a paired piece $j$ denote the mass of an integer numerator difference $x$ by $w_j(x)$. By the argument of MB (2)–(3) at the integer exponent $11$ we have
$$
   \sum_x w_j(x)^{11}\ll 2^{-10u+11\eta_j u}.                      \tag{6}
$$
Indeed projection modulo $2^u$ can only increase this sum. Divide by $3^{v_j}$ there and release the restrictions. The verification of (6) is given in §4.

The squared norm of $\mu_A$ is at most the sum of $\prod_{j\in A}w_j(x_j)$ over the vectors of integer differences compatible with a rounded collision. Apply Hölder with eleven equal exponents, one per group. For fixed differences in a group, use (3) on the other ten groups, then sum (6) in the fixed group. Each piece belongs to ten of the eleven complements, so taking a square root gives
$$
  \|\mu_A\|_2
    \le r^{O_\epsilon(1)}
       2^{-P/2+O(\epsilon r)+
          (5/11)\sum_{j\in A}\max(e_j,0)+\sum_{j\in A}\eta_j u/2}. \tag{7}
$$
This is where sorting helps. Only the paired pieces with positive excess require the extra charge of $5/11$ per unit. The sum of those excesses is limited by their position in the sorted list.

## 4. Slope costs and verification

Put
$$
  c(t)=-a\log_2 t-(1-a)\log_2(1-t)-h,\qquad
  \lambda(t)=\log_3(t/(1-t)).
$$
A fixed word on a piece with Bernoulli parameter $t$ has negative log probability in bits $(h+c(t))u-\lambda(t)e$.

Use the following probabilities and losses.

* Ordinary pieces use $o=12/19$, $\gamma_o=.000515$ for positive excess, and $.619$, $\gamma_b=.000400$ for nonpositive excess.
* Paired pieces use $p=5/8$, $\eta_p=.000225$ for positive excess. For nonpositive excess they use $t$ with loss $\eta_t$ from the table below. The exterior uses $t$ as well.

Let $f$ be the fraction of all pieces with nonpositive excess and $\tau=11/31$. Use the last row in which the first entry is at most $1000f$.

| $1000 f$ lower endpoint | $1000 t$ | $10^6\eta_t$ |
|---:|---:|---:|
|0|586|43|
|68|593|62|
|89|595|69|
|99|596|74|
|109|597|77|
|118|598|81|
|128|599|86|
|137|600|91|
|146|601|96|
|155|602|101|
|164|603|107|
|172|604|112|
|197|607|132|
|235|612|174|
|283|619|260|

Set
$$
 C_o=c(o)+\gamma_o/4,\quad C_p=c(p)+\eta_p/2,\quad C_t=c(t)+\eta_t/2,\quad
 s_o=\lambda(o)-\gamma_o/4,\quad s_p=\lambda(p)-5/11 .
$$
Take $c_*=.000571$. When $f\le\tau$, all nonpositive pieces are paired. We use
$$
 (1-\tau)C_o+(\tau-f)C_p+f C_t<c_*,
 \qquad
 (1-\tau)s_o+(\tau-f)s_p\ge(1-f)\lambda(t).                 \tag{8}
$$
The first bounds the mean cost above $h$ in the length terms from (5)–(7) and the word weights. The second ensures that the aggregate slope saving from the positive excess pieces is at least $\lambda(t)$ times their total excess. Indeed the $\tau-f$ fraction assigned $s_p<s_o$ have the smallest positive excesses. If $f>\tau$, then $t=.619$, all positive pieces are ordinary, $s_o>\lambda(t)$, and every individual length cost $C_o,C_t,c(t)+\gamma_b/4$ is less than $c_*$. In either case the negative excesses have slope $\lambda(t)$.

Average the bound from §3 over the exterior bits, divide by the common word probability on each shape and sum the polynomial number of shapes. Each word accounts for at most one start in the original interval. The summed excess, including exterior bits, is $D_\ell\ge-G$. Thus, apart from polynomial factors, our upper bound on the count has exponent at most
$$
 \begin{aligned}
 -P+(h+c_*)31S+(h+c(t))J+\lambda(t)G+O(\epsilon r)
 &\le r-.073032(r-J)-(\kappa-c(t))J+\lambda(t)G+O(\epsilon r),
 \end{aligned}
$$
where $\kappa=.05004447<1-h$. We used
$$
 \frac{31}{21}(\kappa-c_*)>.073032,\qquad
 \lambda(t)+c(t)+.073032-\kappa<.466.
$$
The first strict inequality gives a uniform saving proportional to $r$ since $r-J\gg r$. Taking $\epsilon$ sufficiently small absorbs both the error and all polynomial factors, proving (1).

The [binary and rate checker](../checks/verify_sorted_fragments.py) verifies the binary primitive moment at depth 13 by SB §6 and all the eleventh-power inequalities by MB (2) at depths 10 for $p$ and 9 for the table. The search uses floating point to propose positive integer test vectors, followed by exact integer checks on every row and lift. The logarithmic comparisons use rational bounds and (8) is checked at the interval endpoints by linearity. The [ternary checker](../checks/verify_midpoint.py) uses SP (1) with $m=17$, binary scaling exponent 55 and maximum lag 96, with all weights specified there in the code. Run both with Python 3.9+ and a C++17 compiler beside the binary and projection checkers and their dependencies.
