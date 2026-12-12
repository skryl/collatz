# Seven parts and two moments for the Collatz barrier

Set $\rho=\log_2 3$, $a=1/\rho$, $h=H_2(a)$ and $D_i=\rho N_i-i$, where $N_i$ counts odd inputs in $i$ shortcut steps. For an integer $r$ and $0\le G\le .07r$, let
$$
 S=\left\lfloor(r-G-20)/15\right\rfloor,\qquad P=7S,\qquad \ell=r+P.
$$
Write $t_0$ for the time immediately after the $\lceil P/\rho\rceil$-th one of the parity word, or infinity if there are too few ones.

**Theorem.** On every interval of $2^r$ consecutive nonnegative integers the number of starts with $D_i\ge-G$ for all $0\le i\le \ell$ is at most
$$
                r^{O(1)} 2^{.92888r+.426G}.                        \tag{1}
$$
In fact two tests suffice, $D_{r-S}\ge-G$ and $D_\ell\ge-G$. Alternatively, for any real $D$ one has
$$
 \#\{t_0\le\lceil P+G\rceil,\ D_\ell\ge D\}
       \le r^{O(1)} 2^{.92888r+.022558G-\log_3(6089/3911) D}.       \tag{1b}
$$
The onset is ineffective. In particular the [finite deadline and first-landing estimates](CollatzDeadline.md) hold with $\beta=.07111$. In the barrier input take $\eta=10^{-7}$, $\gamma=.071119$ and $G=10^{-7}r+1$. The same $\beta$ bounds the proportion below any $X\ge B$ whose entire orbit avoids $[1,B]$ by $O(B^{-\beta})$.

We use [Strong barrier](CollatzStrongBarrier.md) (SB), [Barrier shifts](CollatzBarrierShifts.md) (BS), and [Modulation](CollatzModulation.md). In SB the short terminal block has length one third of the precision. Here one seventh suffices. We split each long block into seven parts, then estimate two moments of the restricted pair-difference measure at different tilts. This leaves a loss from cuts made too early for separation. We show that only cuts on the binary side can incur it, and then pay for it by changing a binary tilt.

## 1. A finite transfer inequality

Let $V_n=\sum_{i<n} e_i2^i3^{-N_{i+1}}\bmod 2^n$ for independent Bernoulli-$p$ bits. Here and below modular powers of three with negative exponent use inverses. For two independent copies $X,Y$ of $V_n$, write
$$
 g_{n,k}(t)=2^n\Pr(X-3^kY=t\bmod 2^n),\qquad k\in\mathbb Z.
$$
For $q=7$ or $14$ fix $d\ge3$ and put $R=2^d$, $K=2^{d-2}$ so $3^K=1\bmod R$. For $n\ge d$ let $F_{n,k}(x)$ be the power mean of order $q$ of $g_{n,k}(t)$ over the $t\bmod 2^n$ reducing to $x\bmod R$. Fix $x$ and $k$. For each $j\in\{0,1\}$ put
$$
 i=(x+j)\bmod 2,\quad b_j=2p^{i+j}(1-p)^{2-i-j},\quad
 k_j=k+i-j,\quad T_j(t)=\frac{3^i(t+j3^{k-1})-i}{2}.
$$
The last operation is in the 2-adic integers, with the numerator even. For $n>d$, peeling the initial bits $i,j$ of $X,Y$ gives
$$
 g_{n,k}(t)=\sum_j b_j g_{n-1,k_j}(T_j(t))\qquad(t\equiv x\bmod R).
$$
Indeed the two variables have the forms $3^{-i}(2X'+i),3^{-j}(2Y'+j)$ for independent copies $X',Y'$ of $V_{n-1}$. For fixed $t_0=x$ or $x+R$, the map $T_j$ takes uniform $t\equiv t_0\bmod 2R$ to uniform residues modulo $2^{n-1}$ reducing to $T_j(t_0)\bmod R$ by its odd multiplier. The triangle inequality in $L^q$ therefore gives
$$
 F_{n,k}(x)^q\le
 \tfrac12\sum_{t_0=x,x+R}
     \left(\sum_j b_j F_{n-1,k_j}(T_j(t_0)\bmod R)\right)^q.   \tag{2}
$$

Take a positive table $A(k\bmod K,x\bmod R)$ for which the right side of (2), with $F_{n-1}$ replaced by $A$, is at most $2^{q\eta}A(k,x)^q$ in every row. For fixed $k\bmod K$ the two possible lifts of $3^k$ to $2R$ suffice to check this. Then
$F_{n,k}(x)\ll 2^{\eta(n-d)} A(k,x)$ by induction, starting with $F_{d,k}\le R$. Averaging back over $x$ gives
$$
 \sum_t\Pr(X-3^kY=t\bmod2^n)^q\ll 2^{-(q-1)n+q\eta n}.            \tag{3}
$$
For a bounded number of successive constant-probability segments this holds with $\eta n$ replaced by $\sum\eta_s n_s$. In fact (3) measures the chance of agreement of a family of $q$ independent pair differences. Reveal an initial segment of all words and require agreement modulo its power of two. Given compatible prefixes, the next pair differences must agree up to fixed translations, with each member multiplied by a possibly different power of three. Hölder on the common residue bounds this probability by the product of the $q$ norms of order $q$. Translation and multiplication by an overall power of three preserve each norm, so (3) applies again. Repeat for every segment.

The [checker](../checks/verify_mixed.py) gives tables at $d=9$ for the following parameters.

| $p$ | $.61085$ | $.65891$ | $.6089$ | $.613$ |
|---|---:|---:|---:|---:|
| $q$ | 7 | 7 | 14 | 14 |
| $10^6\eta$ | 85 | 990 | 195 | 665 |

The code uses floating-point iteration to propose positive integers. It checks every row of (2) by exact integer arithmetic with $1+.693147\eta$ in place of $2^\eta$. Each table has $65536$ entries.

## 2. Seven cuts, including the endpoint

Put $\varepsilon=10^{-9}$. Use the block construction of SB §2 with the revised parameters above. For a local segment of length $u$ with $v$ ones use its local counts to define height and numerator
$$
 d=\max_{0\le i\le u}(i+\rho(v-N_i)),\qquad
 B=\sum_{i<u} e_i2^i3^{v-N_{i+1}}.
$$
In particular $d\ge\max(u,\rho v)$ and $|B|\le u2^d$. Concatenating segments $X,Y$ gives
$$
 d_{XY}=\max(d_X+\rho v_Y,u_X+d_Y)\le d_X+d_Y,\qquad
 B_{XY}=3^{v_Y}B_X+2^{u_X} B_Y.                              \tag{4}
$$

Take the first block from $J=\lceil F+2\varepsilon P+5\log_2 P\rceil$ through time $t_0$, with $F=-\min_{0\le i\le t_0}D_i$. Here $F\le t_0-\lceil P/\rho\rceil$ by counting zeros, so $J<t_0$. The next two blocks successively stop when their height first reaches $\lfloor(1-2\varepsilon)P\rfloor$.
We have $P-4\varepsilon P\le d\le P-\varepsilon P$ for each as in SB (4). The second block ends before $r-S$. Indeed $D_{r-S}\ge-G$ implies $\rho N_{r-S}\ge2P+20$, whereas through the end of block two the count times $\rho$ is at most $2P+2\rho$. Alternatively $t_0\le\lceil P+G\rceil$ suffices, as the second length is at most $P$. Thus the third block ends before $\ell-S$. Use the last $S$ bits as a short block $C$.

In each long block cut at first prefix heights at least $S,\ldots,6S$. Write $u_i,v_i,d_i,B_i$ for the seven parts. Every prefix of $i\le6$ parts has length at most $iS$ and height in $[iS,iS+\rho]$. By (4) any $j$ consecutive parts have height at least $jS-5\varepsilon P$. Write $m_i$ for $\ell$ minus the start of part $i$ and $n_{*i}$ for the full count through its end. We have
$$
 m_i-S\ge(8-i)S,\qquad \rho n_{*i}\ge iS.                     \tag{5}
$$
For the first use the start of each block before $r-S$. For the second use $\rho N_{J+j}\ge j$ through $t_0$ at a maximizing cut of each indicated prefix in the first block, as in SB (6). After that the count already suffices.

In each part mark the suffix from a maximizing cut. The marked excess $e=\rho v-u$ in that suffix is $d_i-u_i\ge0$ and the unmarked prefix has nonpositive excess. A maximizing cut of a whole block may be taken at one of the chosen maximizing cuts in its parts by (4). The side to its left is called binary and the side to its right ternary. If several maxima are possible, choose any one in this way, including an empty side if needed.

Fix these cuts, endpoints and the odd counts in all resulting segments, with polynomially many choices. Also fix exterior bits during each collision calculation. Use restricted product measures on the segments, without normalization. Each segment has a fixed probability for every individual qualifying word. We may drop any shared restrictions after using the implications above, retaining local counts and numerator size bounds.

## 3. Additional congruence in the paired collision

For each long block $H$ let
$$
 R_H=\sum_i d_i-d,\quad E_H=\sum_i(d_i-u_i),\quad
 E_{H,b}=\sum_{\rm marked\ binary} e.
$$
Write $I_H$ for the interior indices $2\le i\le6$ whose parts lie wholly on the binary side. Define
$$
 l_i=\begin{cases}
 ((i-1)S-u_{1\ldots i})_+ & i\in I_H,\\
 0 & \text{otherwise},
 \end{cases}
 \qquad L_H=\sum_i l_i.
$$
The crucial restrictions are
$$
 L_H>0\ \Longrightarrow\ E_{H,b}>S,\qquad L_H\le 1.43 E_{H,b}.  \tag{6}
$$
Indeed $l_i>0$ gives $E_{H,b}\ge iS-u_{1\ldots i}=S+l_i$ by subadditivity of height. Also $u_{1\ldots i}\ge aiS$ since $d\le\rho u$ on any word. Thus $l_2=0$ and $l_i/E_{H,b}\le1-1/[i(1-a)]$ for $3\le i\le6$ when $E_{H,b}>0$. The sum of the four bounds is below $1.43$.

As in SB §3 let $Q$ be the contribution of a long block to the source rounded down at $P$ bits, on $\mathbb Z/2^P$. A balanced collision implies $\Delta B=0$ by SB (7). Choose one long block $A$ as partner of $C$.
For a pair in $A$ whose $Q$ difference is divisible by $2^{6S}$, let $x_i$ be the differences of the part numerators. Multiplying the unrounded difference by $2^S$ as in SB (13) gives
$$
 \left\|\sum_{i=1}^7
    \frac{-3^{-n_{*i}}x_i\bmod2^{m_i-S}}{2^{m_i-S}}\right\|
                      \le2^{-6S}.                              \tag{7}
$$
Keep the bounds $|x_I|\le2P2^{d_I}$ on all strings of consecutive parts, using (4) to concatenate differences.

**Fiber bound.** Given $x_i$, the number of possibilities for the other coordinates is at most
$$
 P^{O(1)}2^{\sum_{j\ne i}d_j-6S+l_i+25\varepsilon P}.           \tag{8}
$$
Combine consecutive unknown parts into strings. Each fixed string difference on $I$ has at most $P^{O(1)}2^{\sum_{j\in I}d_j-d_I}$ representations by successive splitting as in SB (12). For $i=1,7$ there is only one string, of height at least $6S-5\varepsilon P$. Distinct possible differences are separated by more than $2^{6S-\varepsilon P/2}$ by the proof of SB (7) at precision $6S$, with the modulus and ending count sufficient by (5). This proves (8) in these cases.

For interior $i$ use the left and right strings $L,R$ excluding part $i$. Put $b_L=(i-1)S$, $b_R=(7-i)S$. Partition the two ranges into intervals of lengths
$$
              2^{b_L-l_i-10\varepsilon P},\qquad
              2^{b_R-10\varepsilon P}.
$$
This costs at most $P^{O(1)}2^{d_L+d_R-6S+l_i+20\varepsilon P}$ boxes. We show at most one pair per box.

Let $x,z$ be the changes of string differences within a box. If one is zero the other vanishes by SB (7) at precision $b_L$ or $b_R$, using (5). Otherwise let
$$
 m=m_1-S,\qquad u=u_{1\ldots i},\qquad n=n_{*7},\qquad v=v_{i\ldots 7}.
$$
Subtracting (7) gives integers
$$
 X=3^v x,\quad Y=2^u z,\quad Z=3^n w,\qquad
 X+Y+Z\equiv0\bmod2^m,\qquad |w|\le2^{m-6S+1}.
$$
The bounds $\rho v\le d-d_L\le P-b_L$ and $u\le iS=P-b_R$ give $|X|+|Y|\le2^{P-10\varepsilon P+1}$. Two cases will be used twice:
* If $i\in I_A$, then $b_L-l_i\le u$, so $|x|\le2^{u-10\varepsilon P}$.
* Otherwise, the maximizing cut of the block is at or before the end of part $i$. Thus $d\le d_{1\ldots i}+\rho v_{i+1\ldots 7}\le iS+\rho+\rho v$, so $\rho v\ge b_R-5\varepsilon P$ and $|z|\le3^v2^{-5\varepsilon P}$.

In particular $Z\ne0$. Otherwise $X+Y=0$ since $m\ge P$, impossible upon reduction modulo $2^u$ in the first case or modulo $3^v$ in the second.

Use the rational $S$-adic Subspace Theorem as in SB §4 with coordinate forms at infinity and at three and $X+Y+Z,Y,Z$ at two. Their product is bounded by $|xzw|2^{-m}\le2^{1-20\varepsilon P}$.
The height lies between $3^n\ge2^P$ and $2^{O(P)}$. Thus there are only finitely many planes with fixed nonzero integer equations $a'X+b'Y+c'Z=0$. Since $|Z|\ge2^P$ but $|X|+|Y|=o(2^P)$, each such equation must have $c'=0$ for sufficiently large $P$. Then $a',b'\ne0$. Reduction modulo $2^u$ forces $2^u\mid a'x$, impossible in the first case, while reduction modulo $3^v$ forces $3^v\mid b'z$, impossible in the second. This proves (8).

## 4. Interpolating two restricted moments

Write $D_A(t)$ for the mass of pairs with $Q$ difference $2^{6S}t$, indexed by $t\bmod2^S$. The norms below use counting measure. For the chosen $A$ abbreviate $E=E_A,R=R_A,L=L_A$.
Use $q=7$ or $14$ in §1 at the corresponding probabilities specified in §5. Each norm here refers to its own measure:
$$
\begin{aligned}
 \|D_A\|_1 &\ll 2^{-6P/7+6E/7+L/7+\sum_s \eta_{7,s}u_s+25\varepsilon P},\\
 \|D_A\|_2 &\ll 2^{-13P/14+(13E-R+L)/14+\sum_s \eta_{14,s}u_s+25\varepsilon P}.
\end{aligned}                                                     \tag{9}
$$
Polynomial factors in $P$ are suppressed. The segment lengths are $u_s$.

Indeed, let $D_i^*(x)$ be paired mass of integer differences $x$ in part $i$, retaining its segment counts and dropping any shared restrictions. The $q$-th power sum can only increase when projecting to differences modulo $2^{u_i}$. Divide by the odd factor $3^{v_i}$ and release counts to apply (3). Thus the projected sum is at most
$$
       U_i\ll 2^{-(q-1)u_i + q\sum_{s\subset i}\eta_{q,s}u_s}.
$$
For the first line of (9) sum $\prod_i D_i^*(x_i)$ over (7). Hölder with seven equal exponents and (8) gives
$$
  2^{(6/7)(\sum d_i-P)+L/7+25\varepsilon P}\prod_i U_i^{1/7},
$$
as required.

For the square of the second line we have a balanced collision. Hence the shifts $h_i=x_i'-x_i$ between two pairs concatenate to zero, giving at most $P^{O(1)}2^R$ possibilities by splitting. Put
$$
      H_i(h)=\sum_x (D_i^*(x)D_i^*(x+h))^7 .
$$
The sum over $h$ in any residue class modulo $2^{u_i}$ is at most $U_i$ for $q=14$, by grouping pairs by their residues and applying Cauchy as in BS §1. Given any prefix of shifts, the next shift is determined modulo $2^{u_i}$. Summing in reverse order gives $\sum_{(h_i)}\prod_i H_i(h_i)\le\prod_i U_i$.

For fixed shifts, sum the product of the fourteen masses over (7), using Hölder on seven pairs and (8) again. This gives
$$
    2^{(6/7)(\sum d_i-P)+L/7+25\varepsilon P}\prod_i H_i(h_i)^{1/7}.
$$
Hölder over shifts now costs at most $2^{6R/7}\prod_i U_i^{1/7}$ for the sum of the last product. Use $\sum u_i=d+R-E$, $d\ge P-4\varepsilon P$ and take a square root to conclude (9).

For a fixed shape the two versions of $D_A$ differ by a constant factor, since each segment's count is fixed. Use their pointwise geometric mean with weights $6/7,1/7$.
This is exactly the pair measure for the geometric mean of the two word weights. Let $D_C$ be the difference mass for the unscaled contribution from $C$, using a single probability $p=.6089$. The scaled contribution is a multiple of $2^{6S}$. As in SB (10) use the fixed count and (3) to obtain
$$
              \|D_C\|_{14}\ll 2^{-13S/14+\eta_C S},
                 \qquad \eta_C=.000195.
$$
The squared norm in $\ell^2$ of the sum measure of $A,C$ is the inner product of the restricted difference law and $D_C$. By Hölder with reciprocal exponents $6/7,1/14,1/14$ it is at most
$$
          \|D_A\|_1^{6/7}\|D_A\|_2^{1/7}\|D_C\|_{14}.
$$
Here each norm uses its own weights as in (9). The principal exponent is $-P$ since $(6/7)^2+13/98+13/98=1$. After taking a square root, the cost of $E,R,L$ is $(85E-R+13L)/196$.

## 5. The count

Use SB §5 to multiply this norm by the fourth roots of the two ordinary balanced collision masses. This bounds any atom of the sum on the circle. Only $O(1)$ atoms are possible for a qualifying word, since each rounding error is less than one unit. For an ordinary block the balanced collision implies $\Delta B=0$ and hence the congruences (8) of SB at its whole maximizing cut. The fourth-root bound is
$$
  \ll 2^{-P/4+\varepsilon P+
       \frac14\sum_s\gamma_s u_s+\frac14\sum_{\rm marked\ ternary}\gamma_s e_s},
$$
where $e_s$ denotes the excess on a segment. As in SB (9) the binary side contributes loss proportional to length and the ternary side proportional to length plus excess. We discard the favorable excess on unmarked ternary segments.

Sum over exterior bits with probability $p$. Insert the fixed reciprocal weight for each shape and take the geometric mean of the three resulting bounds, giving each long block a partner weight of $1/3$. Within a long block the average weights for the ordinary, seventh-power and fourteenth-power choices are consequently $2/3,2/7,1/21$. Use the following table with all losses in millionths:

| Row | $p_o$ | $p_7$ | $p_{14}$ | $\gamma$ | $\eta_7$ | $\eta_{14}$ |
|---|---:|---:|---:|---:|---:|---:|
| U | $14/23$ | $.61085$ | $.6089$ | 642 | 85 | 195 |
| UB | $.608$ | $.61085$ | $.6089$ | 10 | 85 | 195 |
| M | $9/14$ | $.65891$ | $.613$ | 1980 | 990 | 665 |
| H | $.675$ | $.65891$ | $.613$ | 22000 | 990 | 665 |

Use U on unmarked ternary segments and UB on unmarked binary segments. Use M on all marked segments with one exception. **If $L_H>0$, use row H on all marked binary segments of that block**, in all three choices of partner. This is the place where the distinction between sides in §3 is needed.

The ternary fourth moments follow from [Ternary fourth](CollatzTernaryFourth.md) at $14/23$ and Modulation at $9/14$. On the binary side use BS at $9/14$ and the checker at $.608$. For row H the one-bit test suffices since $\log_2(1+.35^4)<.022$. Indeed four independent Bernoulli-$.675$ digits have either prescribed parity with probability at most $(1+.35^4)/2$, and removing the first bits leaves a congruence on the fresh $V$ variables with odd coefficients after division by two.

Put $c(t)=-a\log_2 t-(1-a)\log_2(1-t)-h$, $\lambda(t)=\log_3(t/(1-t))$. The reciprocal log weight in a segment of length $u_s$ and excess $e_s$ is $(h+c(t))u_s-\lambda(t)e_s$. Define
$$
\begin{aligned}
 \mathcal C&=\tfrac23(c(p_o)+\gamma/4)+\tfrac27(c(p_7)+\eta_7/2)
                         +\tfrac1{21}(c(p_{14})+\eta_{14}/2),\\
 b&=\tfrac23\lambda(p_o)+\tfrac27\lambda(p_7)+
                       \tfrac1{21}\lambda(p_{14})-\lambda(p).
\end{aligned}
$$
Use $h+c_E$ as baseline per bit and $-\lambda(p)$ per unit excess, where
$$
           c_E=.001481,\qquad c_1=.001552,\qquad c_H=.008748.
$$
After the common saving $P-(\eta_C/14+20\varepsilon)P$ the contribution of each long block above baseline is at most
$$
 \sum_s[(\mathcal C_s-c_E)u_s-b_s e_s]
     +\frac{85E_H-R_H+13L_H}{588}
     +\sum_{\rm marked\ ternary}\frac{\gamma_s e_s}{6}.          \tag{10}
$$
The checker gives $c(p)<c_E$, $\mathcal C<c_1$ except that row H has $\mathcal C<c_H$. For the increments it gives
$$
 b_{\rm U}<1/588,\quad b_{\rm UB}<0,\quad
 b_{\rm M}>85/588+.00198/6,\qquad
 b_{\rm H}>84/588+7(c_H-c_1)+1.43(13/588).
$$

Indeed $R_H=E_{H,b}-\sum_{\rm unmarked\ ternary} e_s$ by the whole maximizing cut. Thus the coefficients of marked binary and marked ternary excess in the positive terms of (10) are respectively $84/588$ and $85/588+\gamma_s/6$, before the cost of $L_H$. The increment bounds cover all unmarked deficits and the indicated marked excesses. When $L_H>0$, use (6) to pay its cost and the extra length cost $(c_H-c_1)P$ from row H, since $P=7S<7E_{H,b}$. Thus (10) is at most $(c_1-c_E)P$.

Set $\kappa_0=.05004447<1-h$,
$$
 z=\kappa_0+2c_E-3c_1-\eta_C/14-100\varepsilon .
$$
The exponent, up to $O(\log r)$, is bounded by
$$
 (1-\kappa_0+c_E)r-zP-\lambda(p)D_\ell .
$$
The checker gives $\kappa_0+7z/15-c_E>.07112$ and $7z/15<.022558$, with $\lambda(p)+7z/15<.426$. This proves both claims.

## 6. Reproduction

Run `python3 checks/verify_mixed.py` with Python 3.9+ and a C++17 compiler. It imports the existing binary checker for the log enclosures and the depth-16 primitive fourth-moment test at $.608$. All rate checks use rational inequalities. For §1 the search iterates the right side of (2) and takes the $q$-th root, maximizing over both lifts of the multiplier in each row. Exact verification independently recomputes both lifts and both next digits. The other ordinary fourth-moment bounds are those already certified in the cited notes.
