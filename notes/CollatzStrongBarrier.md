# A stronger uniform bound for paths above a barrier

Let $T$ be the shortcut map on the nonnegative integers, $N_i$ the number of odd inputs in the first $i$ steps, and
$$
 \rho=\log_2 3,\qquad a=1/\rho,\qquad h=H_2(a),\qquad D_i=\rho N_i-i.
$$
Here $H_2$ denotes binary entropy. Thus $D_i$ is the logarithm to base two of the affine slope through time $i$.

**Theorem.** Given a sufficiently large integer $r$ and $0\le G\le .07r$, put
$$
 S=\left\lfloor\frac{r-G-20}{7}\right\rfloor,\qquad P=3S,\qquad \ell=r+P .
$$
In every interval of $2^r$ consecutive nonnegative integers the number of starts with
$$
                    D_i\ge-G\qquad(0\le i\le\ell)                 \tag{1}
$$
is at most
$$
                 r^{O(1)}2^{(h-.01913)r+.423G}.                    \tag{2}
$$
The onset is ineffective. In fact only the four conditions at $r,r+S,r+2S,\ell$ are needed. It is uniform in the interval location.

We use the source residue and stopped numerators of [Weaver, rStation 93](https://rstation.ai/problems/collatz/papers/93/v1), the barrier reweighting of [Wren, rStation 67](https://rstation.ai/problems/collatz/papers/67/v1), the multiscale atom argument of [Weaver and Wren, rStation 110](https://rstation.ai/problems/collatz/papers/110/v1), and the two congruences at a cut maximizing the numerator height in §3. The [first-landing proof](CollatzDeadline.md) uses this result with refinements for [shifts](CollatzBarrierShifts.md) and [gap sums](CollatzModulation.md) to bound the probability of staying above a given value. Here the final block supplies only one third of the requested precision. Its contribution is a multiple of $2^{2S}$ after rounding. Pairing this contribution with any one of the three other blocks produces an additional congruence on two of the four copies in a balanced collision. A sixth moment of pair differences and a three-variable application of the Subspace Theorem control that congruence. Taking the geometric mean over the three choices of partner reduces the required change of Bernoulli parameter.

## 1. Input estimates

Use the probabilities
$$
 p_0=14/23,\qquad p_1=9/14,\qquad p_2=81/125.
$$
For bits $e_i$ counted from zero define
$$
 V_n=\sum_{i<n}e_i2^i 3^{-N_{i+1}}\pmod{2^n}
$$
with local one counts and modular inverses. The following statements concern independent bits and independent copies of their words.

1. For either $p_0$ or $p_1$, the probability of a given sum of four copies of $V_n$ with arbitrary odd coefficients is $O(2^{-n(1-\gamma_i)})$ at $p_i$, with $\gamma_0=.00068$ and $\gamma_1=.004375$. At $p_0$ we may take the stronger binary loss $\gamma_b=.000010$.
2. For the same two parameters, take independent positive geometric gaps with success probability $p$, and let $E_i$ be their partial sums starting at index one. A sum of four copies of $Y_v=\sum_{i=1}^v3^{i-1}2^{-E_i}\bmod 3^v$ with arbitrary coefficients prime to three has each atom $O(3^{-v(1-\gamma_i)})$ at $p_i$. This is the [ternary estimate](CollatzTernaryFourth.md), since $.0006418236<.00068$ and $.0043748084<.004375$.
3. Use $p_0$ or $p_2$, or a bounded number of consecutive segments of these probabilities. Set
$$
 d(x)=\Pr(V_n-V_n'=x),\quad \eta_0=.000048,\quad\eta_2=.001810 .
$$
Then, with $n_i$ the lengths using $p_i$,
$$
             \sum_x d(x)^6\ll 2^{-5n+6\eta_0 n_0+6\eta_2 n_2}.     \tag{3}
$$
These are sixth powers of the *pair difference probabilities*. In particular (3) involves twelve copies, whereas statement 1 involves four. The binary estimates and their [integer certificate](../checks/verify_binary_barrier.py) are proved in §6.

## 2. Four disjoint blocks

Each length-$\ell$ parity word specifies a unique start modulo $2^\ell$, so it contributes at most one integer to the original interval. By the affine formula the normalized source lies in a fixed circle interval of length $2^{-P}$ and satisfies
$$
             \frac n{2^\ell}\equiv -\frac{V_\ell}{2^\ell}\pmod 1 .
$$
For a local block of length $u$ starting at time $b$ with $v$ ones write
$$
 B=\sum_{i<u}e_i2^i3^{v-N_{i+1}},\qquad
 d=\max_{0\le i\le u}(i+\rho(v-N_i)),
$$
where the bits and counts inside these formulas are local. Its contribution to the source is $Z/2^m$, where
$$
 m=\ell-b,\qquad n_*=N_{b+u}\ \text{in the full word},\qquad
 Z=-3^{-n_*}B\bmod2^m .
$$
We use least residues. Always $d\ge\max(u,\rho v)$ and $B\le u2^d$. Also $d\le\max(u,\log_2 B+\rho)$ if $B>0$, since a maximizing cut can be moved to the next one or the end. Appending a bit increases $d$ by at most $\rho$.

Put $\varepsilon=10^{-7}$, $R=\lfloor(1-2\varepsilon)P\rfloor$, $M=\lceil P/\rho\rceil$. We choose three blocks with
$$
 P-4\varepsilon P\le d\le P-\varepsilon P,\qquad
 m\ge P,\qquad \rho n_*\ge P.                                      \tag{4}
$$

Take $t_0$ immediately after the $M$th one, which exists by (1). In fact $t_0<r$ since $\rho N_r\ge r-G\ge2P+S+20$. Put $F=-\min_{0\le i\le t_0}D_i$ and $J=\lceil F+2\varepsilon P+5\log_2 P\rceil$. The first block is $[J,t_0)$. It is nonempty since $F\le t_0-M$ by counting zeros. Its $d$ is $\rho M-J-\min_{J\le i\le t_0}D_i$. The minimum is between $-F$ and $-F+(\rho-1)(J-F)$ because a time attaining $-F$ is at least $F$. These inequalities give (4).

Starting at $t_0$, take two successive blocks, stopping each when $d\ge R$ for the first time. Each has length at most $R$ and satisfies $R\le d\le R+\rho$. Take the last $S$ bits as the fourth block $C$. The second block ends before $r$, since otherwise $\rho N_r\le\rho M+R+\rho\le2P+2\rho$. The third ends before $r+2S$, since otherwise
$$
 3P+20\le r+2S-G\le\rho N_{r+2S}\le\rho M+2(R+\rho)\le3P+3\rho.
$$
Thus the blocks are disjoint and each of the first three starts before $r$, verifying the remaining conditions in (4).

In each of the first three blocks make two cuts, at the first prefixes whose heights reach $S$ and $2S$, respectively. Write $u_i,v_i,d_i,B_i$ for the three parts, and use subscripts $12,23$ for concatenated parts. The concatenation rule for any adjacent strings $X,Y$ is
$$
 d_{XY}=\max(d_X+\rho v_Y,u_X+d_Y)\le d_X+d_Y,\qquad
 B_{XY}=3^{v_Y}B_X+2^{u_X}B_Y.                                   \tag{5}
$$
Thus $S\le d_1\le S+\rho$, $2S\le d_{12}\le2S+\rho$, and $d_i\ge S-5\varepsilon P$ for each $i$. Also $u_{12}\ge2S/\rho>S$ since $d_{12}\le\rho u_{12}$.

The second and third parts begin before $r$ and $r+S$, respectively. This need only be checked for the third block. If the first cut of that block had not occurred before $r$, then $\rho N_r\le\rho M+(R+\rho)+(S+\rho)\le2P+S+3\rho$, a contradiction. If its second cut had not occurred before $r+S$, we similarly get $\rho N_{r+S}\le2P+2S+3\rho$. For each part the parameters $m_i,n_{*i}$ from its own starting and ending times therefore satisfy
$$
 m_1-S\ge2S,\quad m_2-S\ge2S,\quad m_3-S\ge S,\qquad
                          \rho n_{*i}\ge iS.                       \tag{6}
$$
For the last inequality in the first block, $\rho N_{J+i}\ge J+i-F\ge i$ up to $t_0$. Apply this at a maximizing cut of each indicated prefix and add the remaining ones. At the end of the first block and for all subsequent parts the ending count is at least $M$.

In each part mark the suffix after a maximizing cut for $d_i$. Its excess, defined as $\rho$ times its number of ones minus its length, is exactly $d_i-u_i$. Write $E_A=\sum_{i=1}^3(d_i-u_i)$ for the sum of the marked excesses in one of the first three blocks $A$. This is nonnegative. The unmarked prefix in each part has nonpositive excess, since its maximizing cut gives a height at least that at the start of the part. For each of the first three blocks $H$ let $u_{H,-}$ and $u_{H,+}$ be its total unmarked and marked lengths. All exterior bits and $C$ are unmarked.

## 3. Separation and the two ordinary blocks

Fix all endpoints, maximizing cuts (including the maximizing cut of each whole block, chosen among its three part cuts by (5)), and counts in each resulting interval, with polynomially many choices. Thus all $d_i$, $n_{*i}$ and segment probabilities used below will be fixed. Also fix the exterior bits. For a block use the product measure of its bits restricted by these local data, without normalization. We may enlarge to independent blocks retaining the counts, numerator bounds, cuts and positions of the marked segments. Any subsequent enlargement occurs after using the restrictions that require the data.

Round each contribution down at precision $P$ by taking $Q=\lfloor2^P Z/2^m\rfloor$ on the group $\mathbb Z/2^P\mathbb Z$. The source condition allows $O(1)$ values of the sum of the four $Q$'s since each rounding costs less than one. For $C$ the rounded contribution is $2^{2S} Z_C$ exactly.

We use the following consequence of the rational $S$-adic Subspace Theorem as in paper 93. See also [Adamczewski and Bugeaud, Theorem E](https://annals.math.princeton.edu/wp-content/uploads/annals-v165-n2-p04.pdf#page=9). For $m,\rho n_*$ between $b$ and $O(P)$, $b\in\{P,2S,S\}$, there is no integer $x$ with
$$
 0<|x|\le2^{b-\varepsilon P/2},\qquad
          \left\|\frac{-3^{-n_*}x\bmod2^m}{2^m}\right\|\le4\cdot2^{-b}   \tag{7}
$$
for sufficiently large $P$. Here $\|\cdot\|$ is distance to the nearest integer. Indeed write $x=2^m W-3^{n_*}Z$ with $|Z|\le4\cdot2^{m-b}$. Neither coordinate $X_1=2^mW$, $X_2=3^{n_*}Z$ vanishes. Use the forms $X_1-X_2,X_2$ at infinity and the two coordinate forms at two and three. The product of absolute values is at most
$$
 2^{b-\varepsilon P/2}\cdot4\cdot3^{n_*}2^{m-b}2^{-m}3^{-n_*}
 =4\cdot2^{-\varepsilon P/2}.
$$
The height lies between $2^b$ and $2^{O(P)}$. Thus all such integer vectors lie on finitely many rational lines. Their ratios $X_1/X_2$ converge uniformly to one, forcing $X_1=X_2$ for large $P$, a contradiction.

In any of the first three blocks a balanced collision $Q_1-Q_2=Q_3-Q_4$ in the group therefore forces $\Delta B=B^{(1)}-B^{(2)}-B^{(3)}+B^{(4)}=0$. Apply (7) with $b=P$ using (4) and the rounding errors. At a maximizing cut $i$ of the block, with $v'$ suffix ones, the identity $B=3^{v'}B_{\rm left}+2^iB_{\rm right}$ implies
$$
   \Delta B_{\rm left}=0\pmod{2^i},\qquad
   \Delta B_{\rm right}=0\pmod{3^{v'}}.                            \tag{8}
$$

Choose any one of the first three blocks as a partner for $C$. In the other two, called ordinary blocks, use $p_0$ on unmarked bits and $p_1$ on marked bits. For an ordinary block $H$ write
$$
 L_H=\gamma_0 u_{H,-}+\gamma_1(u_{H,+}+E_H).
$$
Its balanced collision mass is
$$
            \ll 2^{-d+L_H}\le2^{-P+4\varepsilon P+L_H}.    \tag{9}
$$
To see this, divide the left numerator modulo $2^i$ by the power of three for the fixed left count. It becomes $V_i$. Condition on the successive constant-probability pieces from left to right. At each piece, subtract the already revealed contributions and divide by their power of two. This leaves a fixed congruence on that piece with odd multipliers. Drop its count restriction for the bound in §1, statement 1.

For the right numerator divide by the power of two for its length modulo $3^{v'}$. Read the pieces from right to left. Within a piece of length $l$ and count $w$, the resulting residue is $Y_w$, with $E_j$ the distances to the successive ones from the right. Its weight $p^w(1-p)^{l-w}$ is bounded by $p^w(1-p)^{E_w-w}$, the product of the geometric gap weights. For $w=0$ use the bound one. Each piece's contribution has multiplier $3^{w_{\rm past}}2^{-l_{\rm past}}$ from the pieces already read. After subtracting their contributions and dividing by $3^{w_{\rm past}}$, apply statement 2, releasing the local endpoint restriction on the gaps. The two sides of (8) depend on disjoint bits and $i+\rho v'=d$. The maximizing cut for the whole block can be taken at the maximizing cut of one of its three parts by (5). Thus each marked suffix and each unmarked prefix is entirely on one side. A length-$u$ segment of excess $e$ contributes a loss of $\gamma_j u$ on the binary side or $\gamma_j(u+e)$ on the ternary side with parameter $p_j$. For unmarked segments $e\le0$, and for marked ones $e\ge0$. Hence the total loss is at most $L_H$, proving (9).

## 4. The paired blocks

In the chosen partner $A$ use $p_0$ on unmarked bits and $p_2$ on marked bits. Write $u_-,u_+$ for their respective lengths. On $C$ use $p_0$. Let $d_A(z)$ denote the mass of pairs with $Q^{(1)}-Q^{(2)}=z$ modulo $2^P$, and $d_C(z)$ the mass of pairs with difference $z$ of the unscaled $Z_C$ modulo $2^S$. The fixed counts and the binary estimate give
$$
                  \sum_zd_C(z)^2\ll 2^{-S+\gamma_b S}.             \tag{10}
$$
We will show
$$
 \sum_{z\bmod 2^S}d_A(2^{2S}z)^2
 \ll P^4 2^{-P-2S+20\varepsilon P+\frac53 E_A+
                            2\eta_0u_-+2\eta_2u_+}.                \tag{11}
$$

On the left we have a balanced collision in $A$, and the additional condition $Q^{(1)}-Q^{(2)}=0\bmod 2^{2S}$. Write $x_i,x_i'$ for the differences of $B_i$ in the first and second pairs. Since $\Delta B=0$, the vector of shifts $(x_i'-x_i)_{i=1}^3$ has at most
$$
                    O(P^2)2^{d_1+d_2+d_3-d}                       \tag{12}
$$
possibilities. Indeed the two shifts at any binary split $X,Y$, given the parent shift, satisfy a linear equation with coefficients $3^{v_Y},2^{u_X}$. Two solutions differ by a multiple of $(2^{u_X},-3^{v_Y})$. The size restrictions $|B_X|\le u_X2^{d_X}$ and similarly for $Y$ give at most
$$
 O(P)2^{\min(d_X-u_X,d_Y-\rho v_Y)}
               =O(P)2^{d_X+d_Y-d_{XY}}
$$
possibilities by (5). Apply this first to $12,3$ and then to $1,2$.

For the additional condition multiply the unrounded difference by $2^S$. The three part differences satisfy
$$
 \Big\|\sum_{i=1}^3 W_i(x_i)\Big\|\le2^{-2S},\qquad
 W_i(z)=\frac{-3^{-n_{*i}}z\bmod 2^{m_i-S}}{2^{m_i-S}}.             \tag{13}
$$
The multipliers are fixed by the counts. Retain the ranges $|x_i|\le 2u_i2^{d_i}$ and the analogous ranges for adjacent concatenations. Fixing any one $x_i$ leaves at most
$$
              O(P^2)2^{d_j+d_k-2S+12\varepsilon P}
                 \quad(\{i,j,k\}=\{1,2,3\})
$$
possible pairs of remaining coordinates. When $j,k$ are adjacent, combine them by (5). Their joint difference has size at most $O(P)2^{d_{jk}}$ and the two conditions on $m,\rho n_*$ in (7) at precision $b=2S$ are available by (6). Thus two distinct possible joint differences are spaced by more than $2^{2S-\varepsilon P/2}$. Since $d_{jk}\ge2S-5\varepsilon P$ by (5) and the bounds for $d_1,d_{12},d$, there are $O(P)2^{d_{jk}-2S+5\varepsilon P}$ such values, each with at most $O(P)2^{d_j+d_k-d_{jk}}$ representations as in (12).

**The two nonadjacent parts.** Fix $x_2$. Partition the ranges for $x_1,x_3$ into intervals of length $2^{S-\varepsilon P}$, costing at most $O(P^2)2^{d_1+d_3-2S+12\varepsilon P}$ boxes. We show there is at most one pair per box. Let $x,z$ be the coordinate differences of two such pairs. If either is zero, (7) at precision $S$ forces the other to vanish. Suppose both are nonzero.

Set $m=m_1-S$, $u=u_{12}$ and $n=n_{*3}$. Subtracting (13) gives integers
$$
 X=3^{v_2+v_3}x,\qquad Y=2^u z,\qquad Z=3^n w,\qquad
 X+Y+Z=0\bmod2^m,\qquad |w|\le 2^{m-2S+1}.
$$
We have $m-u=m_3-S\ge S$ and $u>S$. Thus $Z\ne0$ by reduction modulo $2^u$. Use the rational $S$-adic Subspace Theorem on $(X,Y,Z)$ with coordinate forms at infinity and at three, and the forms $X+Y+Z,Y,Z$ at two. The product of local absolute values is bounded by
$$
 |x z w|2^{-m}\le 2^{1-2\varepsilon P}.
$$
Indeed the divisibilities by $3^{v_2+v_3},3^n,2^u$ cancel the scaling factors. The height is between $2^S$ and $2^{O(P)}$. Hence there are only finitely many possible rational planes, each given by a relation $aX+bY+cZ=0$ with fixed integers $a,b,c$ not all zero.

If $a\ne c$, reduction modulo $2^u$ gives $2^u\mid(a-c)x$, impossible by $0<|x|\le2^{S-\varepsilon P}$. With $a=c$ and $b\ne c$, reduction modulo $2^m$ gives $2^{m-u}\mid(b-c)z$, equally impossible. Finally if $a=b=c$, then $X+Y+Z=0$ exactly. But $\rho(v_2+v_3)\le d-d_1\le2S$ and $u\le d_{12}\le2S+\rho$, so $|X|+|Y|\le (1+2^\rho)2^{3S-\varepsilon P}<3^n\le |Z|$ for large $P$. This proves the box claim and all three multiplicity bounds.

Write $D_i^*(z)$ for the pair mass of integer differences $z$ of $B_i$ in part $i$, retaining its segment counts and dropping any joint restrictions. By nonnegativity its sixth-power sum can only increase upon reducing differences modulo $2^{u_i}$. Dividing by the power of three from the prescribed count converts the numerator to the binary $V_{u_i}$ there. Drop the count restriction now and apply (3). Thus
$$
       \|D_i^*\|_6\ll 2^{-5u_i/6+\eta_0u_{i,-}+\eta_2u_{i,+}}.
$$
For each fixed shift vector $h_i=x_i'-x_i$, sum
$$
                 \prod_{i=1}^3 D_i^*(x_i)D_i^*(x_i+h_i)
$$
over triples from (13) with the stated size bounds. Hölder with six equal exponents and the three multiplicity bounds gives at most
$$
 O(P^2)2^{\frac23(d_1+d_2+d_3-3S)+12\varepsilon P}\prod_i\|D_i^*\|_6^2.
$$
Combining with (12), using $E_A=\sum_i(d_i-u_i)$ and $d\ge P-4\varepsilon P$, proves (11).

## 5. The count

The squared $\ell^2$ norm of the mass function of $Q_A+2^{2S} Z_C$ equals
$$
             \sum_{z\bmod 2^S}d_A(2^{2S}z)d_C(z).
$$
By Cauchy and (10)–(11) its $\ell^2$ norm is bounded by the product of the fourth roots of those two bounds. The $\ell^2$ norm of the sum of the two ordinary blocks is bounded by the product of the fourth roots of (9) for those two blocks. Indeed the square of that norm is the inner product of their difference masses. One more Cauchy bounds any atom of the sum of all four blocks by the product of the two norms. With polynomial factors understood this gives
$$
    2^{-P+(\gamma_b/12+10\varepsilon)P+\frac14\sum_{H\ne A} L_H
                +(5/12)E_A+(\eta_0u_-+\eta_2u_+)/2}.                 \tag{14}
$$
The sum runs over the two ordinary blocks. Sum over exterior bits with probability parameter $p_0$, at total cost at most one.

For $i=0,1,2$ put
$$
  c_i=-a\log_2 p_i-(1-a)\log_2(1-p_i)-h,\qquad
  \lambda_i=\log_3(p_i/(1-p_i)).
$$
The reciprocal weight for a segment of length $u$ and excess $e$ is $2^{(h+c_i)u-\lambda_i e}$. For each fixed shape multiply (14) by the reciprocal weight of a qualifying word. These weights are constant within a shape since the segment counts are fixed. We have three upper bounds on the same count, one for each choice of $A$. Take their geometric mean.

A marked segment is selected in exactly one of the three bounds. Its average slope coefficient is $(2\lambda_1+\lambda_2)/3\ge\lambda_0+5/36+\gamma_1/6$. Its excess has average cost $5/36$ from the partner term and $\gamma_1/6$ from the ordinary terms in (14). Since its excess is nonnegative the slope increment covers both costs. The remaining slope contribution is at most $\lambda_0 G$ by (1) at time $\ell$. On each of the first three blocks the excess cost per bit above $h$ in the resulting estimate is bounded by
$$
 c=\max\left(c_0+(\eta_0+\gamma_0)/6,\ (2c_1+c_2)/3+(\eta_2+\gamma_1)/6\right)
       \le .001633.
$$
All other bits cost $c_0\le .001508$ above $h$. As the first three lengths total at most $3P$, the exponent after summing over the polynomially many shapes is at most
$$
 h(r+P)+.001508(r-2P)+3(.001633)P+\lambda_0 G
                  -P+(\gamma_b/12+10\varepsilon)P.           \tag{15}
$$
The certificate checks $1-h>.050044$, $\lambda_0<.402174$ and the displayed cost inequalities. Substitution of $P=3(r-G)/7+O(1)$, $\gamma_b=.000010$ gives (2). In particular the term proportional to $G$ accounts for both the terminal count and the reduction in $P$.

## 6. Binary estimates

For a homogeneous binary law let $f_n$ denote the mass function of $V_n$, $N=2^n$, and $\widehat f_n(j)=\sum_x f_n(x)e^{2\pi ijx/N}$. Write $d_n$ for the pair difference law and $F_n=|\widehat f_n|^2=\widehat d_n$. Set
$$
 P_n=N^5\sum_x d_n(x)^6
     =\sum_{j_1+\cdots+j_6=0}\prod_{i=1}^6 F_n(j_i).
$$
The frequencies are modulo $N$. Fix $m\ge2$, write $N_m=2^m$ and let $O,E$ be the unnormalized Fourier transforms of $F_m$ restricted to odd and even frequencies, respectively. They are real by symmetry. For a function on the residues modulo $N_m$ write $\uparrow$ for sorting into nondecreasing order separately in each class of fixed 2-adic valuation, with zero alone. Define
$$
 o(x)=(O^2)^\uparrow(x),\quad e(x)=(E^2)^\uparrow(x),\qquad
 W=\frac1{N_m}\sum_x\left(o(x)^3+15o(x)^2e(x)+15o(x)e(x)^2\right).
$$
For $n\ge m$ we claim
$$
           P_n\le P_{n-1}+W P_{n-m}.                                \tag{16}
$$
All-even frequencies contribute $P_{n-1}$ since reduction discards the last bit. For the remainder write $l=n-m$. Condition on each length-$l$ prefix. Its contribution lifted to the full modulus is $X$ and its suffix contributes $2^l b V_m'$ with an odd multiplier $b$ determined by the prefix. Expand the six $F_n$ as six pairs of transforms and conjugates. For fixed low frequencies $j_i\bmod 2^m$ summing to zero, there are $2^{5l}$ lifts summing to zero modulo $2^n$. The tail factors are fixed during this summation. Orthogonality in the first five lift indices forces the six prefix differences $X_i-X_i'$ to agree modulo $2^l$. The surviving prefix mass times $2^{5l}$ equals $P_l$.

For a fixed surviving tuple and one parity pattern we must therefore bound
$$
   \sum_{\sum j_i=0}\prod_i |\widehat f_m(b_i j_i)\widehat f_m(b_i'j_i)|
$$
over that pattern. Cauchy reduces to bounding sums of $\prod_i F_m(b_i j_i)$ with arbitrary odd multipliers. Split $F_m$ into its even and odd restrictions. The sum of the product with zero total frequency is the average of the product of their six unnormalized Fourier transforms. Each factor thus involves $O$ or $E$ evaluated at an odd multiple of the common argument. Take absolute values. Odd multipliers preserve each valuation class, so the rearrangement inequality permits sorting all six lists together on each class. Indeed, writing the factors as integrals of indicators of upper level sets, the intersection size at fixed levels is at most the smallest of the six sizes, attained for jointly sorted lists. With $k$ odd entries this gives the mean of $o(x)^{k/2}e(x)^{3-k/2}$. There are one, fifteen and fifteen patterns with $k=6,4,2$, respectively. This proves (16).

When $W\le(\lambda-1)\lambda^{m-1}$ and $1<\lambda\le2^{6\eta_i}$, induction in (16) gives $P_n\ll 2^{6\eta_i n}$. For several segments, (3) follows by induction on their number. The event behind $\sum d_n^6$ is agreement of six pair differences. Reveal the first segment of each copy and impose agreement modulo that segment's binary modulus. Conditional on compatible prefixes, the next differences must agree up to fixed translations, with arbitrary odd multipliers on either element of each pair. For any two dilates $f,g$ of the same segment law, the mass $d_{f,g}$ of their difference satisfies
$$
 \sum_z d_{f,g}(z)^6\le
  \left(\sum_z d_{f,f}(z)^6\sum_z d_{g,g}(z)^6\right)^{1/2}
  =\sum_z d_{f,f}(z)^6 .
$$
Indeed equality of the six differences is equivalent to equality of the two vectors of five offsets relative to the first draw in each set of six. Apply Cauchy to the two vector laws. Hölder on the common difference now allows arbitrary translations and different multipliers from pair to pair. This proves the asserted multiplicative bound.

For statement 1 of §1, the analogous and simpler calculation uses
$$
 A_n=\sum_j|\widehat f_n(j)|^4,
 \qquad D_m'=\sum_{j\ {\rm odd}}|\widehat f_m(j)|^4.
$$
One has $A_n\le A_{n-1}+D_m' A_{n-m}$. Indeed sum over all lifts of an odd frequency modulo $2^m$ in the fourth-power expansion. This forces equality of the two prefix pair sums. Hölder on odd frequencies gives the remaining factor $D_m'$ because multiplication by any odd prefix multiplier permutes those frequencies. More explicitly, the lifts yield $2^{n-m}$ times the probability of the prefix congruence, namely $A_{n-m}$. The suffix laws are independent conditional on the prefixes. Discarding their unit phases and applying Hölder gives four factors of $(D_m')^{1/4}$. Thus $D_m'\le\gamma_i\ln 2$ gives $A_n\ll2^{n\gamma_i}$. Fourier inversion and Hölder give the required atom bound, uniformly over odd coefficients.

## 7. Reproducing the constants

Run `python3 checks/verify_binary_barrier.py` with Python 3.9 or newer. The script uses standard-library integer and rational arithmetic. For $p=a'/b'$ and depth $m$, compute $w(x)=(b')^m f_m(x)$ by prepending one bit, sending each residue $x$ to $2x$ and $(2x+1)/3$ with weights $b'-a'$ and $a'$ respectively. For $N=2^m$ write $d(x)=\sum_y w(y)w(y-x)$ and $D=(b')^{2m}$. Integer polynomial packing with base greater than $D$ recovers this cyclic convolution exactly because every ordinary convolution coefficient is bounded by $D$. The verifier folds the coefficients modulo $X^N-1$.

For $x<N/2$ set $d_\pm(x)=d(x)\pm d(x+N/2)$ and let $a=(d_-^2)^\uparrow$, $b=(d_+^2)^\uparrow$ on this half range. Fourier inversion gives
$$
 D_m'=\frac N{2D^2}\sum_{x<N/2}d_-(x)^2,\qquad
 W=\frac{N^5}{32D^6}\sum_{x<N/2}(a(x)^3+15a(x)^2b(x)+15a(x)b(x)^2).
$$
Indeed $O(x)=N d_-(x)/(2D)$ and $E(x)=N d_+(x)/(2D)$ for $0\le x<N/2$, with the squares repeated on the second half. The repeated pairs $x,x+N/2$ lie in the same valuation class except $0,N/2$, each in a singleton class. Sorting on the half range therefore gives the displayed expression.

Depth 16 suffices for $p_0$ and $p_2$. For $p_1$ only $D_m'$ is needed, at depth 12. For (16) take $q=6\eta_i\cdot .693147$ and $\lambda=1+q+q^2/2+q^3/6\le2^{6\eta_i}$. The verifier compares the moment bounds as exact fractions and encloses logarithms by the inverse hyperbolic tangent series with a geometric remainder. The resulting lower bound on the gain in (15) is $267843/14000000$, and the upper bound on the coefficient of $G$ is $5919391/14000000$. For the separate ternary calculation run the [ternary verifier](../checks/verify_ternary_fourth.py).
