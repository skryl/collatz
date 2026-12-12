# Excursions in a long Collatz survival test

We use [Weighted budget](CollatzWeightedBudget.md) (WB), [Endpoint](CollatzEndpoint.md) (E), [Sorted fragments](CollatzSortedFragments.md) (SF) and [Trit cubic](CollatzTritCubic.md) (TC). As there, $N_i$ counts odd inputs in $i$ steps of the shortcut map $T$, $\rho=\log_2 3$, $h=H_2(1/\rho)$ and $D_i=\rho N_i-i$.

**Theorem.** There exists an absolute $\eta>0$ such that on every interval of $2^r$ consecutive nonnegative integers,
$$
 \#\{D_i\ge-\eta r-1\text{ for every }0\le i\le \lfloor1.749r\rfloor\}
                      \ll 2^{(1-.081031)r}.                        \tag{1}
$$
Consequently the [deadline and first-landing estimates](CollatzDeadline.md) hold with $\beta=.08103$. In particular
$$
        \Pr_{1\le n\le X}\{\min_{j\ge0} T^j(n)>B\}
                                   \ll B^{-.08103}
$$
uniformly for $X\ge B\ge4$. This improves the power $.08027$ obtained from TC at a single date. As in WB, the constants are ineffective because of the Subspace Theorem. The proof does not show that every start reaches one.

TC subdivides a parity path finely and uses two convolution factors, each carrying about half the word. We give one factor a collection of long intervals beginning at a local minimum. They have low numerator height even when the count path has large slopes internally. Their total length can be chosen to high accuracy, irrespective of the path shape. We then use *different* moment budgets for the two remaining collections of short intervals and correlate their precision choices within the factor containing the long intervals.

## 1. Choosing the intervals

Fix the exact constants
$$
 p=.749,\quad L=1+p,\quad \tau=.1277,\quad A=p,\quad B=1-\tau,\quad
        f=A/(A+B),\quad .46<f<1-f<.54 .
$$
Throughout this proof $B$ denotes this length and $\epsilon>0$ is arbitrarily small.

Suppose $F$ is a nonnegative continuous function on $[0,L]$ starting at zero. We can select a finite family of disjoint intervals, allowing contact at endpoints, with total length in $[\tau-\epsilon,\tau]$. On each interval the minimum is attained at the left endpoint. The two endpoint values agree, except possibly on a final interval ending at $L$.

Indeed, if the remaining length sought is $2s$, take the highest level $z$ such that some closed interval of length $s$ lies in $\{F\ge z\}$. This maximum exists by compactness. Take a closed component $[a,b]$ of this superlevel set of length at least $s$. At $a$ the value is $z$, also if $a=0$. Every open interval on which $F>z$ has length at most $s$, or else an interior compact interval would contradict maximality. Thus we can cut from $a$ to the first time at or after $a+s$ with value $z$, using $b$ if none exists on $[a+s,b]$. This takes between $s$ and $2s$, and ends at the starting level unless the cut reaches the right boundary.

Erase the cut, joining equal endpoints or shortening the domain if it is a terminal cut. Continue on the remaining continuous path, halving the residual demand or better at each step. The path still starts at zero because the removed length is at most $\tau<L$. A cut crossing an erased interval can be lifted back over that interval in full. Points in the erased interval are at least as high as the join, so the lifted cut still starts at its minimum. When a terminal cut touches an earlier erased terminal segment, merge them. These observations, or induction on the cuts in reverse order, prove the assertion.

Take the piecewise linear count path through the points $(i/r,D_i/r)$ up to $\ell=\lfloor Lr\rfloor$, extended constantly to $L$. All paths are $1$-Lipschitz. We first bound any sequence as $r\to\infty$ whose paths converge uniformly to a fixed nonnegative $F$. More precisely the bounds apply in a sufficiently small fixed uniform neighborhood of $F$, as detailed in §4. Select the intervals above on $F$, and call them the special pieces. Fix these intervals and round the cut times to the nearest step on each actual path. Give all special pieces to family one.

For every piece of $u_j$ steps starting at $s_j$ write $v_j$ for its odd count, $e_j=\rho v_j-u_j$ and
$$
  d_j=u_j+D_{s_j+u_j}-\min_{s_j\le i\le s_j+u_j} D_i
$$
for the local height in SF §1. On the special pieces the total of $(-e_j)_+$ and the total of $d_j-u_j-e_j$ are at most $\epsilon r$ each for all sufficiently close paths and large $r$. Further, the sum of the excesses on the remaining intervals is at least $-\epsilon r$. Indeed the limiting special excesses vanish except for the possible final interval, where the increase is at most $F(L)$.

On each remaining interval of positive length take a sufficiently fine fixed partition into equal cells. Split every cell into two pieces of proportions $f,1-f$ assigned in that order to families one and two. These are the regular pieces. Round endpoints as above. Write $U$ for each actual cell length, and $\bar y$ for the odd count on that cell divided by $U$. Put $H_j=\max(u_j,\rho v_j)$ for a regular piece. We may and do require
$$
 \sum_{\rm reg} \left(d_j-H_j+|v_j-\bar y u_j|\right)
         \le \epsilon r,\qquad
 \sum_{\rm cells,\ except\ first\ in\ each\ interval}
             U|\bar y-\bar y_{\rm preceding}|\le\epsilon r .        \tag{2}
$$
Also require the total length of the first and last cells of the remaining intervals to be at most $\epsilon r$, and every cell length to be at most $\epsilon r$. These conditions follow as in WB (2). For the fixed limiting function approximate its derivative in $L^1$ on each remaining interval by continuous functions. The sum over cells of the integrals of the absolute deviations from cell averages tends to zero, as does the sum of adjacent average changes weighted by cell length. The former sum controls the dips below the smaller piece endpoints and the errors in the corresponding piece slopes. Use strict margins on $F$ and then uniform continuity of all finitely many functionals in the uniform norm, including the minima. Rounding introduces only bounded errors for this fixed partition. Each piece length is bounded below by a positive constant times $r$, with the constant allowed to depend on the partition.

## 2. Box separation for the two families

Use $P=\ell-r$ and set **$H_j=u_j$ on special pieces**, even if $e_j>0$. Use zero width exponent on the first and last regular cell of every remaining interval by setting $\delta_j=H_j$ there. On the other regular pieces put
$$
                \delta_j=(u_j-\rho(v_j+v_{j-1}))_+
$$
with the immediate chronological predecessor in the whole word. On special pieces put $\delta_j=(-e_j)_+$. Fix a shape as in SF, including all piece counts and local heights.

We claim WB (3) for these data. In either family, for $J$ with $\sum_{j\in J}H_j\le P$, after fixing all the other integer numerator differences, the number of choices inside $J$ compatible with a rounded collision is at most
$$
      r^{O(1)} 2^{\epsilon P+\sum_{j\in J}(d_j-H_j+\delta_j)}.      \tag{3}
$$
Use boxes with side lengths $2^{(1-\epsilon)(H_j-\delta_j)}$ and the same forms as in WB §1. With $N=N_\ell$, $n_j=N_{s_j+u_j}$ and nonzero changes $x_j$ inside a box, the congruence has terms
$$
          X_j=2^{s_j}3^{N-n_j}x_j,\qquad
          W=3^Nw,\quad |w|\ll 2^{\ell-P}.
$$
The pivot at $W$ gives the same product bound $\ll 2^{-\epsilon P}$ in every reduced form retaining that variable. When $W$ vanishes or disappears, for the earliest remaining $X_i$ we need
$$
               \sum_{\rm remaining}(H_j-\delta_j)\le\ell-s_i.
$$
Each special piece uses at most its own length. Each regular cell supplies at most one active coordinate, of width exponent at most $\rho(.54 U+O(1))< U$. If the earliest remaining coordinate starts inside a cell, charge its width to the next full cell of the same remaining interval, and do likewise for each later active coordinate of that interval. This works since the last cell is inactive and cell lengths in one interval differ by $O(1)$. The product is thus $\ll2^{-\epsilon(\ell-s_i)}$, exponentially small. The elimination in E §1 gives $W+\sum X_j=0$ over the integers.

At the last changed regular piece the preceding piece is in the other family, so $3^{v_j+v_{j-1}}\mid x_j$. The selected width precludes this. At the last changed special piece we have at least $3^{v_j}\mid x_j$, and $H_j-\delta_j\le\rho v_j$, again impossible. This proves the claim, including when the special piece begins at time zero or ends at $\ell$.

## 3. Precision and moment choices

Use the following regular lengths and required regular precision, divided by $r$.

| Family | Target length $l_i$ | Required precision $p_i$ |
|---|---:|---:|
| One | $A$ | $p-10\tau/11$ |
| Two | $B$ | $p$ |

The actual regular lengths differ from the targets by $O(\epsilon)$ in these units. In fact family one has regular length at least $pr-O(1)$ in steps, by selecting at most $\tau$ on $F$. Use the ordinary option lists of TC §3 and WB §§2–3 on the regular pieces. Use the same *cell* slopes $z=\rho\bar y-1$ for both families, but let them choose their options independently. In family $i$ use budget
$$
        b_i=1-p_i/l_i,\qquad L_i=2/(1+b_i),\qquad
              g_1=.080231,\quad g_2=.080286 .
$$
The role of $L_i$ is only to specify parameters in WB (6). The [rational checker](../checks/verify_excursions.py) verifies that inequality with reciprocal budget $b_i$, price $.05004447-g_i/L_i$ and slope range $[.20,.355]$, in each case. Strict feasibility holds since $1/8<b_i$.

Within family $i$, use the convex separation of WB §3 with means weighted by cell length $U$. The mean excess is at least $-O(\epsilon)$ by §1. Thus there are choices of moments with reciprocal orders $b'_j$ giving
$$
 \sum_{\text{regular in family }i}(1-b'_j)H_j
                      \ge p_i r-O(\epsilon r),                   \tag{4}
$$
and the sum of regular contributions above the family baseline $-P/2$ is at most
$$
                (h+.05004447-g_i/L_i)l_i r+O(\epsilon r).          \tag{5}
$$
Here (4) uses $H_j=u_j(1+z_+)$ up to errors summable by (2). The weighted mean applies since each regular piece has length the fixed family fraction of $U$ up to rounding. We detail below both the steep slopes in (5) and the precision allocation needed for its use.

**Steep slopes.** The cost formula in WB §2 has exponent
$$
             \tfrac12\big[(1-b'_j)(d_j+\delta_j)-B_j b'_j\big]    \tag{6}
$$
per piece, where $\sum_x w_j(x)^{1/b'_j}\ll2^{-B_j}$ for the difference masses, with counting measure on words. By (2), for a piece of length fraction $f_i\in\{f,1-f\}$ the new $\delta_j/u_j$ may be replaced by $(1-\rho\bar y/f_i)_+$, with total weighted error $O(\epsilon r)$. This is because the two consecutive piece lengths sum to $U+O(1)$ and neighboring cell slopes agree to the stated accuracy. The first and last regular cells are absorbed in the error. Thus there is no extra term for $\rho\bar y\ge f_i$. Otherwise we use the binary negative-excess options, with tilt $t\ge.555$.

For clarity one can replace $\bar y$ by the piece proportion $y=v_j/u_j$ in the last positive-part expression at the same cost. When $y<f_i/\rho$ use the entropy estimate of E §2 with the actual count retained. For the Bernoulli mass before conversion to counting measure, its bound on (6) divided by $u_j$, up to the height errors, is
$$
        1-\frac{\rho y}{2f_i}-\frac{H_2(y)}2-D(y\Vert t)
              \le \tfrac12\log_2\!\big(4(1-.555)^2+
                            4(.555)^2 3^{-1/.54}\big)<0.
$$
Here $D$ is relative entropy in bits. The first inequality uses $y<f_i/\rho<.555$ and then the binary entropy maximum, and the last is checked with $1/.54>11/6$. Thus these costs are bounded by the unaltered binary row allowances. If a piece slope is on a different side of zero from the cell slope, use the assigned row and charge its Lipschitz error, as in E. In particular no entropy estimate is needed on a positive cell since its original positive-part replacement was already zero. This justifies (5) using (6).

**Special pieces.** Use the binary option $t=5/8,\ q=11$ in SF (6) on every special piece. Its reciprocal is $1/11$. In (6) use
$d_j=u_j+e_j$ and $\delta_j=0$ apart from the summable errors from §1. The special excess has coefficient
$$
        -\lambda(5/8)+5/11<-.0104
$$
after conversion to counting measure. Since its total negative part is at most $\epsilon r$, the sum of special contributions above the baseline is at most
$$
             (h+.000221)\tau r+O(\epsilon r),                     \tag{7}
$$
using $c(5/8)+.000225/2<.000221$ in SF's notation.

**Realizing (6).** In each family we need a random set as in (3) with inclusion probabilities $\pi_j\le1-b'_j$ and expected total precision $\mathbb E\sum_{j\in J}H_j\ge P-O(\epsilon r)$. Indeed the Hölder argument of WB §2 on the complements then gives (6). For family two this is WB's rounding, since all its pieces are small. For family one a fractional rounding error on a special piece could cost a fixed fraction of $r$. The following choice avoids this.

Put $T_*=\sum_{\rm special}u_j$ and $V=\sum_{\rm regular}H_j$, restricting to family one. In particular $V\ge P-O(1)$. Start with $\pi_j=1-b'_j$ on the regular pieces and, if necessary, scale them down uniformly to make
$$
 Q=\sum_{\rm regular}\pi_j H_j\le P-\tfrac{10}{11}T_* .
$$
By (4) this is an equality up to $O(\epsilon r)$. Each $\pi_j>1/11$, since all regular options have $1-b'_j\ge1/2$ and the scaling factor, if used, is at least $(P-10T_*/11)/(\rho(A+O(\epsilon))r)>.5$.

With probability $1/11$ omit **all** special pieces and give the regular pieces fractional inclusion probabilities $q_j\ge\pi_j$ totaling $\min(P,V)$ in precision. This is achieved by interpolation towards the all-ones vector. With probability $10/11$ include **all** special pieces and give regular pieces fractional inclusion probabilities $(11\pi_j-q_j)/10$, lying in $[0,1]$. In this latter case the total nominal precision including the special pieces is
$$
            T_*+(11Q-\min(P,V))/10 = P+O(\epsilon r).
$$
In either case scale down the regular probabilities if needed so that the conditional nominal precision is at most $P$. Now round only the regular probabilities as in WB §2, holding the weighted sum fixed while moving to vectors with at most one fractional coordinate and then rounding that coordinate down. Each rounding costs at most $O(\epsilon r)$ in expectation. All special probabilities remain exactly $10/11$, regular probabilities have at most their original allowed values, and the required precision follows. This proves applicability of (6) and hence of (5) and (7).

## 4. Uniformity and conclusion

By Cauchy–Schwarz on the rounded sums in the two families, as in WB, the exponent for each fixed shape is at most
$$
   -P+(h+.000221)\tau r+
     \sum_{i=1,2}(h+.05004447-g_i/L_i)l_i r+O(\epsilon r)
$$
apart from polynomial factors. We have $1-h>.05004447$ and $A+B+\tau=L$. The checker gives
$$
       (.05004447-.000221)\tau + \sum_{i=1,2}g_i l_i/L_i
                                                   >.081032 .
$$
There are polynomially many shapes for each fixed partition. All errors displayed as $O(\epsilon r)$ have absolute implied constants. In (2) they are summed before use, the two conditional roundings each lose at most one regular piece and the number of moments is fixed. Rounding of cut positions, logarithmic errors, polynomial degrees and size thresholds may depend on the partition.

Choose sufficiently small $\epsilon$ once. The nonnegative $1$-Lipschitz paths starting at zero form a compact set in the uniform norm. For each path we have given a fixed partition and an open neighborhood on which the estimates hold for sufficiently large $r$. Take a finite subcover. The union of these neighborhoods includes every count path with minimum at least $-\eta-1/r$ in normalized units, for some $\eta\in(0,10^{-7}]$ and all sufficiently large $r$. Indeed the positive part of the path belongs to the compact set and has uniform distance at most $\eta+1/r$. Summing the finitely many estimates and absorbing the errors proves (1). Its horizon is below $2r$, so the stated application follows from the barrier input of the deadline theorem.

## 5. Paying for depth losses

For every $G\ge0$ we have
$$
 \#\{D_i\ge-G\text{ for every }0\le i\le \lfloor1.749r\rfloor\}
                \ll 2^{.918968r+.355G}.                             \tag{8}
$$
The slightly stronger constant term compared with (1) uses the strict margin above $.081032$ in the checker. Use compactness as in §4, but take a general signed $1$-Lipschitz path $F$ starting at zero. Write
$$
           g(t)=-\min_{0\le v\le t}F(v),\qquad F^+(t)=F(t)+g(t).
$$
We give the local estimate in a sufficiently small neighborhood of each such path by two cases.

**At least $\tau$ units of time with $F^+>0$.** On the closure of each connected component of this positive set, $g$ is constant. Take finitely many with total length at least $\tau-\epsilon/2$. Apply the selection of §1 separately to obtain special pieces of total length in $[\tau-\epsilon,\tau]$. One can take complete components up to the first exceeding the remaining demand, then apply §1 just inside that component. Use $F$ after subtracting the component's initial value. For a component not reaching $L$ this path returns to zero at its right endpoint, so even a terminal cut ends at its starting level.

Their aggregate excess in the limiting path is at most $F(L)+g(L)$, since only a final interval can have positive excess and it then starts at a value at least $-g(L)$. Thus the regular pieces on an actual path of minimum at least $-G$ in step units have aggregate excess at least $-G-O(\epsilon r)$ by continuity. The weighted mean of cell slopes is this sum divided by the total regular length. Hence the slope cap $.355$ in WB (6) gives an additional cost for the two bounds (5) together of at most $.355G+O(\epsilon r)$, since their lengths sum to the regular length up to $O(\epsilon r)$. All other steps are unchanged.

**Less than $\tau$ units of time with $F^+>0$.** Use only regular pieces, splitting the fine cells equally. On the complement of this positive set the derivative of $F$ is nonpositive almost everywhere. Indeed the nonnegative function $F^+$ has derivative zero wherever differentiable at an interior zero, and $g$ is nondecreasing. Thus in a sufficiently fine partition the fraction of cells where the mean slope exceeds $\epsilon$ is less than $1/10$. This follows by $L^1$ approximation of the derivative by its cell means and $\tau/L<1/10$. For sufficiently close actual paths and all large $r$, cells with $z>2\epsilon$ therefore have at most $1/10$ of the total length. Also ensure (2) as before.

In both families take the positive ternary option $12/19$ there. Elsewhere take the binary rows $.596$ and $.597$ of SF §4 at order $11$, in proportions $3/4,1/4$. Apply the binary negative-slope calculation also at slopes in $[0,2\epsilon]$, absorbing the Lipschitz error. The mean reciprocal is at most $1/20+9/110<2/L-1$, enough for the ordinary precision allocation of WB. The checker verifies that both row choices have $C_i<.00368$, the negative option has slope below $.355$ and the positive one above $.355$. We get a total exponent at most
$$
                -P+(h+.00368)Lr+.355G+O(\epsilon r)
$$
apart from polynomial factors. This works since $(.05004447-.00368)L>.081032$.

Taking a finite subcover over the signed paths proves (8).

## 6. Coding and compression

Our estimate (8) gives the respective coefficients in [Residual coding](CollatzResidualCoding.md) (1) and (2), namely
$$
                         .459484,\qquad .918968 .
$$
Its §1 takes $A=.918968,\ B=.355$, using (8) for the full path to $\ell$. Indeed the relative logarithmic correction bound there holds at every earlier time, so its proof of (5) gives the full-path lower barrier with $G=r-y+2$. The horizon condition $1.749(k+1)<2y$ holds when $y\le k\le1.1y$ and $y$ is sufficiently large. The tail cutoff is valid since $2-A<1.1$, and the geometric ratio is less than one since $A+B<2$. All remaining steps there are unchanged.

For intervals $I$ of $n\ge2$ consecutive nonnegative integers and $k=\lceil\log_2n\rceil$ we have
$$
         |\{(T^t y,N_t(y)):y\in I\}|\ll n^\nu\qquad (t\ge Ck).
$$

| $C$ | $\nu$ | Stages before binary count |
|---:|---:|---:|
| 2 | .93793 | 1 |
| 3 | .92900 | 2 |
| 4 | .92349 | 2 |
| 5 | .92108 | 3 |
| 6 | .92005 | 3 |
| 7 | .91941 | 4 |
| 8 | .91923 | 5 |
| 9 | .91908 | 5 |
| 10 | .919026 | 6 |
| 12 | .918981 | 7 |
| 15 | .9189696 | 9 |
| 18 | .91896818 | 10 |
| 20 | .91896805 | 11 |

Use [Compression](CollatzCompression.md) §§1–3 and the schedule of WB §4 with $A=.918968,\ B=.355,\ L=1.749$. In a barrier stage of rank $R\ge r$ discard the starts counted by (8), at most $O(2^{R-(1-A)r+BG})$ by subdivision. Stop the others at their first $i\le\lfloor Lr\rfloor$ with $D_i<-G$. Group them by $i,N_i$. Each group's images occupy an interval of length at most $2^{R-G}+O(r)$, since the slope is at most $2^{-G}$ and the additive term is at most $i/2$. Indeed each odd update contributes a half times the slope from just after that step to the stopping time, which is at most one by the record property. This gives the rank and time changes of WB with polynomially many groups, so the checker uses its rational schedule unchanged. The continuation costs in the two clock coordinates are fixed within each group. In particular Compression §7 now has exponent $.91896818$ at $C=18$. These size bounds do not verify its finite trace comparisons.
