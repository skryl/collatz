# Allocating precision by the positive variation of a Collatz path

Let $N_i$ denote the number of odd inputs in $i$ shortcut steps, $\rho=\log_2 3$,
$h=H_2(1/\rho)$ and $D_i=\rho N_i-i$. We improve the
[excursion count](CollatzExcursions.md), abbreviated EX. We also use
[Weighted budget](CollatzWeightedBudget.md) (WB),
[Trit cubic](CollatzTritCubic.md) (TC),
[Sorted fragments](CollatzSortedFragments.md) (SF) and
[Fractional barrier](CollatzFractionalBarrier.md) (FB).

**Theorem.** For either row below, every integer $r\ge1$, every $G\ge0$ and every
interval of $2^r$ consecutive nonnegative integers,
$$
  \#\{D_i\ge-G\text{ for all }0\le i\le\lfloor1.74r\rfloor\}
       \ll 2^{(1-\gamma)r+CG}.                                  \tag{1}
$$

| $\gamma$ | $C$ |
|---:|---:|
| $.081712$ | $.39$ |
| $.08160$ | $.366$ |

In particular the [deadline and first-landing estimates](CollatzDeadline.md)
hold with $\beta=.08171$. Indeed $G=10^{-7}r+1$ gives their barrier hypothesis
with exponent $.081711$. The threshold $B$ in the resulting estimate
$$
    \Pr_{1\le n\le X}\{\min_i T^i(n)>B\}\ll B^{-.08171}
$$
may grow arbitrarily slowly. This gives no proof that every orbit reaches
one. The implied constants remain ineffective because of the Subspace
Theorem in EX.

The allocation in EX required enough regular pieces in family one to
supply the whole target precision on their own. We give that family
fewer regular steps when their total positive excess supplies the difference.
If the positive excess is small, we retain the original length restriction
and price the excess explicitly in a modified dual bound.

## 1. New moment certificates

Keep the regular moment options of WB and add the following two options
on pieces of positive excess. The notation $c,\lambda$ follows SF.

| Tilt $t$ | Order $q$ | Cost $C_i$ | Slope $s_i$ |
|---:|---:|---:|---:|
| $.630$ | $3$ | $c(t)+.00332/2$ | $\lambda(t)-.00332/2$ |
| $.639$ | $9$ | $c(t)+.000420/2$ | $\lambda(t)-4/9$ |

The [checker](../checks/verify_clock_excursions.py) requires Python 3.9+,
C++17 with unsigned 128-bit integers and about 3 GiB of memory. Run it in
the checks directory. The flag `--rates-only` skips both new moment certificates
and verifies only the rational calculations using their stated bounds. As
in EX, the inherited tables require their respective checkers.

For the first row repeat TC §§1–3 with $d=9$, $R=19683$, $K=13122$,
$\eta=.00332$. The integer test TC (4) now uses
$$
  1.010980 < (1+1.09861\,\eta)^3 < 3^{3\eta}.
$$
The search performs 150, 70, 60, 75 and 122 iterations at depths five
through nine, respectively. The checker compiles [the TC program](../checks/verify_trit_cubic.cpp)
with only the depth, search parameters, displayed label and multiplier
changed. The proof uses all $3KR=774840978$ integer inequalities on
a table of $KR=258280326$ positive entries. The recurrence and bounds
on its arithmetic are unchanged from TC §2. In particular the final
products are bounded by the larger of $10^6\cdot3(3\cdot10^{10})^3$
and $3\cdot1010980(10^{10})^3$, both below $2^{128}$.
For the second row the checker invokes the binary test of FB at depth
ten with 240 search rounds and loss 420 millionths. The reciprocal is
$1/9$ and the slope reduction $(1-1/9)/2=4/9$. In each test only
the search uses floating point.

## 2. Cutting and pricing

Put $p=.74$, $L=1+p$, $P=\lfloor Lr\rfloor-r$, $\tau=.14$ and $Q=.0151$.
Fix a small $\epsilon>0$ and consider any limiting signed $1$-Lipschitz
path $F$ on $[0,L]$ with $F(0)=0$. Use the reflection
$$
         H(t)=F(t)-\min_{u\le t}F(u).
$$
Suppose first that $H>0$ on a set of length at least $\tau$.
By EX §§1,5 take a fixed finite union of special intervals of total
length in $[\tau-\epsilon,\tau]$, all in family one. Use $R_0$ for their
complement and $R=L-\tau=1.6$. Define
$$
            q_+=\frac{1}{|R_0|}\int_{R_0} (F'(t))_+\,dt .
$$
Choose the following parameters. The two target regular lengths are
$A$ and $B=R-A$. The number $v$ prices the positive variation.

| Case | $A$ | $B$ | $v$ | $g_1$ | $g_2$ |
|:---|---:|---:|---:|---:|---:|
| $q_+\ge Q$ | $.729$ | $.871$ | $0$ | $.080901$ | $.080929$ |
| $q_+<Q$ | $.740$ | $.860$ | $.04$ | $.081677$ | $.082229$ |

In every fine regular cell take family fractions $A/R,B/R$ as in EX §1.
For an actual cell of $U$ steps use $z=\rho\bar y-1$ with $\bar y$ the
cell's odd proportion. In addition to EX (2) impose
$$
  \sum_{\rm cells} U z_+ = q_+ Rr+O(\epsilon r).                   \tag{2}
$$
Indeed the derivative of the fixed path is approximated in $L^1$ by
its cell averages, and positive part is Lipschitz. This gives the estimate
on $F$ using $|R_0|=R+O(\epsilon)$. Fix the mesh and then take sufficiently
close actual paths and large $r$ to preserve (2). Use the same parameter
row throughout this neighborhood, including when $q_+=Q$.

The width proof EX §2 applies since both fractions lie in $(.45,.55)$
and $.55\rho<1$. Its steep-slope estimate in §3 uses
$$
         4(.445)^2+4(.555)^2\,3^{-1/.55}<1,
$$
verified using $1/.55>9/5$. All special-piece options and costs are
unchanged. In particular their reciprocal order is $1/11$, their total
cost above their share of the baseline is at most
$(h+.000221)\tau r+O(\epsilon r)$, and the aggregate regular excess is
at least $-G-O(\epsilon r)$ by EX §5.

For $l_1=A$, $l_2=B$ take $p_1=p-10\tau/11$, $p_2=p$, and
$$
            b_i=1-p_i/l_i,\qquad L_i=2/(1+b_i).
$$
In family $i$ apply the test WB (6) with budget $b_i$, price
$\kappa_0-g_i/L_i$, where $\kappa_0=.05004447<1-h$, and slope range
$[.20,.39]$. For the purpose of this test replace every positive-excess
option's slope $s_j$ by $s_j+v$. The test passes for both families
on both rows, with $1/8<b_i$. Equation WB (5) is unchanged, so by
the convex separation in WB §3 we obtain EX (4) and the stated
price bound for the cost **minus** $v z_+$ per step. The modified
cost agrees with the original cost at $z=0$.

For clarity, let $\bar z=\sum U z/\sum U$ on the regular cells.
The modified sum for family $i$ above the baseline $-P/2$ is bounded by
$$
    l_i r\left(h+\kappa_0-g_i/L_i+.39(-\bar z)_+\right)
               +O(\epsilon r)
$$
up to logarithmic costs for the fixed partition. The two slope terms
together cost at most $.39G+O(\epsilon r)$, by the aggregate regular
excess bound. Returning to the original costs of both families adds at
most $v QRr+O(\epsilon r)$ by (2) and the choice of row.

## 3. Realizing the regular precision

For a regular piece of $u_j$ steps and $v_j$ odd inputs put
$H_j=\max(u_j,\rho v_j)$ as in EX. The key condition for correlated
rounding in family one is
$$
  V=\sum_{\rm regular\ in\ family\ one} H_j
    = A(1+q_+)r + O(\epsilon r)\ge P-O(\epsilon r).              \tag{3}
$$
The equality follows from (2) and EX (2). The inequality holds on the
second row since $A=p$, and on the first since
$.729(1+.0151)=.7400079>p$.

Here are the details where EX §3 used the larger regular length.
With $T_*$ the total number of special steps, start the regular inclusion
probabilities at one minus the chosen reciprocal orders and reduce
proportionally if needed so their precision total is
$W=P-10T_*/11+O(\epsilon r)$ and never exceeds $P-10T_*/11$.
This is possible by EX (4). The reduction factor is at least
$(p-10\tau/11)/(\rho A)-O(\epsilon)>1/2$, so every probability
$\pi_j$ is greater than $1/11$.

With probability $1/11$ omit every special piece. Interpolate regular
probabilities towards one to reach $\min(P,V)$ in precision. Write
$q_j$ for these conditional probabilities. Otherwise take every special
piece and use regular probabilities $(11\pi_j-q_j)/10$.
These are in $[0,1]$ and now the total precision is
$$
      T_*+(11W-\min(P,V))/10=P+O(\epsilon r).
$$
In both cases the target holds by (3). Scale down if necessary and
round the regular probabilities as in WB §2 at a cost of $O(\epsilon r)$.
The second family uses only that rounding. This proves applicability
of the moment estimate EX (6).

Combining the families as in EX §4 gives the gain up to partition
errors, before the depth cost, as
$$
      (\kappa_0-.000221)\tau+g_1 A/L_1+g_2 B/L_2-vQR .
$$
The exact lower bounds on the two rows are respectively
$4494183059/55000000000$ and $4494556719/55000000000$,
both greater than $.081712$.

## 4. Companion estimate and short excursions

For the second row of (1) repeat the proof with
$\tau=.125$, $A=p$, $B=1-\tau$, $v=0$ regardless of positive variation.
The two budgets admit the common smaller budget
$b=125/814>1/8$. The checker verifies WB (6) with slope cap $.366$
and common price
$$
       \kappa_0-\frac{.08160001-(\kappa_0-.000221)\tau}{L-\tau}.
$$
Thus the gain before errors is $.08160001$.

For either choice of $\tau$ it remains to consider
$|\{H>0\}|<\tau$. Use the last case of EX §5 with equal family
fractions and no special intervals. On at most $1/10$ of the length,
where the cell slope exceeds $2\epsilon$, take the positive ternary
option $12/19$ of order two. On the remaining cells take the negative
binary option of order eleven with tilt $.600$ for the first row
of (1), $.599$ for the second. Their respective losses in SF are
91 and 86 millionths. On slopes in $[0,2\epsilon]$ the Lipschitz
cost is absorbed as in EX. The average reciprocal is bounded by
$1/20+9/110<2/L-1$. In each case the two slopes bracket the
prescribed $C$ and both costs are strictly below
$\kappa_0-\gamma/L$. This gives (1) after the compactness step of
EX §§4–5. All error bounds in units of $\epsilon r$ are uniform.
The partitions, neighborhoods and polynomial factors can depend on
the limiting path before passage to a finite subcover.

## 5. Consequences for compression

As in EX §6, the [residual coding](CollatzResidualCoding.md)
coefficients in (1) and (2) can respectively be taken as
$.459144$ and $.918288$. Indeed $1.74\cdot1.1<2$,
$2-.918288<1.1$ and $.918288+.39<2$.

For intervals $I$ of $n\ge2$ consecutive nonnegative integers and
$k=\lceil\log_2 n\rceil$, we have
$$
    |\{(T^t y,N_t(y)):y\in I\}|\ll n^\nu\qquad(t\ge c k).
$$
Apply exactly the stopping and rank schedule of EX §6 with the
second row of (1) through $c=6$, the first from $c=7$ on.

| $c$ | $\nu$ | Stages before binary count |
|---:|---:|---:|
| 2 | .93786 | 1 |
| 3 | .92868 | 2 |
| 4 | .92312 | 2 |
| 5 | .92059 | 3 |
| 6 | .91955 | 3 |
| 7 | .91886 | 4 |
| 8 | .91862 | 5 |
| 9 | .91844 | 5 |
| 10 | .918368 | 6 |
| 12 | .918307 | 7 |
| 15 | .9182906 | 9 |
| 18 | .91828832 | 10 |
| 20 | .91828809 | 11 |

These bounds improve the size estimates alone. The finite trace tests
of [Compression](CollatzCompression.md) §7 still require their comparisons.

## 6. One date without conditions on the earlier path

When only the last count matters, the two certificates of §1 give
$$
  \#\{D_{\lfloor Lr\rfloor}\ge y\}
    \ll 2^{Ar+B(-y)_+-.20(y)_+}
$$
on every interval of $2^r$ nonnegative integers, for all real $y$.

| $L$ | $A$ | $B$ |
|---:|---:|---:|
| $1.74$ | $.91908$ | $.358$ |
| $1.75$ | $.91912$ | $.354$ |
| $1.77$ | $.91930$ | $.343$ |

These follow directly from WB §§1–3 with the enlarged list. The
checker verifies WB (6) for each row, using the unmodified slopes.
In each case $2/L-1>1/8$. In particular the first row improves
the exponent at $y=0$ in TC (1), with a slightly earlier observation
time. At $L=1.75$ the second row gives an improvement for $y\ge0$.
