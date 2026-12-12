# Affine tests with moving translations and a sumset formula

Let $f_i$ be bounded invariant labels for the shortcut Collatz map, with natural means $h_i$. We strengthen the [linear forms theorem](CollatzLinearForms.md), abbreviated LF, in three directions. Signs of proportional rows may be opposite, translations may be as large as the input scale, and coefficient growth up to $X^{o(1)}$ is allowed. We use the determinant, visit and angular estimates of LF. The key additional observation is a congruence for the intercept on a fixed lattice fiber.

## 1. Result

With $B\subset\mathbb R^r$ fixed bounded Jordan measurable of positive volume, take $\mathbf n$ uniform on $\mathbb Z^r\cap XB$, and
$$
         V_i(\mathbf n)=A_i(\mathbf n)+b_i
$$
for $m$ fixed, $A_i$ nonzero integer linear forms of maximal absolute coefficient $a_i=X^{o(1)}$, and $b_i$ arbitrary integers with $|b_i|=O(Xa_i)$. Assume $V_i(X\mathbf w)>0$ almost everywhere on $B$. The sole pairwise restriction is
$$
                   A_i\ne 2^u3^v A_j
                  \qquad(i\ne j,\quad u,v\in\mathbb Z).           \tag{1}
$$
Then, with any bounded convention on nonpositive inputs,
$$
                \mathbb E\prod_i f_i(V_i(\mathbf n))
                             =\prod_i h_i+o(1).                    \tag{2}
$$
For example for any bounded invariant labels $f,g$,
$$
                 \sum_{n=1}^{N-1} f(n)g(N-n)
                           =N h(f)h(g)+o(N).
$$
Thus if $f,g$ indicate invariant sets of positive density, every sufficiently large integer is a sum of one member of each in asymptotically the random proportion. Here the slopes are $1,-1$, so no restriction is needed on the integer represented.

With $g$ the indicator of failures and $f$ the indicator of successes this would apply under a counterexample by the basin theorem cited in LF. In that case every sufficiently large integer has a representation as a sum of a success and a failure. In particular, if an unbounded set of integers admitted no such mixed representation, the Collatz conjecture would hold. The existence of such an unbounded set is not proved here.

## 2. Angular reduction

Set $x=\log_2 X$ and retain $\alpha,d$ from LF. By taking $t$ shortcut steps for $2^t$ the common binary power dividing the coefficients of $A_i$, replace the $i$th input exactly by another integer affine form whose linear part is $3^p2^{-t} A_i$ for some $0\le p\le t$. Indeed the first $t$ parities are fixed by $b_i$, and the intercept is $3^p2^{-t}b_i+F$ for a nonnegative $F\le 3^p$. Thus all hypotheses persist including (1), and we can suppose each row has an odd coefficient.

Normalize by $l_i=\lfloor\log_2 a_i\rfloor$, taking
$$
                    L_i(\mathbf w)=2^{-l_i}(A_i(\mathbf w)+b_i/X).
$$
On subsequences these affine forms converge to nonconstant affine forms, positive almost everywhere by the hypotheses. Restrict to the boxes of LF §1 on which all $L_i$ are bounded above and below by fixed positive constants. For $\mathbf n=\lfloor X\mathbf w\rfloor$ we may compare $V_i(\mathbf n)$ to $\lfloor U\rfloor$ for $U=X2^{l_i} L_i(\mathbf w)$ by the same equal-slope comparison as there. The difference is $X^{o(1)}$ and fixed given the fractional parts, with an odd stride in one coordinate.

Take $j_i=\lfloor l_i/(2d)\rfloor+C$ for a constant integer $C$ large enough that
$$
                  t=l_i+\lfloor \log_2 L_i(\mathbf w)+\alpha j_i\rfloor
$$
is nonnegative on the box. This $t$ has a bounded number of possible values, all $o(x)$, with $|j_i-t/2|=O(1)$. The input defining $g_{x,i}(\log_2 L_i(\mathbf w)+\alpha j_i)$ equals $\lfloor3^{j_i}2^{-t}U\rfloor$. Its label agrees with that of $\lfloor U\rfloor$ with probability $1-o(1)$. Indeed $U$ has density $O(2^{-l_i}/X)$ on a range of order $2^{l_i}X$. For each fixed possible $t$ reveal the fractional part and $t$ bits, using this marginal domination before restricting to that choice of $t$. The $t$-step state of $\lfloor U\rfloor$ and the rounded comparison have odd strides $3^q,3^{j_i}$, with $q$ binomial on these prefixes. The expected absolute gap is $O(\sqrt{1+t})=o(\sqrt x)$ and the normalized offset is $\exp(o(x))$ deterministically by the affine formulas. Thus the same short burn and pair bound as in LF §1 apply.

We now prove LF (3) for affine $L_i$ and arbitrary integer $j_i=o(y)$ as $y\asymp x\to\infty$. The one-step comparison remains uniform in the common phase $b$. A common addition making all $j_i$ nonnegative and the associated $p_i$ nonnegative as there can still be taken of order $o(y)$. Use precisely its piecewise floors, with input given after a shift by
$$
 n_i=\left\lfloor 2^{-p_i}
          (3^{j_i} A_i(\mathbf u+\mathbf z)+c_i)\right\rfloor ,
              \qquad c_i=3^{j_i}2^{y+b} b_i/X .
$$

All real maximal derivative sizes are bounded above and below by positive constants. The projection density, hyperplane boundary and bounded-wrap estimates are unchanged. The cross-copy bracket therefore works exactly as in LF §2, since $p_*=\max p_i=o(y)$ makes the omitted time harmless, and the individual depth crossings in RP §2.2 are compared at the actual local dates $l-p_i$. In particular no bound $O(\sqrt y)$ is needed on $p_*$ for this comparison. The omitted initial and final centered increments divided by $\sqrt y$ tend to zero by their marginal variances. For nonproportional rows the log-size of the minor is $o(y)$, still enough in the joint parity bound in LF §3.

## 3. Proportional rows

Take $A_i=a A$, $A_j=b_1 A$ for primitive $A$, with $a,b_1$ odd, now allowing opposite signs. At common date $l$ write
$$
                M=3^{Q_i}a,\qquad N=3^{Q_j}b_1,\qquad
             M'=M/\gcd(M,N),\qquad N'=N/\gcd(M,N)
$$
using the charged counts $Q_i=j_i+q_i$ of LF §2. Exchange the rows if necessary to have $|N'|\ge |M'|$. By (1) the coefficients $N',M'$ are unequal. Our cutoff is $R=\varepsilon\sqrt y$ with $\varepsilon>0$ fixed.

First consider dates with $|N'|<2^R$. Write $a=a_03^{e}$, $b_1=b_03^{f}$ stripping the powers of three, and divide $a_0,b_0$ by their common divisor to get $a_1,b_2$. Then $\max(|a_1|,|b_2|)<2^R$ and $|Q_j-Q_i+f-e|\le R$ at every such date. The signed gap here uses a fixed ordering without the exchange of rows. Its expected occupation in that range is $O(\sqrt y(1+R))$ by LF (4) and its proof using $a_1,b_2$.
Indeed the valuation estimate allows either sign and depends on the stripped coefficients and the shifted gap. The drift estimate for the number of visits is independent of the initial gap. The same bound holds with $2R$ in place of $R$, and if a coefficient is too large the indicated region is simply empty.

For the large coefficients we need a refinement of the lattice estimate. By the marginal binomial bounds, outside probability $o(1)$ we have
$$
   |Q_i-Q_j|\le C\left(1+\sum_i(|j_i|+p_i)+\sqrt y\log y\right)=o(y)
$$
through the horizon, and each ordinary slope and intercept is bounded by $y^{10}$. Thus $\log_2(|N'|+|M'|)=o(y)$ under these bounds. Omit an initial deterministic $o(y)$ dates so that $2^{t_i}\ge|N'|$ henceforth on these count ranges for either ordering and $t_i=l-p_i$. At an individual time, only use conditions on the prefix to that date.

Let
$$
              c=M' X_j(l)-N' X_i(l)
$$
for the current integer states. At fixed counts the real linear parts in $\mathbf u+\mathbf z$ cancel, including the common shift. Hence for a real $c_*$ fixed by the counts and the piece,
$$
        c=c_*+M' F_j-N' F_i+O(y^{10}|M'|).
$$
Here $F_h$ are the ordinary intercepts. The rounding error has the stated bound because the ratio of the two real derivative sizes is bounded above and below, giving
$|N'|3^{q_i}2^{-t_i}\ll |M'|3^{q_j}2^{-t_j}$.
Thus $c$ lies in a range of length $O(y^{10}|N'|)$, and prescribing it restricts $F_i$ to width $O(y^{10}|M'/N'|)$.

**Congruence refinement.** Condition on the shifts, fractional parts and low $p_i$ bits of the integer vector. With this fixed, $3^{q_i} n_i$ modulo $|M'|$ is fixed at the indicated count. Indeed the remaining row in $n_i$ is $3^{j_i} a A$, and $M'$ divides $3^{Q_i}a$. The identity
$$
       2^{t_i}c\equiv
         -N'(3^{q_i}n_i+2^{t_i} F_i)\pmod{|M'|}
$$
determines $2^{t_i}F_i$ modulo $|M'|$ since the reduced coefficients are coprime. It therefore has at most
$$
                    O(1+y^{10}2^{t_i}/|N'|)
$$
possible integer values at fixed $c$, not counting any other restrictions. At the fixed count each determines one word of conditional weight $2^{-t_i}$ by the odd row. Hence the probability cost of a prescribed $c$ with these counts and good bounds is at most $O(y^{10}/|N'|)$.

If $|N'|\ge 2^R$, a prescribed residue of $c$ modulo $2^s$ for $s=\lfloor R/4\rfloor$ therefore costs $O(y^{20}2^{-s})$. The state $X_i(l)$ on the next $s$ bits is uniform modulo $2^s$, so the same next-word argument as in LF §3 costs $y^{O(1)}2^{-2s}$ for a prescribed pair of words. Use deterministic blocks of length $s$. On blocks whose initial maximum coefficient is at least $2^R$ this estimate and Hoeffding give the negligible bracket contribution as before. Other blocks stay below $2^{2R}$ since the maximum reduced coefficient grows by at most a factor three per step. Their expected total length is $O(\sqrt y(1+R))$, already estimated. Sending $\varepsilon$ to zero gives the required bracket.

## 4. Conclusion

The remaining proof of LF §4 is unchanged. Indeed the normal limit there uses just the centered counts at the individual dates, and the replacement at first depth $v$ still has a bounded-density one-dimensional marginal on its octave. The larger initial indices pass through the comparison additively, with no error depending on their size. Any fixed number of bounded rescaled increments preserves $j_i=o(y)$, and at the end the angular shifts by the initial indices are unrestricted in the rotation-average estimate. This proves (2).
