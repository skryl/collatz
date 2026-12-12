# The cost of testing a longer list of powers

[Plan 035](../plans/035-sparse-lists-and-the-cost-of-coverage.md) · [The original list](CollatzPowerTest.md) · [Inverse error](CollatzInverseError.md) · [Quadratic bound](CollatzQuadratic.md)

The results in §§1–4 have Lean proofs. Section 5 distinguishes the stronger paper inputs. A successful start is a positive integer whose ordinary Collatz orbit visits 1, with step zero allowed. The shortcut map $T$ combines an odd step with the following division by two. For $j\ge0$ put
$$
        \alpha=\log_2 3,\qquad p_j=\lfloor\alpha j\rfloor,\qquad
        Y_j(b)=\left\lfloor4b\,3^j/2^{p_j}\right\rfloor .
$$
Use $u_j(b)=Y_j(b)+2$ if this is a unit modulo three, otherwise $u_j(b)=Y_j(b)+3$. For $1\le b\le2^L$ try $u_j(b)$ for $0\le j\le J$. Let $F(L,J,k)$ count anchors $b$ for which none has reached 1 through ordinary step $k$.

## 1. Exact arithmetic cost

Use the [uniform inverse budget](../formal/Collatz/ForcedTable.lean) $r_j$. It is the least $m$ for which every positive unit $y$ has a positive unit preimage $x$ at time $m$ with exactly $j$ odd departures and
$$
                    0\le 2^m y-3^j x<2^m.
$$
For the full list define the common excess
$$
                       E(J)=\max_{0\le j\le J}(r_j-p_j).
$$
The zero term is zero. [PowerCost](../formal/Collatz/PowerCost.lean) proves that $E(J)\le w$ holds exactly when for each $j\le J$ one can choose a time $t$ at which every sufficiently large unit $y$ admits a unit preimage with that count and numerator less than $2^{w+p_j}$. The choice $t=w+p_j$ works when the test passes. The observation time may depend on $j$ and the cutoff for targets may depend on $j,t$. This is optimality for the uniform numerator condition. A test restricted to a few particular targets could cost less.

Write $\kappa>1$ for the solution of $\kappa\log\kappa-(\kappa-1)\log(\kappa-1)=\log 3$. The [inverse cost limit](CollatzInverseError.md) and $p_j\le\alpha j<p_j+1$ give
$$
           \frac{E(J)}J>\kappa-\alpha\quad(J\ge1),\qquad
           \lim_{J\to\infty}\frac{E(J)}J=\kappa-\alpha,
           \qquad 0.05683161<\kappa-\alpha<0.05683163 .             \tag{1}
$$
For the strict inequality use $r_J\ge w_J>\kappa J$ with $w_J$ the worst minimum time. For the upper limit any line of slope above $\kappa-\alpha$ dominates $r_j-p_j$ for all sufficiently large $j$. An additive constant handles the remaining finite set. The earlier explicit allowance $4J$ can therefore be reduced by a factor tending to about 70.38.

## 2. Nearby choices and the transfer

Take $H=2^u$ for a nonnegative integer $u$. At each $b$, allow **every** unit $y$ for which at least one $0\le j\le J$ satisfies
$$
              4\cdot3^j bH+2^{p_j}\ \le\ 2^{p_j}y\
                          \le\ 4\cdot3^j(bH+H).                     \tag{2}
$$
With $H=1$ this includes the prescribed $u_j(b)$. The [band scanner](../formal/Collatz/PowerBand.lean) tests the integers from $Y_j(bH)+1$ through $Y_j(bH)+8H$ and retains exactly (2). Thus even before duplicate removal, at most $8H(J+1)$ candidates are needed. One may select any sublist at each anchor, including different selections for different anchors.

Put $w=E(J)$, $D=4H\,2^w$. Every such $y$ has a unit preimage in the **same** interval $(bD,(b+1)D]$. Indeed multiplying (2) by $2^w$ gives the necessary lower margin for the [inverse numerator](../formal/Collatz/ForcedInterior.lean) and the correct upper endpoint. If the width-$2D$ window at anchor $n$ misses forever, it contains the full interval for $b=1+\lfloor(n-1)/D\rfloor$. Consequently no selected $y$ there ever reaches 1. Each $b$ has at most $D$ such anchors.

With $M=2^L$, $X=MD$ and $F$ the number of missed anchors in the list experiment through any finite deadline $k$, the [aligned count](../formal/Collatz/PowerTransfer.lean) thus gives
$$
                      M_X(2D)\le F/M.                              \tag{3}
$$
Here $M_X$ denotes the unlimited-time missed fraction for consecutive starts. This is a lower bound on the missed fraction in the list experiment.

## 3. Keeping track of the exponent

The [dyadic theorem](../formal/Collatz/QuadraticCoverage.lean) supplies positive integers $Q,R$. Under failure there are $d>0$ and a sample cutoff such that all widths $2^W$ satisfying $QW\le\lfloor\log_2 X\rfloor$ have
$$
       M_X(2^W)\ge d^{-1}2^{-R(1+\lfloor W^2/\lfloor\log_2 X\rfloor\rfloor)}.
$$
The [list version](../formal/Collatz/PowerPenalty.lean) retains $Q,R$. For $W=E(J)+u+3$, $QW\le L$ and all sufficiently large $L$, (3) implies
$$
                 \frac F{2^L}\ge d^{-1}2^{-R(1+\lfloor W^2/L\rfloor)}.
                                                                    \tag{4}
$$
The same bound works simultaneously for all choices of sublists and all finite deadlines.

Set $L=m^3$. Suppose $W/m^2\to a$. For every real $b>Ra^2$ the [scale estimate](../formal/Collatz/PowerScale.lean) rules out
$$
                       2^p F < 2^{m^3},\qquad p\ge bm                \tag{5}
$$
for all large $m$ under failure. Indeed $QW\le m^3$ eventually and
$$
             \frac{d+R}{m}+R\left(\frac{W}{m^2}\right)^2\to Ra^2.
$$
Conversely under universal convergence any nonempty selection at every anchor permits a common finite deadline with $F=0$. This direction uses only finiteness.

## 4. Integer statements

The [full-list theorem](../formal/Collatz/PowerCubic.lean) gives the equivalence
$$
 \boxed{\displaystyle
  \text{Collatz}\quad\Longleftrightarrow\quad
   \forall a\ge1\ \exists m\ge a,\ k\ge0,\qquad
              2^{am} F(m^3,m^2,k)<2^{m^3}.}                       \tag{6}
$$
All quantified variables on the right are integers. The same holds for any predetermined nonempty sublists of the indices. With a specified $R$ from (4), (1) shows that even $p=1+\lfloor0.00322984 Rm\rfloor$ works in (5), since $(\kappa-\alpha)^2<0.00322984$. For this choice of $p$ the comparison is required for arbitrarily large $m$.

For the fixed multiplier $2^m$, [PowerCutoff](../formal/Collatz/PowerCutoff.lean) proves
$$
 \boxed{\displaystyle
   \text{Collatz}\quad\Longleftrightarrow\quad
   \forall N\ \exists m\ge N,\ k\ge0,\qquad
   2^m F(m^3,\lfloor m^2/D_0\rfloor,k)<2^{m^3}}                    \tag{7}
$$
for all sufficiently large fixed integers $D_0$. In fact any $D_0>0$ with $D_0^2>0.00322984 R$ suffices. Thus one can keep a positive fraction of the indices at a fixed coefficient. Without using any unknown constant, one can take **any** cutoff $J(m)=o(m^2)$ in place of $\lfloor m^2/D_0\rfloor$. The fixed coefficient then works even with bands of log-width $u=o(m^2)$, for any nonempty admissible selection at each anchor.

## 5. Remaining gap

For the full cutoff $J=m^2$, a value $R\le309$ in (4) would give the multiplier $2^m$ in Lean. No such value is asserted by the current formal argument. The [paper reduction](CollatzCoverageRate.md) achieves that multiplier by a separate argument using several surviving classes. Conversely the [logarithmic list estimate](CollatzLogProbes.md) gives a negative power of $m$ on the upper side, using only $O(\log m)$ probes. The comparison below $2^{-m}$ for arbitrarily large $m$ remains open.

## 6. Finite examples

The [integer check](../checks/verify_power_cubic.cpp) finds the first common ordinary deadline passing (6) at fixed $m,a$. The strict cutoff is $2^{m^3-am}$. Both neighboring counts are shown so that the strict inequality can be checked directly.

| $m$ | $a$ | First $k$ | Misses at $k-1$ | Misses at $k$ | Strict cutoff |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 6 | 1 | 0 | 1 |
| 2 | 1 | 31 | 73 | 61 | 64 |
| 2 | 2 | 53 | 16 | 14 | 16 |
| 3 | 1 | 187 | 17,138,564 | 16,269,854 | 16,777,216 |
| 3 | 2 | 244 | 2,163,337 | 2,013,558 | 2,097,152 |
| 3 | 3 | 293 | 277,531 | 252,914 | 262,144 |

The computation tries all probes at every anchor. Below $2^{23}$ it tabulates first arrivals by ordinary steps down to a smaller input. Above that threshold it uses blocks of twelve shortcut steps with the odd steps counted twice. No such block can pass through 1 because each shortcut step leaves at least half the previous value. A sample of the arrivals is checked again by individual ordinary steps.

At $m=3$ it takes 608 ordinary steps to remove the last miss. See the [full output](../checks/results/power_cubic.txt). These finite observations give no bound for growing $m$.

The [later paper estimate](CollatzShorter.md) beats every fixed negative power of $m$ using only the first $O(m^{3/2}(\log m)^{20})$ indices. This still leaves the upper estimate in §5 open.
