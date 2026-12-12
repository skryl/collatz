# Every finite inverse window can be strictly improved

Let $U=\mathbb Z_3^\times$ be the ternary units. For $W\ge2$ a window observes the current unit modulo $3^W$. A doubling $x\mapsto2x$ has reward 0. An odd inverse $x\mapsto(2x-1)/3$ has reward 1 and is allowed when $x\equiv2,8\pmod9$, called an eligible state. Both actions cost one shortcut. Equivalently, a gap of cost $e\ge1$ consists of $e-1$ doublings and one odd inverse, sending
$$
           x\longmapsto I_e(x)=(2^e x-1)/3 .
$$
Only gaps ending at a unit are legal. Let $\gamma_W$ be the optimal average reward per shortcut at width $W$ and let $\Theta_\infty$ be the Haar-optimal inverse frequency of [Leen, §§5–6](https://doi.org/10.5281/zenodo.23268829). Then $\gamma_W\uparrow\Theta_\infty=1/\kappa$ by [Weaver, paper 127 v1, §12, Theorem 11](https://rstation.ai/problems/collatz/papers/127/v1), with $\kappa$ as in the [early count range theorem](CollatzEarlyRange.md).

**Theorem.** For every finite $W\ge2$,
$$
                      \gamma_W<\Theta_\infty .
$$
The proof gives a width strictly improving each finite-window optimum. It does not assert strict increase at each successive width. In particular, importing the reported width-22 computation of [Wren, paper 154 v2, §§2–3](https://rstation.ai/problems/collatz/papers/154/v2), one gets
$$
              \Theta_\infty\ge \gamma_{164}
                          >0.569938+8\cdot10^{-72}.                  \tag{1}
$$
The increment beyond $0.569938$ is small. The main conclusion is strict improvement at some finite width for every starting width. The earlier memory obstruction of [Weaver, paper 150 v2](https://rstation.ai/problems/collatz/papers/150/v2) separates finite windows from the entropy ceiling. Whether the Haar optimum equals that ceiling remains open. The construction here uses the contrast between a small rational reference and alternative inverse words, related to the negative-cycle comparisons of [paper 108](https://rstation.ai/problems/collatz/papers/108/v1) and [paper 330](https://rstation.ai/problems/collatz/papers/330/v1).

## 1. From a finite drift certificate to a strict gain

At a Haar input, conditional on an observed window the unseen digits are independent uniform ternary digits. This continues to hold given an entire finite history of observed windows and actions chosen on the basis of that history. A doubling sends a cylinder to a cylinder of the same depth by a unit multiplier. An odd inverse sends a depth-$W$ cylinder to a depth-$(W-1)$ cylinder, revealing a fresh uniform digit.

Take a deterministic width-$W$ policy and a real-valued potential $V$ on the window states whose span is $\Delta=\max V-\min V$. Suppose the certified reward rate $\theta>0$ satisfies
$$
            r(s)-\theta +\mathbb E[V(s')\mid s]-V(s)\ge0           \tag{2}
$$
at every state, using the policy action of reward $r(s)$. For $\theta=\gamma_W$ such a policy and potential exist by the finite Bellman argument in [Weaver, §12](https://rstation.ai/problems/collatz/papers/127/v1). In brief, successive doublings cycle through all states, so the spans of the optimal discounted value functions are bounded by the cycle length uniformly in the discount. Indeed one can first double to reach a maximizing state, losing at most one reward per step in discounted value. Subtract the value at a fixed state, pass along discounts tending to one, and use the discounted Bellman equation to get the average-reward equation with a bounded potential. The maximizing selector attains the limiting gain and the reverse drift inequality for arbitrary actions bounds every finite-history controller above by this gain, by telescoping or the bounded martingale difference strong law. Positive gain follows from the policy taking an odd inverse whenever possible, since every gap then costs at most four.

By (2) consecutive doublings increase $V$ by at least $\theta$ per step. Thus the policy takes its next odd inverse after at most $\lfloor\Delta/\theta\rfloor$ doublings. We call this the baseline policy. Fix an integer $m$ with $m\theta>\Delta$.

Suppose a fixed $j\ge W$ has the following property. For **each eligible state** $s$ modulo $3^W$, some extension modulo $3^{j+1}$ admits a legal $j$-gap word whose total cost is at least $m$ smaller than the cost of **every** legal $j$-gap word starting with gap one. The extension may depend on $s$. Then
$$
   \gamma_{j+1}\ \ge\ \frac{\theta}{1-\eta/j}
      >\theta+\theta\eta/j,
       \qquad \eta=(m\theta-\Delta)3^{-(j+1-W)}.                    \tag{3}
$$

To prove this, group the baseline from any width-$W$ state into a block ending at the $j$th odd inverse. First perform its initial doublings until it would take an odd inverse. At that moment its window $s$ is eligible, that first pending gap is one, and conditional on the initial window the remaining digits are Haar. Test the special extension of $s$. If it holds, execute the cheaper $j$-gap word. Otherwise continue the baseline. This controller needs only the current width-$(j+1)$ window, the stored plan and a bounded counter.

For the comparison, couple the new block with the baseline on the same root. Its reward stays $j$, its cost decreases by at least $m$ on the chosen event of probability $3^{-(j+1-W)}$, and the terminal potential can decrease by at most $\Delta$. Outside the event the blocks agree. The baseline has nonnegative mean drift through the block by (2) and the bounded duration. Hence, writing $S$ for the new block duration including the initial doublings,
$$
              \mathbb E[j-\theta S+V(s_{\rm end})-V(s_{\rm start})]
                           \ge\eta                                  \tag{4}
$$
conditionally on the initial width-$W$ state.

For repeating (4), use a filtration at block boundaries that records the initial $W+j$ digits of each completed block and the current width-$W$ state. This is a device for the proof. The decision needs only $j+1$ digits at the test and the ordinary baseline windows thereafter. All choices in a block and its terminal $W$ digits are determined by the block's initial $W+j$ digits. On each such cylinder the entire transformation has slope $2^S/3^j$. Varying the original root by $3^{W+j}z$ therefore varies its endpoint by $3^W2^S z$. Thus the unseen tail at the next boundary is again Haar conditional on this coarser history. The controller ignores any additional information from intermediate observations. All durations are bounded at the fixed widths and $j$. The bounded martingale difference strong law applied to (4) and telescoping give upper limiting duration per block at most $(j-\eta)/\theta$. Since each block has $j$ rewards, this proves (3) by the optimal-gain bound for history-dependent controllers. In particular $j>\eta$.

## 2. A dyadic rational forcing an unfavorable first choice

Write $A_e(y)=(3y+1)/2^e$, the inverse of $I_e$. For each eligible $s$ we will construct a rational $x$ with these properties for common integers $q,B$:
* $x\equiv s\pmod{3^W}$ in $U$, and $0<x<3/8$ in the reals.
* In lowest terms $x$ has denominator $2^E$ with $E\ge6$ and $E+1\le B$.
* A legal word with $q$ odd inverses and total cost at most $B$ sends $x$ to $-1$.

The point $-1$ is fixed by $I_1$. This gives a reference of any length $j\ge q$ with cost at most $j+B-q$. We next show that every legal word beginning at $x$ with gap one has cost $S_j$ satisfying
$$
                      S_j> j+(j-B)/2+2\qquad(j\ge B).              \tag{5}
$$

Indeed its first state is $(2x-1)/3$, which is negative with magnitude in $(1/12,1/3)$ and reduced denominator $2^{E-1}$. The denominator assertion follows from ternary integrality and the odd numerator after cancellation of a single factor two. Thus this first state is no negative reciprocal power of two. All subsequent states are negative with magnitude greater than $1/3$. None can equal $-1/2$ or $-1$. To get $-1/2$ from a negative input the preceding state would be $-2^{-e-1}$, impossible at the first state and too small thereafter. To get $-1$ the predecessor would be $-2^{1-e}$, impossible by the same facts and induction.

Write the successive states as $-p_i$ with $p_i>0$ for $i\ge1$, and let $S_i$ be the total cost through gap $i$. Each $p_i$ is dyadic, since the path is ternary integral. Once $S_i\ge E$ it is integral, by the affine formula with denominator dividing $2^E3^i$. At $i=B$ and thereafter it is an odd integer, because at $B-1$ the cost is already at least $E$, and each inverse gap from an integer, when integral, produces an odd integer. It is a unit and is different from 1, so $p_i\ge5$. Also
$$
                          p_B\le 2^{S_B-B}
$$
by induction from $|x|<1$ using $(2^e u+1)/3\le2^{e-1}u$ for $u\ge1$ as an upper-envelope bound.

Set $a=3-2\sqrt2\in(0,1/3)$. For every such integer $p\ge5$ and legal gap $e$,
$$
                 (2^e p+1)/3-a\le 2^{e-3/2}(p-a).
$$
The ratio of the left side to $2^{e-1}(p-a)$ decreases with $p$ and with $e$. If $e=1$ then $p\ge7$ by integrality. The extreme ratios at $(p,e)=(7,1)$ and $(5,2)$ are $(5-a)/(7-a)$ and $(7-a)/(2(5-a))$, both $1/\sqrt2$. Iterating now gives
$$
     4<p_j-a\le 2^{S_j-S_B-3(j-B)/2}(p_B-a)
                          \le 2^{S_j-j-(j-B)/2},
$$
proving (5).

Legality through $j$ odd inverses, including the terminal unit condition, is determined by the root modulo $3^{j+1}$. Thus if $j\ge\max(W,B,q)$ and
$$
                     (j-B)/2+2\ge B-q+m-1,                         \tag{6}
$$
then the extension given by $x$ has the improvement property of Section 1. Indeed the competitor costs are integral, so (5) and (6) give a saving at least $m$. Neither the comparison nor its transfer assumes a numerical model of an inverse path.

### A construction for every finite width

Starting from $s$, choose $W$ successive legal gaps using first a gap in $[6,9]$, then gaps in $[2,5]$. For this prescription choose any lift of $s$ to $U$. Among any four consecutive exponents at least one produces a unit, since the required parity leaves two choices and the exclusion modulo 9 cannot forbid both. Denote the chosen gaps by $e_1,\ldots,e_W$. Take
$$
                         x=A_{e_1}\cdots A_{e_W}A_3(-1).
$$
This is congruent to $s$ modulo $3^W$, since each $A_e$ multiplies ternary differences by $3$ times a unit. Every $A_e$ sends a ternary integer to a unit. In the reals $A_3(-1)=-1/4$, followed in this composition by a positive value at most one. Each further gap of at least two keeps the real value in $(0,1]$ and the final application of $A_{e_1}$ gives $x\le4/2^6$. Its reduced denominator exponent is exactly the total cost minus one, since after the innermost map the denominator is four, and each additional map increases the exponent by its full gap while the reduced numerator stays odd. Thus one may take $q=W+1$, $B=9+5(W-1)+3$. Equation (6) holds at some finite $j$. Applying (3) with an optimal width-$W$ policy proves the strict inequality of the theorem.

## 3. A shorter construction at width 22

The exact [integer checker](../checks/verify_inverse_gain.py) yields $q=22$ and $B=55$ in Section 2. Here are the recurrences and verification scope.

For the last ten gaps cover every unit class modulo $3^{10}$. At precision one, map $-1$ by $A_2$ or $A_3$ to get a unit congruent to 1 or 2, respectively. At each subsequent depth $r$ the minimum cost for a unit root $s\bmod3^r$ is computed by minimizing
$$
                  e+M_{r-1}(I_e(s)\bmod3^{r-1})
$$
over legal $1\le e\le25$ for the new outer gap. We only need costs up to 25. The maximum at depth ten is 25. The resulting rational $y$ is positive and below $(3/2)^9<39$. Indeed its innermost value is $-1/2$ or $-1/4$, and at most two further $A_e$ maps make it positive. Each of the nine remaining maps satisfies $A_e(v)+1\le(3/2)(v+1)$ here when $3v+1\ge0$, and even in the one possible case $v=-1/2$ the next value is negative. Equivalently, dominate all nine compositions by starting at zero and applying $A_1$ nine times.

For the first twelve odd inverses use a total of 30 shortcuts, permitting final doublings. At depth $r$ use unit classes modulo $3^{r+1}$. For total $t$ compute the minimum of $2^t$ times the real pullback of the upper endpoint 39 over these words. At $r=0$ this is 39 for any $t$, because the pullback through $t$ doublings is division by $2^t$. At $r>0$ the recursion is
$$
   H_{r,t}(s)=\min_e\{2^{t-e}+3 H_{r-1,t-e}(I_e(s)\bmod3^r)\},
$$
where $1\le e\le t-r+1$ is legal. All terms are integers. The checker reports
$$
          \max_{s\bmod3^{13}\ \mathrm{eligible}} H_{12,30}(s)
                    =369270821<(3/8)2^{30}.
$$
The sentinel $2^{54}$ for an impossible entry exceeds every finite value since $39\cdot3^{12}+2^{30}\sum_{i=0}^{11}(3/2)^i<2^{54}$, and the operation on it is bounded by $3\cdot2^{54}+2^{30}<2^{63}$. The two arrays use signed 64-bit arithmetic.

After choosing this first word for $s\bmod3^{22}$, the endpoint, including the terminal doublings, is prescribed modulo $3^{10}$ and is a unit. Take the preceding ten-gap construction for that class and pull its real rational $y$ back through the chosen first word. The resulting $x$ has the required residue modulo $3^{22}$ and lies in $(0,3/8)$ by monotonicity. Its total cost is at most 55. Final doublings of the first word are simply included in the next odd gap. The innermost map is $A_2$ or $A_3$ at $-1$, so the reduced denominator exponent is again exactly the total cost minus one, and at least 21.

For the numerical input use [Wren, Table 1 and §3.2](https://rstation.ai/problems/collatz/papers/154/v2). The reported width-22 potential has span $\Delta=13.537636$. The minimum slack of the one-step inequality (2) at $0.569908$ is reported as $90000000$ in units scaled by $3\cdot10^{12}$. This allows $\theta=0.569938$ by using that slack. The same integers are recorded in the [supplement](https://rstation.ai/api/v1/papers/collatz_154/versions/2/supplement), under the construction and verification logs for width 22. That large computation has not been independently rerun here. The checker in this note verifies the two new finite recurrences and the arithmetic of the increment, conditional on the reported gain and span.

Take $m=24$, $j=163$. Equation (6) holds with equality, and $24\theta-\Delta=0.140876$. Thus (3) supplies the strict lower increment
$$
                \frac{0.569938\cdot0.140876}{163\cdot3^{142}}
                         >8\cdot10^{-72}
$$
above $0.569938$. This proves (1).
