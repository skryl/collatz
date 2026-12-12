# Exact Collatz clocks with a landing constraint

Use the shortcut map $T$ and notation of [the finite deadline
theorem](CollatzDeadline.md), abbreviated FD. Let $H_B$ be the first
time at or below $B$, with value $\infty$ on failure, and
$N_i$ the number of odd inputs through $i$ steps. For a finite
landing write $v=T^{H_B}n$.

**Theorem.** Let $(a,b)\in\mathbb Z^2\setminus\{(0,0)\}$.
For uniform positive integers $n\le X$, integers $X\ge B\ge4$,
$A\subseteq[1,B]\cap\mathbb Z$, any integer-valued function $g$ on
$A$ and any integer $h$,
$$
 \Pr\{H_B<\infty,\ v\in A,\ aH_B+bN_{H_B}+g(v)=h\}
   \ll_{a,b}
   \frac{B^{-\beta}+\delta m^{2-\beta}}{\sqrt{1+\log_2(X/B)}},
                                                                   \tag{1}
$$
where $\beta=.08027$, $\delta=|A|/B$ and
$m=1+\min(\log B,\log(1/\delta))$. All unmarked logs are natural.

The clock can be shortcut time, ordinary time, or the number of odd
departures. The shift may depend arbitrarily on the landing site,
so (1) bounds the mass of one prescribed clock value per site.
Our proof uses an independent random choice of how many initial
parities to expose in each application of FD's digit transfer.
This randomization removes the cost of summing over the remaining
scale. It does not impose any random choices on actual Collatz orbits.

**Corollary.** At every positive target $z$, the first finite visit
$J_z$ under $T$ satisfies
$$
                     \Pr\{J_z<\infty,\ aJ_z+bN_{J_z}=h\}
                            \ll_{a,b}(1+\log X)^{-1/2}.             \tag{2}
$$
The constant is uniform over both $z$ and $h$, including when these
vary with $X$. The same bound holds for first visits under the
ordinary map in ordinary time, and for first visits of odd targets
under the odd-to-odd Syracuse map in odd steps from odd starts.

The argument does not require a local limit theorem for visits to a fixed target.

## 1. Short remaining scales

Write $\alpha=\log_2 3$, $d=1-\alpha/2$ and let $\gamma>\beta$
be the barrier exponent in FD. The empty set is trivial.
Choose a large integer $R$ and a real $D\ge1$ so that $B=D2^R$.
Write
$$
     \Lambda=2^{-\gamma R}+\delta,\qquad
     M=2^{-\beta R}+\delta R^{2-\beta}.
$$
For real $x\ge R$ let $f_x(J;h)$ be the **unnormalized integral**
of the indicator on the left in (1) with
$n=\lfloor D2^x u\rfloor$ over $u\in J$. Here $J$ is a real
interval and the integral uses Lebesgue measure $du$.
We seek the bound
$$
                       f_x([1,2);h)
                          \ll_{a,b}\frac M{\sqrt{1+x-R}} .           \tag{3}
$$

For $R\le x\le4R$ work first at times $H_B\le C R$, with $C$ a
large absolute constant. For a fixed $v$, put $t=H_B$ and $s=N_t$.
Then $B/2<v\le B$ and
$$
           t-\alpha s=x-R+O(1),\qquad at+bs=h-g(v).
$$
The first estimate is FD (5), or follows directly from the
multiplicative correction $1+O(R/B)$ since every state before the
landing exceeds $B$. The determinant $b+\alpha a$ is nonzero by
irrationality of $\alpha$, so only $O_{a,b}(1)$ integer pairs are
possible. Each pair allows an interval of starts of length
$O(R2^{x-R})$, costing $O(R/B)$ in the integral. This includes
time zero. Later times have total cost $O(R^2 2^{-\gamma R})$
by FD (3) with empty landing set and all stages capped. Therefore
(3) holds on this range since $R\delta\ll M/\sqrt R$ and
$R^2 2^{-\gamma R}\ll M/\sqrt R$.

## 2. A comparison with a summable error over exact times

Take $x>4R$, $j=\lfloor x\rfloor$, and $J\subseteq[1/2,3]$.
Choose $l=\lfloor a_0 j/8\rfloor$ and
$k\in[\omega j,2\omega j]\cap\mathbb Z$ where $a_0$ is as in FD §1
and $\omega>0$ sufficiently small that $k\le a_* l$ and $k\le l$.
Here $a_*$ is the digit range constant in FD (6).
For $p\sim\mathrm{Bin}(k,1/2)$ put
$$
                 x_p=x-k+\alpha p,\qquad
                 h_p=h-ak-bp.
$$
For an interval $J$ write $J^+$ for its enlargement by $2^{-j/2}$
at either end. There is a nonnegative error function $E_{j,k}$ on
the integers, independent of $x$ within its bin and of $J$, such that
$$
 \begin{split}
 f_x(J;h)&\le
    \mathbb E[\mathbf1_{\{x_p\le x-dk/2\}} f_{x_p}(J^+;h_p)]
                                  +E_{j,k}(h),\\
        \sum_{h\in\mathbb Z}E_{j,k}(h)&\ll j^{-10}\Lambda .
 \end{split} \tag{4}
$$

To prove this, write $W=D2^{x-k-l}$. Enlarge the input interval
of integers to all rows
$$
           n=2^{k+l}z+r,\qquad 0\le r<2^{k+l},
$$
for which $[z/W,(z+1)/W)$ meets $J$. Give each row mass $1/W$
with uniform $r$, which dominates the original integral. Within
each row expose a uniform low $k$-bit residue $r_0$ with odd count
$p$. The state after $k$ steps is
$$
              3^p(2^l z+i)+b_0,\qquad b_0=T^k r_0,
$$
with $i$ uniform in $[0,2^l)\cap\mathbb Z$.

Use FD (7)–(8) to couple this sample to the one with a fresh
uniform $b_1$ in $[0,3^p)\cap\mathbb Z$ and uniform $i_1$
in $[0,2^l)\cap\mathbb Z$, independent of $b_1$ in that marginal.
For clarity, the coupling depends on $k,l,r_0$ alone.
After $l$ more steps the true state is
$$
                    3^{p+s}z+c,\qquad 0\le c\le4\cdot3^{p+s},
$$
with $s$ its odd count since step $k$. Couple the joint laws of
$s$ and $c\bmod3^{p+s}$ to their counterparts in the fresh sample
by maximal coupling and conditional sampling of the indices.
The discrepancy is $O(j^{-12})$ by FD (6) summed over $p$ digit
positions. Charge also the event $x_p>x-dk/2$ at cost $O(e^{-c'j})$
by the binomial tail. The total charged probability over residue
data is $O(j^{-12})$, the same for every $z$.

On a match the state and odd count agree exactly after translating
$z$ on the fresh side by a fixed integer of absolute value at most
four. Neither trajectory reaches $B$ before comparison, since
$x-k-l>3R$ and starts are in rows near $J$. For fixed coupled
residue data the row translation is injective. All translated row
intervals are contained in $J^+$ because $5/W<2^{-j/2}$.
After summing the matched data, the mass allocated to a particular
$(i_1,b_1)$ in each translated row, conditional on $r_0$, is at most
$1/(W2^l3^p)$ by the fresh marginal. This is the weight in the
integral at $x_p$, since $D2^{x_p}=W2^l3^p$. Thus the matched
contribution gives the first term of (4). There is no additive
boundary error.

For each charged datum the true remaining sample is the displayed
progression in $z$, with residual clock $h-a(k+l)-b(p+s)$.
Replace $W$ by $W_0=D2^{j-k-l}\le W$ for the weight and enlarge the
row set to all cells meeting the original range as $x$ runs from
$j$ to $j+1$. A common majorant is the unnormalized integral for
$z=\lfloor W_0 u\rfloor$ on $1/4\le u<8$, since $W<2W_0$ and
$1/2\le\inf J\le\sup J\le3$. All the original cells, including
their endpoints up to null sets, are included in full.
Sum the resulting integral over all $h$. It counts only the event of
finite first landing in $A$ from that progression.
Split its $u$ range into the five octaves with lower endpoints
$2^e$, $-2\le e\le2$. These are FD §1 samples with
$\theta=1$, the same $D,R$, and index scales $j-k-l+e\ge2R$.
The stride exponent $p+s\le k+l$ is in the FD range by construction.
FD (3) with slack tending to infinity bounds the total by
$O(j^2\Lambda)$. Averaging these common majorants with the
charged residue weights gives $E_{j,k}$ and proves (4).

Similarly when the iteration ends at $3R\le x\le4R$, there is a
majorant independent of $x$ in each bin and $J\subseteq[1/2,3]$,
$$
             f_x(J;h)\le L_j(h),\qquad
             \sum_{h\in\mathbb Z} L_j(h)\ll M .                      \tag{5}
$$
Indeed enlarge to $1/2\le u<8$ at scale $j$ by the change of
variable $u\mapsto2^{x-j}u$. Apply the ordinary-sample estimate
at the end of FD §4 before passing to integer prefixes, with
time slack tending to infinity.

## 3. Randomizing the exposed lengths

Average (4) uniformly over admissible $k$, denoting the average
error by $E_j$. Iterate its first term. This can be represented
by a stream of independent fair bits with cumulative sums $P_K$,
$P_0=0$. Initially $K=0$. At a visited node the remaining scale
and clock are
$$
          y=x-K+\alpha P_K,\qquad t=h-aK-bP_K .
$$
When $y>4R$ draw $k$ uniformly for bin $\lfloor y\rfloor$,
independently of all unexposed bits. Move to $K+k$ only if the
scale decreases by at least $dk/2$. Otherwise end this branch
without any further charge. Stop at $y\le4R$ with terminal cost
(5). At every nonterminal node add the error $E_{\lfloor y\rfloor}(t)$
regardless of the next draw.

All retained steps decrease the current scale by at least a fixed
proportion and at most $2\omega y$. Hence every new scale is
above $3R$, the iteration is finite and accumulated enlargements
of $[1,2)$ stay in $[1/2,3]$ for sufficiently large $R$.
Thus the sum of expected charges indeed bounds $f_x([1,2);h)$.

For a fixed bin $j$ and positive integer $K$, condition on the
entire bit stream. Reaching that index $K$ in bin $j$ requires
a preceding node with scale in
$$
                [j,(j+1)/(1-2\omega)] .
$$
Along every branch there are only $O_\omega(1)$ such nodes by
geometric decrease. At each one, conditional on past length draws,
the probability of choosing the one required length to reach $K$
is $O_\omega(1/j)$. Summing shows that the conditional probability
of the visit is $O_\omega(1/j)$. This estimate needs no assumption
about the conditioned bit stream.


On the other hand, at a positive visit $K\ge\omega\lfloor x\rfloor$,
so the unconditioned point probabilities for $P_K$ are
$O(1/\sqrt x)$ by the central binomial estimate. Thus the probability
of a visit at a prescribed positive $K$, with $P_K=p$ and in bin $j$,
is $O(1/(j\sqrt x))$. For fixed $j$ and remaining clock $t$,
the constraints
$$
             x-K+\alpha p\in[j,j+1),\qquad aK+bp=h-t
$$
allow only $O_{a,b}(1)$ integer pairs $(K,p)$, again by the nonzero
determinant. Now sum (4) and (5) over the remaining clock. The
positive-index charges in expectation cost at most
$$
   \ll_{a,b}\frac1{\sqrt x}
     \left(\Lambda\sum_{j\ge4R} j^{-11}
                +M\sum_{3R\le j\le4R}j^{-1}\right)
     \ll_{a,b} \frac M{\sqrt x}.
$$
The cost at index zero is $O(x^{-10}\Lambda)$, proving (3).

## 4. Integer prefixes and first visits

For $L=\log_2(X/B)$ use full octaves $[B2^i,B2^{i+1})$,
$0\le i\le\lfloor L\rfloor$, at $x=R+i$. The cost of each in the
prefix probability is bounded by (3) times $2^{i-L}$. Summing
separately over $i<L/2$ and $i\ge L/2$ gives $O_{a,b}(M/\sqrt{1+L})$.
Smaller starts cost at most $\delta 2^{-L}$. For $B\ge2^{R_0}$ choose
$$
 R=\max\left(R_0,
      \left\lfloor\min(\log_2 B,\beta^{-1}\log_2(1/\delta))\right\rfloor
       \right),
$$
where $R_0$ is a sufficiently large absolute integer. This gives
$R\ll m$ and $2^{-\beta R}\ll B^{-\beta}+\delta$, proving (1).
For smaller $B$ and $X\ge2^{R_0}$ first land at threshold $2^{R_0}$
and retain just those sites $w$ leading to a finite first landing
$v\in A$ at threshold $B$. Use the shift
$g(v)+aH_B(w)+bN_{H_B(w)}(w)$. The result follows since
$B^{-\beta}\ge2^{-\beta R_0}$ and the numerator at the fixed larger
threshold is bounded. For bounded $X$ enlarge the implied constant.

For (2), let $B=\lceil(\log X)^C\rceil$ with fixed $C>1/\beta$
and take $X$ sufficiently large. Failure ever to land costs
$O(B^{-\beta})$ by FD (2). On finite landings and $J_z\ge H_B$
retain sites $v$ eventually visiting $z$ and use the shift
$aJ_z(v)+bN_{J_z(v)}(v)$. For $J_z<H_B<\infty$, the deterministic
tail from $z$ has finite landing time at threshold $B$. Therefore
use the constant shift $-aH_B(z)-bN_{H_B(z)}(z)$ over all sites.
Both terms are bounded by (1), since $\delta m^{2-\beta}\ll1$.

An ordinary first visit to $z$ either occurs at a shortcut endpoint,
with ordinary clock $J_z+N_{J_z}$, or is an intermediate odd jump
$3w+1=z$. In the second case the first shortcut visit to the odd
$w$ has ordinary clock one less than the given clock. An earlier
visit to $w$ would give an earlier visit to $z$. Apply (2) to
each possibility. For odd starts and odd targets the Syracuse
first-visit clock equals $N_{J_z}$, and conditioning on odd starts
costs at most a factor two. This finishes the corollary.
