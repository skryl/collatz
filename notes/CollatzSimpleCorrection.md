# Explicit bounds for simple-path corrections

Use shortcut Collatz $T$ and **natural logarithms** throughout. Let $u_0,\ldots,u_{n-1}$ be a segment of distinct positive states with $u_{i+1}=Tu_i$ and $u_i\ge2^K$ throughout. The next state, if used, need not be distinct or above the threshold. Put
$$
 R=\sum_{\substack{i<n\\u_i\ {\rm odd}}}\log(1+1/(3u_i)).
$$
Then the following bounds hold without any verification of Collatz convergence.
$$
\begin{array}{c|rrrrrrrr}
 K&16&32&36&44&60&66&68&71\\ \hline
 R<&.934&.447&.376&.267&.139&.109&.101&.0891
\end{array}
$$
The same bounds hold for infinite simple paths by monotone convergence. In particular at $K=44$ this is below $\log(4/3)$ and at $K=66$ below $\log(9/8)$. The [checker](../checks/verify_inverse_correction.py) uses only integer and rational arithmetic.

## 1. A variable horizon on one orbit

Let $S$ be the sum of $1/u_i$ over the odd inputs and $A$ the corresponding sum over all inputs. Write $M=2^K$. Then
$$
 A\le(4/3+2/(9M))S+2/M.                                      \tag{1}
$$
Indeed the successive increments $1/u_{i+1}-1/u_i$ equal $1/u_i$ at even inputs and $-(u_i+1)/(3u_i+1)\cdot 1/u_i$ at odd inputs. The coefficient at odd inputs is at most $1/3+2/(9M)$. The full sum of increments is at most $1/u_n\le 2/M$.

For an odd input $u_i$ choose the unique $r_i$ with
$$
       15\cdot 2^{r_i}\le u_i<30\cdot 2^{r_i}.
$$
Then $r_i\ge K-4$. The same definition for all inputs makes $i+r_i$ nondecreasing, since a step at worst halves the state. It increases strictly from any odd input. Thus the indices $i+r_i$ from odd inputs are distinct, including across all these octaves together.

Omit odd inputs divisible by three and odd inputs with $i+r_i\ge n$. Only the first odd input can be divisible by three, since each subsequent one is reached by an odd departure followed by halvings. For the second condition $1/u_i\le\min(M^{-1},2^{-(n-i)})$. Hence the sum omitted from $S$ is at most $(K+2)/M$.

Let $p_i$ count odd steps in the next $r_i$ steps, including the step at $i$, on a retained input. With $R_i$ the correction over these steps,
$$
 \frac{2^{r_i}}{3^{p_i}u_i}=\frac{\exp(R_i)}{u_{i+r_i}},
 \qquad 0\le R_i\le E=\frac{K+1}{3M}.
$$
Indeed $u_{i+j}\ge 2^{r_i-j}$ and $u_{i+j}\ge M$, so sum the minimum of the reciprocal bounds. Since $\exp(E)\le1/(1-E)$, injectivity gives
$$
 S\le (K+2)/M+\frac{A}{4(1-E)}
     +\sum_{\rm retained}\frac{(1-2^{r_i-2}3^{-p_i})_+}{u_i}.     \tag{2}
$$

## 2. A finite rational bound

For each $r$ split the corresponding octave into the five intervals
$$
 [3j\,2^r,3(j+1)2^r),\quad 5\le j\le9.
$$
Any given length-$r$ parity word specifies one class modulo $2^r$, by lifting one bit at a time. The two lifts produce states of opposite parity at time $r$ because their values differ by $3^p$ if the word contains $p$ odd departures. Each of the five intervals has exactly two representatives prime to three of this class. The segment is simple, so its last sum in (2) is bounded by
$$
 \left(\sum_{j=5}^9\frac{2}{3j}\right)
   \sum_{r\ge K-4} 2^{-r}\sum_{p=1}^r
   \binom{r-1}{p-1}(1-2^{r-2}3^{-p})_+.                           \tag{3}
$$
The binomial coefficient accounts for the initial odd bit. At $r\ge600$ use $(1-2^{r-2}3^{-p})_+\le2\sqrt{3^p/2^r}$. The row including $2^{-r}$ is then at most
$$
 2\left(\frac{1+\sqrt3}{2\sqrt2}\right)^{r-1}
       <2(.966)^{r-1}.
$$
The checker sums (3), substitutes (1) in (2), solves for $S$ and uses $R\le S/3$. This proves the table.

A direct application concerns two starts $u,v$ observed at times $t,t+l$ with identical endpoints and odd counts differing by $r$, in that order. The exact multiplier identity forces
$$
                 l\log2-r\log3=\log(v/u)+R_{t+l}(v)-R_t(u).
$$
If both preceding segments are simple and stay above $2^{44}$, and $|\log(v/u)|\le .02$, the shift $(l,r)=(2,1)$ is impossible. The shift $(3,2)$ is likewise impossible at cutoff $2^{66}$ with $|\log(v/u)|\le .008$. These are pointwise statements, including at arbitrarily late times on divergent paths staying above the cutoff. They do not apply to paths making repeated laps on a possible additional cycle.

## 3. A universal bound before the first hit of 1

**Theorem.** For every simple shortcut segment with no departure from 1,
$$
                         R<.996<\log3 .                            \tag{4}
$$
In particular the bound applies to all prefixes ending at transient states. In fact the same bound holds up to **every** first visit. If there is a prior departure from 1 the first visit must be to 2, and the start must already be 1, since the only predecessor of 1 is 2. In that case the single correction is $\log(4/3)$.

Indeed, stop the initial part of the segment just before its first input below $2^{20}$. The checker gives $R<.769354$ on that initial part by §§1–2. It verifies for each $1\le u<2^{20}$ that the first visit to 1 has elapsed time $t$ and odd count $a$ satisfying
$$
               2^t < 1.2532\cdot 3^a u.
$$
The check proceeds in increasing order, following $u$ to the first smaller value and using the values already established there. It uses the empty visit at 1 for the base case. Thus any allowed continuation from that small input has correction less than $.226$, since $1.2532<1+.226+.226^2/2+.226^3/6$. This proves (4). No external convergence computation is needed.

**Predicting the count.** For $1\le n\le N$ write $y=T^k n$ with $y$ transient. Put $a=Q_k(n)$ for the number of odd inputs so far. Then
$$
              3^a n\le 2^k y<3^{a+1}n .
$$
In particular with $d_y=\lfloor\log_3(2^k y/N)\rfloor$ and any positive integer $p$, on $3^p n>N$ one has
$$
                   a\in[d_y,d_y+p]\cap\mathbb Z_{\ge0}.             \tag{5}
$$
The guessed interval has at most $p+1$ entries. This sharpens the list size in the [formal comparison](../formal/Collatz/PhasePredLower.lean) on paper. The same estimates hold for a first visit to any target.

**Ordering the clocks.** Suppose $u,v$ reach the same target at their first shortcut times $i,j$, with odd counts $a,b$. Then
$$
             3^{a-b}=2^{i-j}(v/u)\exp(R_j(v)-R_i(u)).
$$
If $\max(u/v,v/u)\le11/5$ and $i<j$ then $a\le b$, since $(11/10)e<3$. Hence $i+a<j+b$. If $i=j$ the two counts can differ by at most one. On the narrower range $\max(u/v,v/u)\le11/10$, equal times even imply equal counts. Thus for an odd target the first ordinary and shortcut visits have the same weak ordering including all ties in that narrower range. Indeed the ordinary times are $i+a,j+b$ because an odd target is never skipped. These order claims also apply to any two simple shortcut prefixes ending at the same transient point, with $i+a,j+b$ interpreted as the corresponding expanded times.

## 4. One possible count for an entire octave outside the main component

The following stronger statements use a [second independent range check](../checks/verify_inverse_descent.cpp). The argument through (5) does not require it.

* Every simple segment without a departure from 1 satisfies $R<.624$.
* On every segment of distinct inputs on a trajectory avoiding 1 forever, $R<.392<\log(3/2)$.
* Consequently for $X\le n\le2X$ on such a trajectory and any transient observed endpoint $y=T^k n$, one has the **exact count**
$$
                  Q_k(n)=\left\lfloor\log_3(2^k y/X)\right\rfloor.  \tag{6}
$$
  Indeed $1\le (n/X)e^R<3$. The same holds for first visits on these trajectories. In particular synchronized meetings of two such octave starts at a transient point must have identical odd counts.

Here are details of the computation. Put $M=2^{20}$. The second check proves that each $M\le u<M+2^{35}$ reaches a state at most $(15/16)u$ within $1024$ shortcut steps. It follows by induction and §3 that every positive start below $M+2^{35}$ reaches 1, in particular every positive start below $2^{35}$. Thus a simple segment in a trajectory avoiding 1 stays above this cutoff. Apply (1)–(3) with $K=35$, giving $R<.391837$.

For a general segment, use that bound up to the first input below $2^{35}$. From there, whenever the current initial value $u$ is at least $M$, stop at the first such decrease or earlier at the end of the segment. This part contributes at most $1024\cdot16/(45u)$ since each input before the stop exceeds $(15/16)u$. These starting values decrease geometrically so their reciprocal sum is at most $16/M$. Below $M$ use the $.226$ bound of §3 for the whole remaining segment. Hence
$$
                    R<.391837+\frac{1024\cdot16^2}{45M}+.226
                       <.624 .
$$

The range check splits classes $u+2^i j$, $0\le j<2^{35-i}$, with initial $u=M,i=0$. At depth $i$ the states have the form $z+a j$, where $a$ is three raised to the common odd count. Once $16z\le15u$ and $16a\le15\cdot2^i$ the class is verified. Otherwise split by parity of $j$, taking one step on each subclass. At depth $35$ there is a single remaining start per class. For these the checker follows the trajectory in blocks of twelve steps by the same affine formula using all $4096$ residues. It then finishes by single steps for large states or to stay within the step budget. It visits $704\,950\,993$ classes, of which $282\,114\,073$ require the final follow-up. The largest checked step count is $563$.

All computations use unsigned 64-bit integers. In the class tree, $u<2^{36}$, $a\le3^{35}$ and $z\le(3/2)^i(u+1)$, so the intermediate values including the factors $16$ fit. In the twelve-step table $a\le3^{12}$ and $z<3^{12}$ by the same bound for starts below $2^{12}$. With the block input below $2^{56}$, the output is below $2^{56}(3/2)^{12}<2^{64}$. For single steps the checker writes the state as two limbs in base $2^{60}$, checking the high limb before each step and using the low-limb comparison only if the high limb is zero. Tripling and the carry then fit throughout. This finishes the elementary verification.
