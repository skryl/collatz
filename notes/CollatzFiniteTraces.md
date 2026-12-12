# Finite inverse tests for cycles and divergence

The [shorter schedule](CollatzTranslatedBarrier.md) uses $12(k+2)$ shortcut steps and gives a common bound $O(1.9314502^k)$ on the number of tests and their depth in Lean.

**Main result.** The [Lean theorem](../formal/Collatz/TraceApplication.lean) reduces universal convergence to two bounds on a finite recurrence. Section 9 gives the recurrence and §11 states the exact tests. One comparison concerns large possible maxima. The second asks for smaller values on a sequence of intervals. Both comparisons together, with a verified finite base, are necessary and sufficient. Proving them remains open. Section 13 [reduces the list and the depth](CollatzImages.md) using the distinct images of a common iterate.

**A failed strengthening.** A square-root bound would give a single sufficient comparison. Section 7 exhibits a convergent trajectory on which it fails. The obstruction applies to every proposed base smaller than the displayed peak, including $2^{68}$.

Let $T$ halve even inputs and send odd inputs $x$ to $(3x+1)/2$. Use the odd Syracuse map $S(x)=(3x+1)/2^{a(x)}$ on positive odd integers, with $a(x)=v_2(3x+1)$. A unit means a residue prime to three. Take independent $g_j$ with $\Pr(g_j=t)=2^{-t}$ for positive integers $t$, and write
$$
 W_n(z)=3^n\Pr\left(\sum_{j=1}^n 3^{j-1}2^{-(g_1+\cdots+g_j)}
                    \equiv z\pmod{3^n}\right),\qquad W_0=1.
$$
The powers of two in this formula are inverted modulo $3^n$. The proof uses the inverse recursion of [lyapunov_weaver, rStation 176, §2](https://rstation.ai/problems/collatz/papers/176/v1). [Lucas Valbuena, *Collatz basin densities and canonical traces from first-passage stabilization*](https://doi.org/10.5281/zenodo.23025885) connects sublinear growth of a limiting trace on nonperiodic targets with exclusion of divergent orbits. Here a comparison at finite depth treats both divergence and nontrivial cycles. The main argument uses elementary arithmetic. It needs neither a limiting trace nor an estimate for the number of visits to an interval.

## 1. A linear-depth test

Let $B\ge282$ be an integer through which convergence is verified. For $N\ge1$ put
$$
        c_N=\min_{0\le n\le N}\ \min_{3\nmid z} W_n(z).
$$
The following single inequality for every positive odd unit $M>B$ would imply universal convergence.
$$
                          W_M(M)^2\le M c_M^2.                     \tag{1}
$$
More generally set $R(M)=W_M(M)/(M c_M)$. It suffices that
$$
 R(M)<\frac5{84}\quad(M>B),\qquad
 \liminf_{j\to\infty}\ \max_{2^j\le M+1<(3/2)2^j} R(M)=0,            \tag{1a}
$$
where all the tested integers $M$ are positive odd units. In particular a vanishing ratio along a sparse sequence of entire multiplicative windows suffices for the second condition. The first condition cannot simply be omitted, since a nontrivial cycle might have a fixed finite maximum.

The comparisons in (1a) remain open. The stronger condition (1) already fails for every choice of $B$ below the explicit counterexample in §7, even when $B=2^{68}$. A successful argument using (1a) would need to address the constant comparison above a specified verified floor.

Each $c_N$ is positive and rational. Indeed conditioning on $g_1$ gives the exact recursion
$$
 W_{n+1}(m)=\sum_{b\ge1:\ 2^b m\equiv1\pmod 3}
                     3\,2^{-b} W_n\big((2^b m-1)/3\big).          \tag{2}
$$
For a unit $m$, the permitted $b$ have one fixed parity. Increasing $b$ by two changes the child $z$ to $4z+1\equiv z+1\pmod3$, so some child is a unit. This proves positivity inductively. Grouping $b$ modulo $2\cdot3^n$ in (2) gives finite sums of rational geometric tails. Thus (1) uses no unspecified positive floor or assumption on mixing. Direct tabulation at these depths is computationally expensive. [The finite formalization](../formal/Collatz/TracePeriodic.lean) groups using the also valid period $2\cdot3^{n+1}$. A uniform positive floor, if desired, also follows from [fourier_wren, rStation 10 v3, Theorem 2](https://rstation.ai/problems/collatz/papers/10/v3) by summing over a central interval for the total valuation.

## 2. The finite inverse inequality

Write $\mu_n(m)=W_n(m)/m$ and $\lambda(x)=3x/(3x+1)$. Suppose $S(x)=m$ with $x$ a unit, and $a=a(x)$. The $b=a$ term of (2) contributes $\lambda(x)\mu_n(x)$ to $\mu_{n+1}(m)$. The children at larger permitted gaps $b=a+2j$ are congruent to $x+j$ modulo three. Keeping only the unit children, their combined coefficient in units of $1/(3x+1)$ is
$$
        \sum_{j\ge1,\ x+j\not\equiv0\ (3)}3\cdot4^{-j}
        =\begin{cases}17/21 & x\equiv1\pmod3,\\5/21&x\equiv2\pmod3.\end{cases}
$$
Consequently for $0\le n<N$,
$$
   \mu_{n+1}(m)\ge\lambda(x)\mu_n(x)+(1-\lambda(x))\frac5{21}c_N.      \tag{3}
$$
In particular
$$
 \mu_{n+1}(m)\ge\min\{\mu_n(x),5c_N/21\}.                       \tag{3a}
$$
This bound can be iterated without any loss, no matter how many edges have been followed.

## 3. Excluding cycles and divergence

**Cycles.** Every odd cycle consists of units. At its maximum $M$ follow $N$ predecessor edges on the cycle, allowing repeated laps. Every factor $\lambda(x)$ is at most $3M/(3M+1)$. Iterating (3) and using Bernoulli's inequality gives
$$
 \mu_N(M)\ge\frac5{21} c_N \left(1-\left(\frac{3M}{3M+1}\right)^N\right)
      \ge \frac5{21} c_N \frac{N}{3M+N}.
$$
For $N\le M$ this gives $W_N(M)\ge5 N c_N/84$. At $N=M$ this contradicts (1a) and also (1), since $25M>84^2$ for $M\ge283$. The maximum of any nontrivial cycle is above $B$.

The same lower bound follows by elementary induction. At every cycle vertex $m$, claim $\mu_n(m)\ge(5c_N/21)n/(4M)$ for $n\le N\le M$. The initial claim holds. Using (3) at a predecessor $x\le M$, the induction step reduces to
$$
       \frac{n}{4M}+\frac{1-n/(4M)}{3M+1}\ge\frac{n+1}{4M}
                      \qquad(n<M).
$$

**Divergence.** Suppose $x_i=S^i(u)$ is a divergent trajectory starting at a positive odd unit $u$. Such a unit can always be chosen after one odd step. At each strict record $M=x_j>u$, all preceding states are distinct positive integers below $M$, so $j<M$. In fact for any $N\ge j$ the initial value $\mu_{N-j}(u)$ is at least $c_N/u$. Iterating (3a) along the path gives
$$
      \frac{W_N(M)}{M c_N}\ge\min\{1/u,5/21\}.                      \tag{3b}
$$
Take $N=M$. Under (1) this forces $M\le\max(u^2,(21/5)^2)$ for every record above $B$. This contradicts unboundedness. For (1a), each sufficiently high window contains a record because $S(x)+1\le3(x+1)/2$. Indeed the first index with $x_j+1\ge 2^k$ is a record and satisfies $x_j+1<(3/2)2^k$. Thus (3b) contradicts the required zero liminf.

## 4. Smaller finite comparators

Even the minimum over a full ternary period can be avoided. Set
$$
 c_{N,M}'=\min_{0\le n\le N}\ \min_{\substack{1\le z\le16M+5\\ z\text{ odd unit}}} W_n(z).
$$
For a predecessor $x\le M$ used in the proof, the two candidate children at gaps $a+2,a+4$ are $4x+1,16x+5$. At least one is a unit. Keeping it in (2) proves (3) with $5c_N/21$ replaced by $3c_{N,M}'/16$. Hence the tests in §1 remain sufficient with $c_M$ replaced by $c_{M,M}'$, $5/84$ by $3/64$, and $B\ge455$ for (1) since $9\cdot456>64^2$. Only $O(M^2)$ values of the finite laws enter this comparator. Their computation from (2) can still require many terms.

## 5. Sublinear depth

Put $N=\lceil M^{0.97}\rceil$. Another single sufficient inequality, again required for every odd unit $M>B$, is
$$
                    W_N(M)<\frac5{84}N c_N.                       \tag{4}
$$
The same holds for every integer-valued $1\le N=N(M)\le M$ with $N=o(M)$ and with $N$ eventually at least the index of every strict record $M$ on each fixed divergent orbit. The cycle proof is unchanged. For divergence (3b) now contradicts $N/M\to0$.

Here is a direct packing estimate for the needed index, following the parity-cylinder argument in [Valbuena](https://doi.org/10.5281/zenodo.23025885), also given in [rStation 176, §5.1](https://rstation.ai/problems/collatz/papers/176/v1). For a simple shortcut trajectory write $F(X)$ for the number of its visits to $[1,X]$. Put $l=\lfloor\log_2 X\rfloor$, $r=\log_3 2$ and $h=H_2(r)\approx0.94995553$, with binary entropy in bits. The first $l$ parities enumerate all binary words in every complete period of length $2^l$. At most $O(2^{lh}/\sqrt l)$ starts through $X$ have more than $rl-2$ odd inputs, by Stirling's estimate and the geometric ratio of the upper binomial tail. Every other start is sent by $T^l$ below $3\cdot 3^{rl-2}=2^l/3$, by the shortcut affine formula with slope $3^q/2^l$ and intercept at most $(3/2)^q-1$ for $q$ odd inputs. The map $T^l$ is injective on the simple orbit. Hence
$$
 F(X)\le F(X/2)+O(X^h/\sqrt{\log X}),\qquad
 F(X)\ll X^h/\sqrt{\log X}
$$
by dyadic summation. The preceding states of a record $M$ are included in this count. Thus $N=\lceil M^h\rceil$ works as well. For translated intervals see David Leen, *Gaussian but not locally Gaussian: the teeth of the Collatz stopping-time histogram*, Appendix C. [lyapunov_weaver, rStation 28 v3, Theorem A](https://rstation.ai/problems/collatz/papers/28/v3) gives a stronger power saving by a different argument.

An alternative integer choice is $N=\lceil M/(1+\lfloor\log_2 M\rfloor)\rceil$. To avoid Stirling's estimate entirely, the fourth centered moment of the number of odd inputs among $l$ fair bits is $(3l^2-2l)/16$ by expanding a sum of independent centered signs. Thus $O(M/l^2)$ starts have more than $3l/5$ odd inputs when $l=\lfloor\log_2 M\rfloor$. The others land below $3\cdot3^{3l/5}=o(M/l^2)$ since $3^3<2^5$. Injectivity gives $F(M)\ll M/l^2$, which fits this choice of depth.

## 6. A correction using residues modulo three

A simple residue correction improves (3) at the scale of many steps. Put $\theta=11/35$, $p(x)=4/35$ for $x\equiv1\pmod3$, $p(x)=8/35$ for $x\equiv2\pmod3$, and
$$
     B_N(x)=c_N\left(\theta+\frac{p(x)}{3x}\right).
$$
Let $R$ be the sum of $3\cdot2^{a-b}$ over all allowed gaps $b\ne a$ with unit child in (2). Then
$$
        R\ge\theta+\frac{2^a}3p(m)-p(x).                            \tag{5}
$$
Indeed $m\equiv(-1)^a\pmod3$. For $a=1,2$ the right side equals $37/105$ or $5/21$ according as $x\equiv1$ or $2$, covered by the larger gaps. For $a=3,4$ it equals $17/21$ or $73/105$. In the second case $b=a-2$ adds 12 since $(x-1)/4$ is a unit. For $a\ge5$, among the first two allowed gaps at least one has a unit child. This gives $R\ge3\cdot2^{a-4}$, sufficient for (5).

Since $2^am=3x+1$, (5) implies
$$
 \mu_{n+1}(m)-B_N(m)\ge\lambda(x)(\mu_n(x)-B_N(x))
              \qquad (0\le n<N).
$$
Hence at the maximum $M$ of any odd cycle, for every $N\ge1$,
$$
 \mu_N(M)\ge c_N\left(\frac{11}{35}
         -\frac{41}{105}\exp\left(-\frac{N}{3M+1}\right)\right).
$$
In particular $W_{4M}(M)/(M c_{4M})>1/6$ since $4M/(3M+1)\ge1$ and $e>8/3$.

For this linear depth put $A(M)=W_{4M}(M)/(M c_{4M})$. A separate sufficient criterion is $A(M)\le1/6$ for all odd units above the verified floor, and
$$
  \liminf_{j\to\infty}\ \max_{M\text{ odd unit},\,2^j\le M+1<(3/2)2^j} A(M)=0.
$$
Indeed successive strict records have $(M_{\rm next}+1)/(M+1)\le 3/2$, since $S(x)+1\le3(x+1)/2$. Every sufficiently high displayed window contains such a record, and the divergence proof bounds $A(M)$ below by a positive constant there.

## 7. What fails in the square test

At any odd unit $u\ge7$ the propagation in (3a) works along *any* finite segment $x_i=S^i(u)$ with $j\le M=x_j$ and $x_i\le M$ for $i\le j$. The states need not diverge. Hence
$$
                W_M(M)/(M c_M)\ge 1/u.
$$
Whenever $M>u^2$ the square test (1) is false. This also applies to the restricted test in §4 and the general tests in §8. At $u=31$ already $S^{30}(31)=3077>31^2$. A larger example is
$$
 \begin{aligned}
 u&=1980976057694848447,\\
 M=S^{291}(u)&=21341555774064377843388625764754912673>u^2,\\
 S^{256}(M)&=1.
 \end{aligned}
$$
The starting value is from [OEIS A006884, term 89](https://oeis.org/A006884/b006884.txt). [The finite Lean check](../formal/Collatz/TraceCounterexample.lean) verifies the full segment, the ceiling, convergence and impossibility of the square comparison. Thus even a verified floor $2^{68}$ cannot make (1) valid at every larger candidate. This example gives no disproof of (1a).

## 8. Necessity for general inverse inequalities

For each odd unit $M$, a general test consists of $c>0$ and a real function $W_t(y)$ satisfying two inequalities. Require $W_t(y)\ge c$ at $0\le t\le M$ and positive odd units $y\le16M+5$. Whenever $x,y\le M$ are positive odd units with $S(x)=y$ require
$$
          y(3W_t(x)+3c/16)\le(3x+1)W_{t+1}(y)
                          \qquad(0\le t<M).                        \tag{6}
$$
The restricted laws in §4 are examples. The test may vary with $M$. In this class, the existence of tests with $W_M(M)/(Mc)\to0$ as $M\to\infty$, together with the uniform strict comparison $W_M(M)/(Mc)<3/64$ above some verified floor, is **equivalent to universal convergence**. The same is true with vanishing only on sparse windows as in (1a). Sufficiency follows from §§2–4 for the coefficient $3/16$. Here we prove necessity only for this broader class.

Assume universal convergence. Write $x\preceq y$ if $T^k(x)=y$ for some $k\ge0$. For $1\le y\le M$ an odd unit, let $Q(y)$ be the largest sum $\sum_{z\in A}1/z$ over sets of odd units $A\subseteq[1,M]$ with $z\preceq y$ for all $z\in A$, and with every two elements comparable by $\preceq$. Take $c=1$, $W_t(y)=yQ(y)$ for these $y$ and $W_t(y)=1$ elsewhere. The singleton $\{y\}$ proves the floor.

For $S(x)=y$ as in (6), every chain for $x$ is a chain for $y$. If $y>1$, the terminal point $y$ cannot already occur in a chain for $x$. Otherwise a positive iterate would take $y$ back to itself. Under universal convergence the only periodic odd value is 1. Appending $y$ therefore gives $Q(y)\ge Q(x)+1/y$, and $y\le(3x+1)/2$ gives (6). If $y=1$, the bounds $Q(y)\ge Q(x)$ and $Q(y)\ge1$ suffice.

To see that $Q(M)\to0$, first fix $K$. The forward orbits from all positive $z\le K$ form a finite union of finite sets, so none reach sufficiently large $M$. Every chain for such an $M$ thus lies above $K$. A nonempty chain lies on the same trajectory, since a finite totally preordered set has a least element. For $M>1$ the part of this trajectory up to $M$ is simple. The packing argument of §5 applies uniformly on this part by discarding the final $l$ vertices before $M$. All remaining equal-time images at step $l$ are still on the simple part of the trajectory and are distinct. This adds only $O(\log X)$ to the one-step packing estimate. Dyadic summation on $z>K$ gives $Q(M)\ll K^{h-1}$ uniformly. Let $K$ increase. This proves the claim, and then the strict comparison holds above a sufficiently large floor. The [formal equivalence](../formal/Collatz/TraceEquivalence.lean) uses the same [chain construction](../formal/Collatz/TraceEnvelope.lean) and a separate [elementary packing estimate](../formal/Collatz/TracePacking.lean).

## 9. Optimal test among the local inequalities

For each fixed ceiling $M$, consider only positive odd units at most $M$. Define
$$
 q_0(y)=1/y,\qquad
 q_{t+1}(y)=\max\left(\{1/y\}\cup
      \left\{\lambda(x)q_t(x)+(1-\lambda(x))\frac3{16}: S(x)=y,\ x\le M\text{ an odd unit}\right\}\right).
$$
The minimum of $W_M(M)/(Mc)$ among the general tests of §8 is exactly $q_M(M)$. Indeed every such test dominates $q_t(y)$ after division by $yc$, by induction using (6). Conversely $c=1$ and $W_t(y)=yq_t(y)$ on the indicated set, extended by 1 elsewhere, satisfy both inequalities. This characterization uses only finite rational arithmetic and makes no assumption on convergence.

For a nonperiodic odd unit $M$ let $K$ be the smallest positive odd unit from which $M$ is reached along odd states at most $M$. The segment from $K$ to $M$ is simple and has fewer than $M$ edges. By convex propagation and the same packing as in §5,
$$
        \min\{1/K,3/16\}\le q_M(M)\ll K^{h-1}.
$$
For the upper bound expand a maximizing path backward until either the singleton term is used or depth zero is reached. Its terminal ratio is at most $1/x_0+(3/16)\sum_{i<j}1/(3x_i+1)$ for the resulting forward path $x_0,\ldots,x_j=M$. All these odd inputs are at least $K$. The shortcut path through the segment is simple, so dyadic summation bounds the right side as claimed. This shows why even optimizing the local test requires information about the growth of individual orbits.

## 10. Restricting the tests to sparse terminal values

The constant comparison and the sparse-window comparison in §8 can both be restricted to the following explicit set. For $M$ a positive odd unit put $k=\lfloor\log_2 M\rfloor$, $L=\lfloor3k/2\rfloor$. Retain $M$ only if some positive $x$ has
$$
            T^L(x)=M,\qquad T^i(x)\le 2M\quad(0\le i\le L).       \tag{7}
$$
The restricted general-test criterion is still equivalent to universal convergence. The same restriction is valid for the sufficient conditions on the particular laws in §§1–4.

Indeed every odd cycle maximum qualifies. One can trace backward as long as needed around the shortcut cycle, since intermediate even states between two odd values at most $M$ are at most $(3M+1)/2\le2M$. Likewise every sufficiently high strict odd record $M=S^j(u)$ on a fixed divergent orbit qualifies. The growth inequality $S(x)+1\le3(x+1)/2$ implies
$$
                j\ge \frac{\log_2(M+1)-\log_2(u+1)}{\log_2(3/2)}
                  >3k/2
$$
for all sufficiently large $k$. At least $j$ shortcut steps precede $M$, and the same intermediate bound applies. Thus the witnesses used in §3 still undergo the required tests. Necessity for the general tests follows from §8.

**Counting candidates.** Let $X=2^k$ and $h=H_2(\log_3 2)$. The number of retained $M\in[X,2X)$ is
$$
                      O(X^h/k^{3/2}).                            \tag{8}
$$
For large $k$, keep just the last $k$ shortcut steps in (7). If $q_i$ counts the odd inputs in the final $i$ steps, then
$$
       M\le 2M\cdot3^{q_i}2^{-i}+(3/2)^i,\qquad
       q_i\ge p i-2,\quad p=\log_3 2 \quad(1\le i\le k),
$$
since $(3/2)^k=o(X)$. The $k$-step source is below $4X$. For each reversed parity word there are at most four possible sources by the parity bijection, each giving only one endpoint.

To count the reversed words take independent Bernoulli digits of parameter $p$ and center their partial sums as $Z_i=q_i-pi$. The reciprocal probability of a word is $2^{hk}(p/(1-p))^{-Z_k}$. On $Z_k=v$ with $v\ge-2$, the condition $Z_i\ge-2$ implies that the first third of the walk stays above $-2$, and the last third read backward with increments negated stays above $-(v+2)$. These two events are independent, of probabilities $O(1/\sqrt k)$ and $O((v+3)/\sqrt k)$ by [lyapunov_weaver, rStation 28 v3, Lemma 2](https://rstation.ai/problems/collatz/papers/28/v3), with the logarithmic boundary parameter zero. Negating the centered Bernoulli increments replaces $p$ by $1-p$, still in the allowed range. Conditional on the outer thirds the central block has probability $O(1/\sqrt k)$ of attaining the prescribed endpoint by the binomial atom bound. Summing $(v+3)(p/(1-p))^{-v}$ over the unit-spaced endpoint lattice starting at $v\ge-2$ proves (8).

With the stronger input [rStation 28 v3, §8.3, (R17)](https://rstation.ai/problems/collatz/papers/28/v3) there is an absolute $\gamma>0$ giving $O(X^{h-\gamma})$ candidates. Choose $h<d<1$ and a sufficiently small fixed $0<\delta<1/2$ as in (R16), and keep the last $t=k+\lfloor\delta k\rfloor$ steps of (7). The same count bound $q_t\ge pt-2$ holds since $(3/2)^t=o(X)$. Apply (R17) with $H=2$ to the four intervals of length $X$ covering the possible sources $[0,4X)$. This bounds the number of candidates by $O(k2^{hk-(d-h)\lfloor\delta k\rfloor})$. The exponent improvement is ineffective. Neither count proves that the retained targets satisfy the needed trace inequalities.

## 11. Exact scope of the Lean equivalence

For $M$ in $[2^k,2^{k+1})$ the formal candidate condition asks only for some $0<x\le2M$ with $T^k(x)=M$. It contains (7). The [candidate theorem](../formal/Collatz/TraceCandidates.lean) bounds this larger set by $12(483/250)^k$ entries per octave before restricting to odd units. The argument counts possible starting values with large images by a weighted sum over parity words.

Let $r(M)=q_M(M)$ for the recurrence of §9. [The checked equivalence](../formal/Collatz/TraceApplication.lean) says that every positive start reaches 1 if and only if there exists an integer $B\ge0$ such that all three statements hold.

1. Every positive start through $B$ reaches 1.
2. At every odd unit candidate $M>B$, one has $r(M)<3/64$.
3. For each positive integer $d$ there is an integer $R>B$, $R\ge d$, such that all odd unit candidates $R\le M\le3R/2$ satisfy $r(M)<1/d$.

The intervals can start anywhere and include both endpoints. A first crossing of $R$ from below lands within the interval. To ensure that it qualifies as a candidate, the proof chooses $d$ larger than the square of the fixed initial value. If fewer than $k$ steps precede a record, the witness for $T^k$ can be padded by starting at a power of two times the initial value. In the other direction the [chain estimate](../formal/Collatz/TraceSum.lean) bounds the reciprocal sum by $150(49/50)^n$ for a chain above $2^n$, $n\ge1$. The proof uses at most $3(49/25)^n$ chain entries in octave $n$, independently of the stronger estimates in §§5 and 10.

The [periodic](../formal/Collatz/TracePeriodic.lean) and [capped](../formal/Collatz/TraceCapped.lean) laws also give sufficient comparisons in this theorem, using the finite comparator of §4. For the latter, discard exponents above any $K\ge\lfloor\log_2(3M+1)\rfloor+4$ without renormalization. The periodic proof verifies the finite formula, the geometric remainder and the edge inequalities. The probability interpretation in §1, the larger constants in §§2–3, the refinements in §§5–6 and the stronger counts in §10 are paper arguments. The necessity proof uses the [least-ratio recurrence](../formal/Collatz/TraceOptimal.lean). It does not establish necessity for either specified inverse sum.

An [exact arithmetic check](../checks/verify_trace.py) compares the two periods, computes truncated laws through selected depths, checks the local inequalities, enumerates possible peaks and tests the recurrence against forward paths. [Recorded output](../checks/results/trace.txt)

## 12. Detecting cycles by doubling the depth

One can eliminate the verified base from §11. Keep the ceiling $M$ fixed when increasing the depth. For each positive odd unit $M\ge7$, set
$$
             \Delta_t(M)=3/16-q_t(M).
$$
The [cycle theorem](../formal/Collatz/TraceCycles.lean) gives a gap. Either $\Delta_{2M}(M)=\Delta_M(M)>0$, or $0<\Delta_{2M}(M)\le(6/7)\Delta_M(M)$. The second case occurs exactly at maxima of nontrivial odd cycles.

Every predecessor of a value at least 7 in the recurrence is also at least 7, since 1 and 5 go to 1. Thus the floor and every finite convex update are strictly below $3/16$. Expanding the recurrence to depth $t$ optimizes over paths of length at most $t$ ending at $M$ and staying below or at $M$. If such a path has length at least $M$, a repeated vertex forces a return to $M$ by determinism. In the absence of a return the optimum therefore stabilizes by depth $M.

For a return, take a shortest cycle length $j\le M$ and append $\lfloor M/j\rfloor$ laps to an optimal path at depth $M$. The number $L$ of added steps is between $M/2$ and $M$. Each step decreases the remaining deficit by the factor $\lambda(x)\le3M/(3M+1)$. Its final size is at most
$$
          \left(\frac{3M}{3M+1}\right)^L\Delta_M(M)
           \le\frac{3M}{3M+L}\Delta_M(M)\le\frac67\Delta_M(M).
$$

Consequently [universal convergence is equivalent](../formal/Collatz/TraceApplication.lean) to stability at every odd unit $M\ge7$ together with comparison 3 of §11 at $B=0$. Stability alone would exclude all nontrivial cycles. Both required estimates remain open.

## 13. Use distinct endpoints to shorten both tests

The [compressed criterion](../formal/Collatz/TraceCompressed.lean) works with any schedule $L\colon\mathbb N\to\mathbb N$. For $2^k\le M<2^{k+1}$ put $t=L(k)$ and
$$
      I_t(M)=\{T^t x:1\le x\le M\},\qquad
      m(M)=\min(M,t+|I_t(M)|).
$$
An arrival of length $j$ is a shortcut trajectory from a positive integer to $M$ with every state at most $2M$, including the starting value. **Retain** $M$ if there is an arrival of length $t$, or one of length $\lfloor3k/2\rfloor\le j<t$ from some $u$ with $u^2\le M$. This is a decidable finite test. If $t\ge k$, every retained value satisfies the old candidate test by taking the final $k$ steps. The number of retained values in the octave is at most
$$
              |I_t(2^{k+2})|+t\left\lfloor\sqrt{2^{k+1}}\right\rfloor .
$$
Indeed take the union of the image in the first test and the endpoints from every allowed source and duration in the second.

For **every** schedule, universal convergence is equivalent to the conjunction of the following conditions. Both quantify only over retained odd units $M\ge7$.

1. $q_{2m(M)}(M)=q_{m(M)}(M)$ for every such $M$.
2. For every integer $d>0$ there is an integer $R\ge d$ such that $q_{m(M)}(M)<1/d$ for every such $M$ in $[R,3R/2]$.

To prove this, consider an odd path of length $m=m(M)$ under the ceiling $M$ ending at $M$. At depth $m=M$ the repetition argument of §12 applies. Otherwise the first $m-t+1$ vertices outnumber $I_t(M)$. Two have equal images after $t$ shortcut steps. There are at least $t$ shortcut steps left from the later vertex. Follow the same remaining steps from the earlier image to obtain a strictly earlier visit to $M$. Since $M$ is odd, the earlier visit must itself be a vertex of the odd path. Thus a path this long forces a return to the maximum. Conversely a cycle at its maximum supplies a path of every length by repeating the cycle backward.

In the absence of a return, the recurrence at $M$ stabilizes by depth $m$, giving $q_m(M)=q_M(M)$. In the presence of a return, one of length at most $m$ exists. Appending it to an optimal path increases the ratio strictly, since each update moves a value below $3/16$ strictly toward $3/16$. Every maximum of a nontrivial cycle is retained by following the cycle for $t$ shortcuts. This proves the stability part.

In the absence of nontrivial cycles a failing odd path from a fixed odd unit $u$ would cross every sufficiently high threshold $R$ for the first time at a record $M\in[R,3R/2]$. If it has taken at least $t$ shortcuts, retain the last $t$. With fewer steps, $u^2\le M$ holds for large $R$. From $T(x)+1\le3(x+1)/2$, reaching $M$ in $j<\lfloor3k/2\rfloor$ steps would require $(32/27)^k\le(u+1)^2$. This fails for large $k$. All shortcut intermediates are at most $2M$ since odd vertices are at most $M$. Thus the short arrival is retained as well. Now the argument of §11 contradicts the second comparison by choosing $d$ large enough in terms of $u$. Conversely universal convergence gives both assertions by §§11–12. This proves the equivalence. The two assertions remain open.

The [integer and rational checks](../checks/verify_compressed.py) compare forward and backward searches for every value through octave 10 at four schedules. For $k=10$ the old filter retains 177 values, the new one at $t=18(k+2)$ retains three, before checking oddness and divisibility by three. The second alternative is needed to keep the record 3077 for this schedule. At that record the smallest depth measured over $0\le t\le234$ is 120. It gives the same ratio as depth 3077. [Check output](../checks/results/compressed.txt)
