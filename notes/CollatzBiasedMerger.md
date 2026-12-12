# Faster Collatz mergers by stationary biased motion

[Directed merger](CollatzDirectedMerger.md) (DM) · [Early merger](CollatzFusionProbability.md) (EM) · [Early range](CollatzEarlyRange.md) (ER) · [Critical law](CollatzCriticalLaw.md) (CL) · [Leen, *Exact rates in Collatz synchronization*](https://doi.org/10.5281/zenodo.23268751) (L)

Let $T(n)=n/2$ for even $n$, $T(n)=(3n+1)/2$ for odd $n$. Use a uniform anchor modulo $2^N$ and $D$ consecutive starts from this anchor. Balanced merger means that their values and odd counts agree, hence the identity persists even on lifting the anchor to any positive representative. Let $T_D$ be its first time and $q$ the anchor's odd count at time $N$. Use natural logarithms unless marked.

**Theorem 1.** For all sufficiently large $D$, at each specified $N=\lceil C\log D\rceil$,
$$
       \Pr\{T_D\le N,\ q\le F\log D\}\ge D^{-E}                   \tag{1}
$$
for the following triples $(C,F,E)$.

| $C$ | $F$ | $E$ |
|---:|---:|---:|
|55.73|28.935|2.427|
|57.27|28.444|3.149|
|58.14|30.325|1.932|

In particular the shortest possible balanced merger takes at most $\lceil55.73\log D\rceil$ steps and, for every large $m$, some run of $\lfloor\exp(m/28.444)\rfloor$ consecutive starts merges with exactly $m$ odd inputs each. Each line improves $62,33,3.66$ in DM. For the exact count assertion, on a successful prefix the endpoint varies affinely with **odd** slope in the fresh suffix, so any remaining number of odd inputs can be prescribed.

Our two controls bias the move direction and also bias the parities during holds, when the extremes' parities agree. We extend L's stationary rigidity to these biases. Then a finite calculation bounds the possible growth of every third path, including those whose slopes are initially unrelated to the extremes. To use a qualitative stationary law we set the length of a fair pause according to the observed affine offsets.

Here is a more general curve of bounds. Put
$$
 \alpha=\log_2 3,\quad d=1-\alpha/2,\quad
 C_0=\frac{\kappa}{(\kappa-\alpha)\log2},\quad
 g=\frac{d}{(\kappa-\alpha)\log2},\quad B=(g-1/\log2)/2,
$$
where $\kappa>1$ solves $\kappa\log\kappa-(\kappa-1)\log(\kappa-1)=\log3$. Thus $C_0=41.67764765\ldots$, $g=5.26795243\ldots$, $B=1.91262869\ldots$.
Set
$$
 I(t)=(1/2+t)\log(1+2t)+(1/2-t)\log(1-2t).
$$
Use either $(\theta,\delta)\in\{(.375,.12),(.344,.25),(.338,.27),(.32,.08)\}$ or $0<\theta<2/\alpha-1$, $\delta=0$. If $C>C_0+g/\theta$ and $N=\lceil C\log D\rceil$, then for every $\epsilon>0$,
$$
 \Pr\{T_D\le N,\ q\le (C/2+B-\delta g/(2\theta)+\epsilon)\log D\}
  \ge D^{-g(I(\theta)+I(\delta))/(2\theta)-\epsilon}.             \tag{2}
$$
For the three respective lines of (1), the pairs $(\theta,\delta)$ in order are $(.375,.12)$, $(.338,.27)$ and $(.32,.08)$. Here are the critical values of $C$ and the exponents in (2), before the $\epsilon$ loss, taking the indicated $C$ in (1) for the count column.
$$
 \begin{array}{c|cc}
 C_0+g/\theta & C/2+B-\delta g/(2\theta)&g(I(\theta)+I(\delta))/(2\theta)\\\hline
 55.72552080\ldots&28.93475630\ldots&2.42648964\ldots\\
 57.26330573\ldots&28.44356485\ldots&3.14866541\ldots\\
 58.13999900\ldots&30.32413464\ldots&1.93110685\ldots
 \end{array}
$$
The [rational enclosures](../checks/results/carries.txt) or bisection of the equation for $\kappa$ suffice to resolve the strict inequality for $58.14$.

## 1. A stationary theorem for unequal bit probabilities

Use the raw pair states of L §3 in $E=\mathbb Z_2^2$. At ordinary levels the relation between two current values is $y=3^s x+c$, where $s$ is the count of the second minus that of the first. For a negative integer $s$ the offset is still a 2-adic integer. The maps on $E$ according to the first parity $b$ are
$$
\begin{array}{c|cc}
 &F_0(s,c)&F_1(s,c)\\\hline
 c\text{ even}&(s,c/2)&(s,(3c+1-3^s)/2)\\
 c\text{ odd}&(s+1,(3c+1)/2)&(s-1,(c-3^{s-1})/2).
\end{array}
$$
The branch $F_1$ has probability $1/2-\delta$ for even $c$ and $1/2+\theta$ for odd $c$. Write $P$ for this kernel and $\lambda$ for product Haar. Powers $3^s$ are continuous on $\mathbb Z_2$ by the valuation formula L (16).

**Theorem 2.** For $0\le\delta$, $u=\max(|\theta|,\delta)\le.375$ and
$$
     1.39\log_2(1+2\theta^2+2\delta^2)<H_2(.5+u)
$$
with $H_2$ binary entropy in bits, the stationary probabilities are exactly the mixtures of $\lambda$ and $\delta_{(0,0)}$.

The odd-offset level flux of a stationary probability is a multiple of Haar, just as in L Lemma 3.1. Indeed it is invariant under the walk with increments $+1,-1$ of probabilities $1/2-\theta,1/2+\theta$, whose only invariant law on every finite cyclic quotient is uniform. Both branches have transition probabilities at least $.125$. Therefore the argument of L Theorem 3.9 applies unchanged to the level marginal. On any Haar-null set of levels, every nonzero offset reaches the null odd section after repeated zero branches. The zero offset at every nonzero level becomes nonzero by branch one. After removing the atom at the origin, the level marginal $\sigma$ is thus absolutely continuous.

Let $\mu$ be stationary with such a level marginal. Each branch maps each parity half of Haar to $\lambda/2$, by the odd affine bijection on the remaining offset bits. Thus $\lambda$ is stationary. For terms $f(s,c)=a(s)e^{2\pi i j c/2^l}$ with $a$ a fixed level cylinder, $l\ge1$ and $j$ odd, we have
$$
       \|P^m f\|_{L^2(\lambda)}^2\ll_f\gamma^m,\qquad
       \gamma=1/2+\theta^2+\delta^2 .                              \tag{3}
$$
Indeed the high-level bit translation of L Proposition 3.8 by $\Delta=2^{m+l-3}$ preserves all parities through $m$ steps for each fixed word, hence its **weight** as well. For large $m$ the endpoint test picks up sign $(-1)^{b_0}$, where $b_0$ is the first bit. To see this directly, the difference of level powers starts with valuation $m+l-1$ and stays there. At step $t$ the offset difference is divisible by $2^{m+l-1-t}$, keeping the parities unchanged until the final output. After removing that power the final difference has parity $b_0$, since only the first injection of the level-power difference survives modulo two. The endpoint level test is unchanged. Thus the two weighted summands indexed by $b_0$ in $P^m f$ are orthogonal. Taking their squared norms by parity halves gives exactly $\gamma$ times the previous squared norm. Further, $P^m f$ has joint precision at most $m+q_0$, for some fixed $q_0$ depending on $f$.

Since $\gamma>1/2$ is possible, the critical little-$o$ collision lemma of L is not alone sufficient here. We give an exponential estimate. For either path the conditional odd-input probability is at most $.5+u$ for $u=\max(|\theta|,\delta)$, and **one** path has it at most $.5$ throughout. Indeed these probabilities on a move are $.5+\theta$ and $.5-\theta$, and on a hold they are both $.5-\delta$. Restrict to histories in which, for each path, the count in every suffix of length $j$ is at most its indicated upper probability times $j$, plus $n^{2/3}$. This loses mass $o(1)$ uniformly by Azuma and a union bound over suffixes. By expanding the numerator as the sum of terms $2^i$ times $3$ to the subsequent odd count, the path with upper probability $.5$ has numerator at most $n2^{n+\alpha n^{2/3}}$. The other has numerator at most $n2^{1.387n+\alpha n^{2/3}}$ by $.875\alpha<1.387$.

Take $m=\lceil1.39n\rceil$, $Q=m+q_0$. Outside a set of levels of Haar measure $o(1)$, uniformly in the starting offset, each joint cell modulo $2^Q$ receives at most $n+1$ of the restricted literal words of length $n$.

Indeed, for the first path's word $w$ write $a_w$ for its number of ones and $C_w$ for its affine numerator, so $C_w$ starts at zero and updates by $C\mapsto3^b C+b2^t$ at step $t$ starting at zero. For fixed length $(a_w,C_w)$ determines $w$ by peeling from the left using parity, as in L Lemma 3.4. If $v$ denotes the second path's word, its final level is $s+e$, $e=a_v-a_w$, and final offset is
$$
      2^{-n}\big(3^{a_w+e}c+C_v-3^{s+e}C_w\big).
$$
This follows directly by the raw recursion. Collision in the level cell forces $e$ equal. For fixed $a_w$, two distinct words then require
$$
      A\equiv3^{s+e}B\pmod {2^{n+Q}},\qquad A B\ne0
$$
for differences of the two numerators. Here $B\ne0$ by injectivity, so $A\ne0$ as well by the size bound. Given $j=\nu_2(B)$ this forces $2^j\mid A$, and by the two respective numerator bounds there are at most $2^{2.387n+o(n)-2j}$ choices of $(A,B)$. Each congruence costs $O(2^{j-n-Q})$ in Haar measure by L (16). Summing over $j$ and $|e|\le n$ costs $2^{-.003n+o(n)}=o(1)$ as asserted.

Choose a number $\tau$ strictly between $1.39\log_2(2\gamma)$ and $H_2(.5+u)$. For a fixed level-density cutoff $K$, restrict $\mu$ to these good initial levels with $\mathrm d\sigma/\mathrm d\lambda_1\le K$, where $\lambda_1$ is Haar on one coordinate, and push by $P^n$. Keep only the restricted histories above, further discarding words with probability greater than $2^{-\tau n}$ in this push. This defines a submeasure $\nu$ of $\mu$. The latter discards have exponentially small mass for each start by Azuma applied to negative log probabilities in bits, whose increments are bounded and have conditional means at least $H_2(.5+u)$. Thus the omitted mass from all restrictions has limsup tending to zero as $K\to\infty$.

The starting level of a word reaching a given joint cell $J$ at precision $Q$ belongs to at most $2n+1$ level cells there. It follows that
$$
    \nu(J)\le K(2n+1)2^{-Q}(n+1)2^{-\tau n}.
$$
Cauchy–Schwarz on joint cells and (3) yield
$$
 |\nu(P^m f)|^2\ll_f \gamma^m 2^{2Q}\sum_J \nu(J)^2
                 \ll_{f,K} n^2(2\gamma)^m 2^{-\tau n}=o(1),
$$
by the choice of $\tau$. Using stationarity of $\mu$ and sending $K\to\infty$ gives $\mu(f)=0$. The offset is therefore Haar independently of the level, and the odd flux gives Haar on the level too. This proves Theorem 2.

## 2. Growth of another path

Evolve a second pair $(k,z)$ by the same raw maps with the same bit $b$, whose probability depends only on $(s,c)$. This describes a third path relative to the first. Its odd indicator is $b\oplus (z\bmod2)$. For any stationary distribution of the joint process with any choice of parameters in (2), this indicator has expectation strictly less than $1/\alpha$, with a fixed margin for fixed parameters.

Theorem 2 allows us to split off the part over the fixed origin of the first pair, since there is no ingress under stationarity. There the third path's relative pair follows the kernel with parameters $(-\delta,\delta)$, since the first parity has probability $1/2-\delta$ always. Theorem 2 applies here as well. Its origin gives mean $1/2-\delta$, and its Haar law gives mean $1/2$. This leaves a first pair with law $\lambda$. If $\delta=0$, even $c$ gives a fair third parity and odd $c$ gives mean at most $1/2+\theta$, as required.

For the four remaining cases write $x=(s,c), y=(k,z)$ and
$$
           r(c,z)=\mathbf1_{\{z\ {\rm odd}\}}
           (\delta\mathbf1_{\{c\ {\rm even}\}}-
                         \theta\mathbf1_{\{c\ {\rm odd}\}}).
$$
The mean of the third odd indicator is exactly
$$
                \tfrac12+(\theta-\delta)/2+2\,\mathbb E r(c,z).
$$
We bound the excess above $1/2$ by $.1308<1/\alpha-1/2$ using a function $V(x,y)$ of the two states modulo $(16,64)$ in their respective level and offset coordinates. Put
$$
  F_V(x,y)=r(c,z)+\sum_{b=0,1}\Pr(b\mid c)V(F_b x,F_b y).
$$
This uses only the states at precision $(32,128)$ by L (16). By stationarity and the Haar marginal of $x$,
$$
    \mathbb E r(c,z)=\mathbb E(F_V-V)\le
       \frac1{4096}\sum_{x}\max_{y}\big(F_V(x,y)-V(x,y)\big).       \tag{5}
$$
Both variables on the right run over 4096 fine states.

To construct $V$ begin with zero. At each round compute $M(x)=\max_y F_V(x,y)$, and update the potential at each coarse pair by the maximum of $F_V(x,y)-M(x)$ over all fine lifts of that pair, rounding **down** to a multiple of $10^{-8}$. No convergence assertion is required. Use the resulting function in (5) after the indicated number of rounds. The [integer verifier](../checks/verify_biased_motion.cpp) gives the following numerators for the excess bound, with denominator $409600000000000$.

| $\theta$ | $\delta$ | Rounds | Numerator |
|---:|---:|---:|---:|
| .32 | .08 | 32 | 49171950148960 |
| .375 | .12 | 64 | 53313069189030 |
| .344 | .25 | 60 | 52513427120640 |
| .338 | .27 | 68 | 53193902562460 |

The updated values always lie between zero and minus the preceding oscillation minus one, so their absolute values never exceed 68. The scores in units of $10^{-11}$ and their differences have absolute value below $140\cdot10^{11}$, with total absolute sum over the 4096 maxima below $6\cdot10^{16}$. All intermediate integers fit signed 64 bits. The calculation can be run with

```sh
g++ -std=c++17 -O3 -pedantic -Wall -Wextra -Werror \
  checks/verify_biased_motion.cpp -o /tmp/verify_biased_motion
/tmp/verify_biased_motion
```

For clarity, in Theorem 2 the margins $H_2(.5+u)-1.39\log_2(2\gamma)$ exceed $.001$ in each row, for both pairs of parameters used. For the continuous range $\delta=0$ the margin is larger by direct substitution at $\theta=.262$.

## 3. Preparation and the biased experiment

Take $L=\log D$, $N=\lceil CL\rceil$ as in (2), and use the preparation of DM §1 with a fixed $C_1>C_0$ arbitrarily close to $C_0$ in place of $41.7$. First use fair bits through $M=\lceil C_1 L\rceil$. Every path reaches $D3^{q_i(j)}2^{-j}\le1$ by time $M$ with high probability. Indeed choose $x>1/2$ just below $(\log 2-1/C_1)/\log3$ with $C_1 I(x-1/2)>1$. At $C_0$ equality holds at $x=1/\kappa$ by its defining equation, and increasing $C_1$ increases both factors at the endpoint. Chernoff and a union over the $D$ starts suffice.

At the first such crossing tag one path per endpoint and date, leaving at most $N^3$ tags in all by DM §1. At that date $s$ each tagged normalized term $D\lambda_i+F_i$ is at most $1+N/2$, where $\lambda_i=3^{q_i(s)}2^{-s}$ and $F_i$ is its affine intercept. Use the eight fair sorting intervals of DM §1 through $t_1=M+o(N)$. With probability tending to one there remain at most $m_*=O(\sqrt N(\log N)^2)$ classes. At this date the range $G$ and midpoint $B_*$ of the counts satisfy
$$
       G\le(g+\xi)L,\qquad B_*\le t_1/2+(B+\xi)L
$$
for any fixed $\xi>0$ on taking $C_1$ sufficiently close to $C_0$. More precisely the maximum after centering at $t_1/2$ is at most $(g-1/(2\log2)+\xi/2)L$ and the minimum after centering is $-L/(2\log2)+o_{\Pr}(L)$. These follow as in DM §1 from $C_0(1/\kappa-1/2)=g-1/(2\log2)$, the all-even initial string of length $\lfloor\log_2D\rfloor$, and fresh binomial tails after tagging. We do not need the sharp converse in ER. Use fair bits if the preliminary conditions fail.

Always retain one representative per class. Thereafter use the following rule, cutting off at $N$ and using fair bits after success.

* When all counts are distinct and at least two classes remain, order the two extremes with the lower count first. Perform one **active** step according to §1, using its parity $b$ for the first extreme. This is a choice of the next binary digit since each current parity flips with that digit. If $c$ is odd, the range decreases by one for $b=1$ and increases by one otherwise. If $c$ is even, the range holds. The same two paths remain extreme through the output, allowing equality, since signed differences change by at most one. If two classes have merged, discard duplicates.
* For a count tie between different classes select a tied pair predictably and take a fair **pause** as specified below. Complete the pause even if the tie disappears, except at the cutoff. Remove duplicates again and recheck for ties.

Index times $t$ immediately before a step. For each tag $i$ continue to follow its path from registration at $s_i$, whether it is retained or not. At pause start $t$ put
$$
   A_t=\max_{i,\ s_i\le v\le t}
             \big[\alpha(q_i(t)-q_i(v))-(t-v)\big]\ge0 .
$$
Every $D\lambda_i(t)+F_i(t)$ of a tag is at most $3N2^{A_t}$, by expanding the recurrence $V\mapsto(3^bV+b)/2$ from registration, with $b$ that path's parity. At a tie the common anchor term cancels, so the endpoint difference is at most $6N2^{A_t}$. Prescribe
$$
          \left\lceil K(A_t+\log^2 N)\right\rceil
$$
fair steps, for a sufficiently large fixed $K$. Every whole pause merges the selected pair with conditional probability at least $3/4$, using the [fair pair estimate (4)](CollatzFairPairProof.md) at zero gap. The condition of fitting before cutoff is predictable. Thus the expected number of pauses is at most $4m_*/3+1$, including a possible truncation. In particular with high probability there are at most $N^{.6}$ pauses. Uninterrupted active stretches using the same two paths are likewise at most $2N^{.6}$ with high probability, since changes away from pauses cost a class.

## 4. Total duration of pauses

We first give an occupation observation for the experiment. On any union of at most $N^{.7}$ disjoint intervals of active steps, choose a registered tag on each interval. Observe the raw states of the two extreme paths and of the tag relative to the lower extreme. If an interval crosses a change of extreme representatives, split there. We can choose the intervals and tags even after seeing **all** the steps. Uniformly over these choices, the sum over the selected steps of
$$
       \alpha\cdot\text{odd indicator of the selected tag}-1
$$
is bounded above by $o_{\Pr}(N)$.

To justify this, for each fixed list of marked intervals compare the empirical sum of any bounded cylinder test at the raw outputs of the active steps with the sum of its conditional expectations. Use zero increments if the step is not active or the tag (indexed by order of registration) does not yet exist. Azuma gives error $o_{\Pr}(N)$ uniformly by a union bound over $\exp(O(N^{.7}\log N))$ deterministic lists, since the polynomial tag cap is enforced on the construction. Likewise compare the odd indicators with their one-step means. For the actual selected intervals the output sums of state tests telescope against the input sums up to $o_{\Pr}(N)$ boundary changes. Thus all limits of the input occupations divided by $N$ are stationary finite measures for the joint kernel. More formally, one can pass from any subsequence to an almost sure subsubsequence of simultaneous vanishing normalized errors on countably many cylinder tests, and argue by compactness path by path for any selections. The kernel is continuous on continuous functions. The mean bound of §2 applied to each nonzero limit proves the observation, also clear at a zero limit.

For the fair steps, with probability tending to one the excess in the definition of $A_t$ over any all-fair interval since tagging is at most
$$
                   -d(t-v)/2+O(\log N).
$$
Indeed sum each tag's centered parity increments with predictable masks for fair steps and registration, and apply Azuma on every fixed time interval, then a polynomial union bound. The estimate follows from a deviation bound $O(\sqrt{(t-v)\log N})$. Apply this to the initial fair part from registration, and to each full pause. If $K>2/d$, every completed pause ends with $A_t=O(\log N)$, by splitting each possible witnessing interval at pause start when necessary. This also holds at $t_1$ by the initial fair bound.

Hence at each pause start $A_t$ is bounded by $O(\log N)$ plus an excess from some active interval since the end of the preceding pause or $t_1$, following one specific tag. These intervals are disjoint. The occupation observation gives $\sum A_t=o_{\Pr}(N)$ over the pause starts, including any final truncation. Consequently the pauses cost $o_{\Pr}(N)$ steps in all.

## 5. Speed of the range

Write $H$ for the number of active steps and $J$ for the number of those which are moves ($c$ odd). We claim
$$
                      J=H/2+o_{\Pr}(N).                            \tag{4}
$$
The same empirical argument as in §4, now for the first pair alone on all active stretches, gives stationary limits. We must exclude a component at the origin.

Fix $h\ge1$. At positive gap $i$ a segment ending on its first move or earlier on interruption has conditional expected length at most $7+\nu_2(i)$. As in EM §5, at or above offset valuation $\nu_2(3^i-1)$ there is a probability at least $.23$ of entering the valuation one below that threshold, followed by deterministic valuation decreases until the move. Including the moving step costs at most $1/.23+\nu_2(3^i-1)\le7+\nu_2(i)$. Interruptions only shorten the segment. Use $w_i=(7+\nu_2(i))\mathbf1_{\{2^h\mid i\}}$ through $N$, zero beyond.

Thus the expected active time on those levels is at most
$$
           \mathbb E\sum_{\rm moves}w_{G_t}+o(N).
$$
Indeed sum the conditional duration bounds over segment starts. The starts not matched to a completed move cost $O(\log N)$ each times the number of interruptions by a pause, duplicate removal or cutoff, of expectation $O(m_*+1)$. Here $G_t$ is the current range.

Put $p=1/2+\theta$. As in EM §5 take $V(0)=0$ with increments
$$
 V(i)-V(i-1)=p^{-1}\sum_{\ell\ge0}((1-p)/p)^\ell w_{i+\ell}.
$$
They are $O_\theta(\log N)$ and $V(N)\le(2\theta)^{-1}\sum_{i=1}^N w_i$. The conditional mean drop at each move is $w_{G_t}$, and move times are predictable. Sum until fusion or cutoff. The cost in this telescoping of all net changes during pauses is $o(N)$ in expectation. Indeed on the event of the simultaneous fair deviation estimates of §4 the absolute net change in range over a pause of duration $a$ is $O(\sqrt{a\log N})$. Summing by Cauchy–Schwarz and using the expected pause count gives an expected contribution to the potential $O_\theta(\log N\sqrt{N(m_*+1)\log N})=o(N)$. The fair deviation estimates can be taken with failure probability $O(N^{-3})$, when even the trivial overall bound $O_\theta(N\log N)$ suffices.

Since $\sum_{i\le N}w_i\le(8+h)2^{-h}N$, the expected fraction of active steps at levels divisible by $2^h$ (dividing by $N$) has limsup $O_\theta((8+h)2^{-h})$. Take weak subsequential limits in distribution of the random finite occupation measures on $E$. The bound passes to the mean mass of the clopen level set and then $h\to\infty$ excludes level zero almost surely. By Theorem 2 all such random limits are multiples of Haar. This proves (4).

## 6. Completion and likelihood

Active changes of the range are zero at holds and of mean $-2\theta$ at moves. The midpoint increases by exactly $1/2$ on a move, and by mean $1/2-\delta$ on a hold. The chosen extremes stay extreme at each step's output, including a tie. By bounded martingale differences, (4), and negligible pauses, the range after the experiment, stopping at success or cutoff, is
$$
                         G-\theta H+o_{\Pr}(N).
$$
Consequently $H\le (g+\xi)L/\theta+o_{\Pr}(N)$. Choose $\xi$ small and $C_1$ close enough to $C_0$ to leave strict slack. A timeout would require $H=(C-C_1)L+o_{\Pr}(N)$, so success has probability tending to one. Then $H=G/\theta+o_{\Pr}(N)$. Adding fair steps after success through time $N$,
$$
 q=N/2+B_*-t_1/2-\delta G/(2\theta)+o_{\Pr}(N).
$$
The last two terms involving the initial extremes combine their centered counts with nonnegative weights $1/2-\delta/(2\theta)$ for the maximum and $1/2+\delta/(2\theta)$ for the minimum. Thus the count bound of (2) holds with high probability by §3.

Finally the log likelihood relative to the fair law is
$$
 I(\theta)J+I(\delta)(H-J)+o_{\Pr}(N)
       \le \frac{(g+\xi)L}{2\theta}(I(\theta)+I(\delta))+o_{\Pr}(N)
$$
by another bounded martingale estimate. Taking $\xi$ sufficiently small in terms of $\epsilon$, then summing the fair masses of the successful words satisfying this likelihood and count control, proves (2).
