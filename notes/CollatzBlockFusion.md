# An alternative proof of the sharp Collatz block synchronization bound

Let $T(n)=n/2$ for even $n$ and $T(n)=(3n+1)/2$ for odd $n$. Write $o_t(n)$ for the number of odd inputs among the first $t$ shortcut steps. For $D$ consecutive starts let $T_D$ be the first shortcut time at which their values and accumulated odd counts all agree. This **balanced fusion** persists. Probability refers to a uniform binary residue of the anchor, equivalently Haar measure on the 2-adic integers.

**Result.** With the scalar estimates cited below, there are absolute constants $0<c<C$ such that, for all integers $D\ge2$ and $h\ge0$,
$$
 c\min\left(1,\frac{1+\log D}{\sqrt{h+1}}\right)
 \ \le\ \Pr(T_D>h)\ \le\
 C\min\left(1,\frac{1+\log D}{\sqrt{h+1}}\right).
$$
Jivatmanx's December 3, 2026 manuscript already proves the upper bound with these quantifiers. Weaver's earlier preprint gives the lower comparison. This note supplies a different proof of the upper bound by repeatedly stopping at common absolute slopes and repairing the rare failed stops. Jivatmanx counts distinct surviving classes and orders their representatives by odd count. Both arguments give unspecified constants. All logarithms without a base are natural. [Jivatmanx, primary manuscript](https://github.com/Jivatmanx/open-math-agents/blob/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf) [Prior upper bound, Theorem 1, and lower-bound comparison](https://rstation.ai/problems/collatz/papers/124) · [Prior lower bounds, Theorem 10](https://rstation.ai/problems/collatz/papers/13)

## Scalar inputs and deadline

1. For two adjacent starts, the probability of failing to fuse by $m$ is at most $C/\sqrt{m+1}$. Any fixed bounded displacement has the same order by summing over its adjacent edges. Conditioning a uniform start on one parity costs at most a factor of two. [Leen, Theorem 2.11 and exact binary cylinders](https://doi.org/10.5281/zenodo.23268751)
2. For an adjacent pair and **every** prescribed residue of its start modulo $2^k$, the conditional probability of still being unfused at time $m\ge2k$ is at most $C(k+1)/\sqrt{m+1}$. After an arbitrary prefix, the canonical pair has count gap at most $k$ and normalized offset at most $2(3/2)^k$. The remaining-time bound in Lemma 2, equation (5), then gives equation (6). A parity prefix and its associated binary residue specify the same cylinder. [Lemma 2, equations (5)–(6)](https://rstation.ai/problems/collatz/papers/124)

Work with $n$ uniform in the positive interval $[2^h,2^{h+1})$. Given $n\bmod 2^t$, a variable $a\lfloor n/2^t\rfloor+b$ with $a$ odd and $b$ fixed on this residue is uniform modulo $2^{h-t}$. Balanced fusion through $m$ steps is a test on the low $m$ bits. Translating a start by $2^m u$ preserves its parity word and translates its endpoint by $3^{o_m}u$. When the counts agree, the translations agree. When the counts differ, fusion by $m$ has failed. The finite sampling convention thus gives exactly the Haar probabilities needed here.

Fix the global deadline $h$. Give a state $y$ at time $t$ with accumulated count $s$ the label
$$
 L(t,y,s)=(T^{h-t}(y),\,s+o_{h-t}(y)).
$$
An actual step preserves this label when its time and count advance. Equalities of labels are transitive even if a proof compares orbits only at the deadline.

## Passing an interval to a lower slope

Use integer thresholds $Q\ge1$. At a threshold the total slope $\lambda=3^s/2^t$ satisfies
$$
                         1/(2Q)<\lambda\le1/Q.
$$
For each $t,Q$ there is at most one possible $s$, since consecutive candidates differ by a factor of three. Write $Y=\lfloor\lambda n\rfloor$. A stage handles **all** $W$ integers in $[Y,Y+W)$, each given time $t$ and count $s$. Initially $Q=1$, $t=s=0$ and $W=D$.

Stop reducing widths once $W\le M=10000$. Otherwise define
$$
       Q'=QW,\qquad K=\lceil300\log(2W)\rceil,\qquad W'=K+6 .
$$
From a current point $y$, follow its actual parity word. At local time $j$ its relative slope is $a_j=3^{o_j(y)}/2^j$. Stop at the first $u$ with $\lambda a_u\le1/Q'$. The relative threshold $\theta=1/(\lambda Q')$ lies in $[1/W,2/W)$. At a crossing by $K$, the total slope $\lambda'=\lambda a_u$ lies in $(1/(2Q'),1/Q']$ because the crossing step is a halving. The relative slope $a_u$ is a record minimum. Writing $e_j$ for the odd-input indicator of step $j$, the affine intercept satisfies
$$
 T^u(y)=a_u y+F_u,\qquad
 F_u=\tfrac12\sum_{j=1}^u e_j\,a_u/a_j\le u/2.
$$
We have $-1<y-\lambda n<W$ and $a_u<2/W$. Therefore the new endpoint lies in $[\lfloor\lambda'n\rfloor,\lfloor\lambda'n\rfloor+W')$. For the lower bound use integrality and $T^u(y)>\lambda'n-1$. For the upper bound use $a_u W+F_u<2+K/2$. The new count is precisely the unique count associated with the new time and threshold. Earlier intervals that lead to the same time now use **one** interval. The finite affine and record-minimum inequalities have a separate Lean proof. [Affine and record-minimum lemmas](../formal/CollatzParityInterceptMean.lean) · [Threshold projection and exact helper landing](../formal/CollatzThresholdProjection.lean)

Condition on $n\bmod2^t$. The center $Y$ has odd stride $3^s$ in the remaining uniform variable. Each $y=Y+d$ consequently has a uniform $K$-bit parity word, provided that these bits remain available. The deadline choice below ensures this. If $y$ misses the crossing by $K$, then $a_K>1/W$ and $o_K(y)>0.6K$, since $(\log 2-\log W/K)/\log 3>0.6$. The binomial tail bound gives probability at most $\exp(-0.02K)$. The event $B$ that **any** member misses has probability at most $W\exp(-0.02K)$. This estimate uses only the individual marginals.

Even on $B$ there is a point we can follow into the next interval. Set $\ell=\lceil\log_2(\lambda Q')\rceil$, and take the least multiple $z$ of $2^\ell$ at least $Y$. Then $1\le\ell\le K$, $z-Y<2^\ell\le2W$, and its first $\ell$ steps are halvings. Its total slope first crosses $1/Q'$ at that time. Its endpoint $z/2^\ell$ is either $\lfloor\lambda n/2^\ell\rfloor$ or that integer plus one. It belongs to the next interval and carries the correct count.

On $B$ require all starts in $[Y,Y+2W]$, assigned the same time and count, to have the global label of $z$. Condition further on $Y\bmod2^K$. This fixes $B$ and the displacement of $z$. Each adjacent pair now has a prescribed $K$-bit prefix and a uniform remaining suffix. When $h-t\ge 2K$ and $h-t\ge h/2$, scalar input 2 and the $2W$ adjacent edges give conditional failure probability at most $CW(K+1)/\sqrt{h+1}$. Multiplying by the probability of $B$ bounds the cost of a failed repair, on each original $t$-bit residue, by
$$
 \frac{CW^2(K+1)e^{-0.02K}}{\sqrt{h+1}}
 \ \le\ \frac{CW^{-2}}{\sqrt{h+1}}.
$$
Thus every current point on an unrejected source has the global label of some member of a next-stage interval. On ordinary prefixes use its actual path. On a repaired prefix use the path from $z$. The uniform conditional estimate is essential when multiplying by the probability of the rare event.

## Counting the groups and joining their final centers

Index the reducing stages by $j$ and put $S=\sum_j K_j$. For $W_j>M$, the next width $W_{j+1}=K_j+6$ is at most $W_j/2$. Summing the widths geometrically after the first reduction yields $S=O(1+\log D)$. Summing their inverse squares in reverse order yields $\sum_j W_j^{-2}=O(1)$. At stage $j$ consider all times $0\le t\le\sum_{i<j}K_i$ which admit an integer count in that stage's slope band. There are at most $S+1$ groups, regardless of which earlier paths were followed. Summing the repair costs before conditioning on any earlier success gives $C(S+1)/\sqrt{h+1}$. It suffices to take $h\ge2S+4$. At smaller deadlines the theorem follows from probability at most one by enlarging $C$. If $D\le M$, a union over adjacent pairs already proves the upper bound with an absolute constant.

At the last threshold $Q$ every interval has width at most $M$. To join them all, define at **every** $0\le t\le S$
$$
 b_t=\max\{0,\lfloor\log_3(2^t/Q)\rfloor\},\qquad
 v_t=\lfloor 3^{b_t}n/2^t\rfloor.
$$
These agree with the count and center whenever a final interval exists. Also $(v_0,b_0)=(n,0)$. For each final interval, condition on $n\bmod2^t$. Scalar input 1 and at most $M$ adjacent edges compare the entire interval with $v_t$ at cost $O(M/\sqrt{h+1})$.

For consecutive times the increment $e=b_{t+1}-b_t$ is zero or one. Choose $v$ equal to $v_t$ or $v_t+1$ so that its parity is $e$. Then $T(v)$ and $v_{t+1}$ differ by at most three, by rounding $3^e v_t/2$. Condition on $n\bmod2^{t+1}$. The first pair $v_t,v$ has fixed displacement and the first start is uniform on a single parity class. The second pair $T(v),v_{t+1}$ has fixed displacement and both move on the same odd stride $3^{b_{t+1}}$. Scalar input 1 costs $O(1/\sqrt{h+1})$ for the comparisons. The actual step from $v$ to $T(v)$ consumes one step and contributes exactly $e$ to the count. Hence
$$
               L(t,v_t,b_t)=L(t+1,v_{t+1},b_{t+1})
$$
outside the events just estimated. Summing over the $S$ links and final groups costs $O((S+1)/\sqrt{h+1})$. Composing the stage guarantees now shows all original starts have the global label of $n$. Together with the repair bound this proves the asserted upper estimate.

## Lower bound and consequences

Write $a=\lfloor\log_2 D\rfloor$. Among the first $2^a$ offsets in the block choose the two representatives whose starts are $0$ and $-1$ modulo $2^a$. They take respectively zero and $a$ odd steps in their first $a$ steps, so the count gap at $a$ is $a$. Conditional on the low $a$ bits, their remaining source is fresh. Until the gap first reaches zero, its embedded moves are those of a simple symmetric random walk and there is at most one move per shortcut step. The reflection principle bounds survival for $v$ walk steps from height $a$ below by $c\min(1,a/\sqrt{v+1})$. Surviving $h-a$ moves thus suffices for the block to remain unfused at $h\ge a$. For $h<a$ its two selected members already have different counts at each positive deadline, and their initial values differ. This proves the displayed lower bound. This use of the all-even and all-odd words follows the earlier paper. [Prior proof following Theorem 1](https://rstation.ai/problems/collatz/papers/124)

* The existing fixed-family limit $\kappa_D=\lim_{h\to\infty}\sqrt h\,\Pr(T_D>h)$ therefore satisfies $\kappa_D=\Theta(\log D)$. For $0<p<1/2$, tail integration gives $\mathbb E T_D^p=\Theta_p((\log D)^{2p})$. [Fixed-family limit](https://doi.org/10.5281/zenodo.23268753)
* For a prescribed integer width $D(n)$ with $\log(2+D(n))=o(\sqrt{\log n})$, the entire block merges early for a set of anchors of natural density one. In $2^j\le n<2^{j+1}$ choose $h=\lfloor\delta j\rfloor$ for fixed $0<\delta<1$. This shell samples all $2^h$ residues equally. Apply the upper bound to the maximum prescribed width on the shell, then sum the dyadic exceptional counts. Shared value and count at shortcut time $h$ give a common ordinary time $h+o_h\le2h$, hence agreement at ordinary time $2h$. The lower bound shows why a fixed multiple of $\sqrt{\log n}$ for the log width already leaves a positive unmerged fraction at this shortcut deadline on full shells. [Jivatmanx, integer window transfer](https://github.com/Jivatmanx/open-math-agents/blob/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf)
* It suffices to find **one start reaching 1** in almost every such window. A failing anchor in a merged window makes every member fail. Coverage would give density zero for the failures, whereas Mazur's Corollary 1.2 gives positive lower density if a counterexample exists. For example, one may take $D(n)=\lfloor\exp(\sqrt{\log n}/\log\log n)\rfloor$ for large $n$. Producing the convergent member remains open here. [Mazur, Corollary 1.2](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf)

This is a research proof drawing on preprint inputs. The finite affine-intercept lemmas, helper landing, unique slope count and band propagation were checked in Lean. The threshold projection was also tested separately with exact integers. The multistage probability argument and its literature comparison were checked on paper. [Projection test](../checks/verify_threshold_projection.py)
