# Mixed words, finite witnesses and a complete table through length sixteen

Let $f(n)$ take any two labels and satisfy $f(Tn)=f(n)$, with $T$ the shortcut Collatz map. For example take the indicator of eventual arrival at 1. Consider the string of labels on $D$ consecutive positive integers. Count each nonconstant string together with its complement as a single split.

For the basin of 1, §3 proves that a mixed pattern of **any** length occurs if and only if Collatz fails and the pattern has a finite witness. A witness is a binary prefix that merges the starts into exactly two classes, matching the two groups of positions in the pattern. The two remaining trajectories need not be known to have different outcomes.

The following table divides the splits into two kinds. The first column of counts has a finite split witness for every entry. The last column is excluded for **every** invariant labeling.

| $D$ | Witnessed | Impossible | $D$ | Witnessed | Impossible |
| --- | ---: | ---: | --- | ---: | ---: |
| 2 | 1 | 0 | 10 | 395 | 116 |
| 3 | 3 | 0 | 11 | 715 | 308 |
| 4 | 7 | 0 | 12 | 1,308 | 739 |
| 5 | 15 | 0 | 13 | 2,252 | 1,843 |
| 6 | 30 | 1 | 14 | 3,825 | 4,366 |
| 7 | 59 | 4 | 15 | 6,333 | 10,050 |
| 8 | 114 | 13 | 16 | 10,307 | 22,460 |
| 9 | 212 | 43 | | | |

If the two labels have positive natural densities, **both orientations of every witnessed split occur**, each with frequency asymptotic to a positive constant divided by $\sqrt{\log_2 X}$ among anchors through $X$. This last conclusion uses the paper [split frequency theorem, §4](CollatzThreeSurvivors.md). It is conditional on the two densities. In particular the table provides no evidence that a failure to reach 1 occurs.

At length six the unique forbidden split is `010010`, including its complement `101101`. The [Lean proof](../formal/Collatz/Pattern.lean) checks the exclusion at length six, the general pairing rule and the necessary tests used for all lengths. An independent [integer verifier](../checks/verify_splits.py) with [explicit witnesses](../checks/certificates/splits16.txt) checks the full table. The enumeration is outside Lean.

## 1. A restriction on every other edge

For $m\ge1$ write $u_j=3^j m-1$. For some $e\in\{0,1\}$ one has
$$
               f(u_j)=f(u_{j+1})\qquad(j\equiv e\bmod 2).
$$
Indeed put $m=2^v b$ with $b$ odd. After $v$ shortcut steps the inputs in this column are $3^{j+v}b-1$, since $T(2y-1)=3y-1$. The values of $3^{j+v}b$ alternate between 1 and 3 modulo four. If $y=4k+3$ then
$$
                  T^2(y-1)=3k+2=T^2(3y-1).
$$
This proves the restriction. The lower input makes one odd departure in these two steps and the higher input makes none. Thus a pair of affine states that start one count apart in the column also merge with equal counts.

For an immediate application, $8k+5,8k+6,8k+7$ have third iterates $3(k+1)-1,9(k+1)-1,27(k+1)-1$. The middle label must agree with a neighbor. For a word starting at $n$ of the form $a,b,a,a,b,a$ this implies $a=b$ when $n\equiv2,5\bmod8$. In the remaining residues one of the two positions marked $b$ has the same fourth iterate as one marked $a$, with equal odd counts. This last check uses 16 residues because a four-step prefix is fixed modulo 16. It is proved by kernel evaluation in `Pattern.lean`. The conclusion $a=b$ allows an arbitrary label space.

## 2. Verifying completeness

For an anchor $n=r+2^9 Z$ take each residue $0\le r<512$. At time $t=1,\ldots,9$ represent each path by
$$
          (q_i,x_i),\quad x_i=T^t(r+i),\qquad
          T^t(n+i)=x_i+3^{q_i}2^{9-t}Z
$$
using the count of odd inputs $q_i$ on that prefix. Any invariant word must pass both tests below.

1. Equal pairs $(q_i,x_i)$ have equal labels. It suffices to check this at depth nine, since equality persists.
2. Within the same row $t$ group the points by the integer $(x_i+1)3^{9-q_i}$. In each group two consecutive charges correspond to an edge of the column in §1. At two edges whose lower charges have opposite parity, at least one edge must have equal labels.

For the second test, start the column at the point with smallest charge in its group, adding one to the actual value to get $m$. The other points are $3^j m-1$ with $j$ the charge difference. This uses no divisibility assumption on $Z$. The [Lean theorem](../formal/Collatz/Pattern.lean) `Pattern.compatible` expresses both implications with the two edges ordered by lower charge.

The verifier takes the union of the passing splits over all 512 rows of initial residues. It independently checks a list of triples $(s,r,t)$, with $s$ a bit mask, $0\le r<2^t$ and $t\le78$. At this prefix the pairs $(q_i,T^t(r+i))$ assume exactly two values with different charges, agreeing precisely on the two groups specified by $s$. Bit $i-1$ specifies the group of offset $i>0$, fixing offset zero to group zero. The lists agree exactly at width 16. Truncating the witnesses to any smaller width and removing constant words gives exactly the union of the passing splits computed anew for that width.

The exclusion also prevents finite two-class witnesses even without assuming the existence of an invariant label of intermediate density. For a split that no initial residue allows, consider each residue separately. Either there is a forced cross-group equality by step nine, or two edges across the split force an equality by §1. In the second case $m=x_i+1+3^{q_i}2^{9-t}Z$ and the collision is balanced by time $t+\nu_2(m)+2$. For a fair suffix the chance of $\nu_2(m)\ge l$ is $O(2^{9-l})$ as $3^{q_i}$ is odd. Thus the chance that the split is still possible at time $u$ is $O(2^{-u})$. The expected span contributed by this split is $O(u2^{-u})$ and tends to zero. The monotonicity in [the split measure proof](CollatzThreeSurvivors.md) excludes a witness.

The [recorded check](../checks/results/splits.txt) uses exact integers and no randomness. The witnesses were located by sampling and then a search that advances the two groups along candidate bits, discarding forced cross-group equalities and preferring fewer states and smaller within-group charge gaps. Only the witnesses and the exhaustive upper test are needed to reproduce the result. A [separate check](../checks/verify_short.cpp) computes span and split weights in full periods through depth 21, including 4,586,960 tests of the three-charge product drift. Its [output](../checks/results/short.txt) uses unreduced numerators at the indicated depth. The column `allowed10` uses only equalities at step ten, so it can include splits excluded by the stronger rule in §1.

## 3. What one occurrence forces at any width

Now specialize to the indicator $f$ of reaching 1. Fix a nonconstant binary word $w$ at any $m\ge2$ distinct offsets in $[0,D)$. Its complement specifies the same unordered split $P$. We have the equivalence
$$
  w\text{ occurs at some positive anchor}
  \quad\Longleftrightarrow\quad
  \text{Collatz fails and }P\text{ has a finite split witness}.        \tag{1}
$$
In particular if a mixed word occurs once, both it and its complement occur with the positive leading coefficients in [the frequency theorem](CollatzThreeSurvivors.md). In that case their ratio of counts through $X$ tends to one. The implication from right to left is the frequency theorem and [positive density of both labels under a counterexample](CollatzFormalReduction.md). For the other implication we give an elementary quantitative result.

Suppose the word occurs at $n$. Let $\tau$ be the largest first shortcut time to 1 among its successful members and put
$$
                     R=1+\log_2(n+D)+\tau .
$$
There is an absolute $C>0$ such that the split has a witness of depth $\le C R^2$ and weight $\mu(P)\ge2^{-C R}$. In fact at a depth $\le C R^2$ the finite weight already satisfies this lower bound. The constants are uniform over all $n,D,m$ and choices of offsets. The assertion only needs the fair digit estimates through the three-class upper bound. The argument from a witness back to arithmetic occurrence under a counterexample uses the separate rotation profile.

**A gap that grows linearly.** Let $S$ be the successful indices and $F$ the failing ones. For $t\ge\tau$,
$$
 \max_{i\in S} q_i(t)\le(t+\tau+1)/2,\qquad
 \min_{i\in F} q_i(t)\ge(t-\log_2(n+D))/\log_2(16/5).                 \tag{2}
$$

Indeed after a successful hit the shortcut alternates $1,2$. A failing trajectory always stays above 4, so an odd step has multiplicative factor at most $(16/5)/2$. The endpoint is at least one. This proves (2). Fix $t=\lceil C_1R\rceil$ with $C_1$ a sufficiently large absolute constant. With $G_u(A)$ denoting the count span on a subset and $G_u$ the span of all $m$, we obtain
$$
               G_t-G_t(S)-G_t(F)\ge t/20.                            \tag{3}
$$
Now keep the first $t$ bits of $n$ fixed and use fair independent further bits. The sets $S,F$ are fixed index sets throughout. Their actual outcomes on a new suffix are irrelevant.

**Uniform control after the fixed prefix.** Write $K_u$ for the number of remaining classes at total time $u$ and $J_u=K_u-1$. For every nonempty subset $A$ (using its own $J$ when needed) we claim
$$
 \begin{aligned}
 0\le\mathbb E G_u(A)-G_t(A)&\ll\sqrt{t\log(2m)} &&(u\ge t),\\
 \mathbb E J_u&\ll t/\sqrt u,\quad
 \mathbb E G_u^3\ll t^3+tu &&(u\ge C_2t).
 \end{aligned}                                                       \tag{4}
$$
All expectations here are conditional on the fixed prefix. To start the class-count bound, the states at $t$ have the form $3^q Z+b$, with $0\le q\le t$ and $0\le b\le 3\cdot3^q$, since $D\le 2^t$. For each fixed $q$, $3^q Z$ is itself a fair binary anchor by oddness. Use the [fair block bound, §4](CollatzFairPairProof.md) on the block of $3\cdot3^q+1$ possible shifts. At total time $s=\lceil C_3t\rceil$ this gives expected class count $O(\sqrt t)$ per $q$, hence $O(t^{3/2})$ altogether.

The sorting and contraction estimates [(4)–(5) of the short window proof](CollatzShortWindows.md) apply with the prefix fixed, since they use the deterministic bound on slopes and intercepts at the selection time and only the subsequent fair bits. Use (4) there from $s$ to $11s$, then from $11s$ to $121s$, using $G_v\le v$. This gives $\mathbb E J_{11s}\ll t$ and $\mathbb E J_{121s}\ll\sqrt t$. At time $1210s$ the expected increase of $G$ over its value at $t$ is $O(\sqrt{t\log(2m)})$ by the binomial union bound. From $1210s$ onward the additional expected increase over its value there is $O(\sqrt t)$ by (5) of that proof with selection at $121s$. This proves the first line of (4), using the submartingale property for earlier times. Sorting once more from $121s$ proves the second line's bound on $J_u$ for $u\ge2420s$. The third moment follows by the same doubling argument as in the short window proof, with deterministic initial span at most $2420s=O(t)$ and cubed increments costing $O(tu)$ from $u$ to any time in $[u,2u]$. This proves (4).

**Reduction to boundedly many classes.** Put $v=t^2$, taking $C_1$ large enough that all bounds apply at $\lfloor v/10\rfloor$. Then $\mathbb E J_v\ll1$, $\mathbb E G_v^2\ll t^2$ and the square root of the maximum normalized offset at $v$ has bounded expectation. For the last fact select representatives on $J_{\lfloor v/10\rfloor}>0$ at $\lfloor v/10\rfloor$ and apply the same contraction as in [the sorting estimate](CollatzShortWindows.md). Take the maximum over no pairs as zero.

By (3)–(4), taking $C_1$ large, the expectation of $G_v-G_v(S)-G_v(F)$ is at least $t/30$. Here $\log(2m)\ll R$ makes the constants uniform. Discard prefixes where $K_v>B$, $G_v>Bt$ or any normalized offset exceeds $B$. The loss in this lower bound is at most $t/120$ for a sufficiently large absolute $B$, by Markov and Cauchy–Schwarz applied to $G_v$. Since on retained prefixes the difference is at most $Bt$, there is an absolute positive probability of a retained prefix satisfying
$$
                 G_v-G_v(S)-G_v(F)\ge t/100.                         \tag{5}
$$
In particular each class is entirely in one of the two sets on such a prefix.

**Obtaining the split.** Restart at any prefix just selected. The expected additional spans within $S$ and within $F$ cost $O_B(1)$ each by summing the [pair visit bound](CollatzFairPairProof.md) along their current count orders. The overall span remains a submartingale. For $u\ge t^2$ further steps the probability of at least three surviving classes is $O_B(t^2/u)$ by [the three-state bound (2)](CollatzThreeSurvivors.md) summed over the boundedly many triples. Also
$$
                  \mathbb E G_{v+u}^3\ll_B t^3+tu .
$$
Indeed it suffices to sum the third moments of the finitely many pair gaps. At positive gap $g$ the conditional cubic increase is at most $3g$ by symmetry and unit steps. At zero it is at most one. Each pair has expected gap $O_B(t)$ at every time by the visit bound. By Hölder the contribution of at least three classes to the expected span after $u$ steps is $O_B(t^{5/3}u^{-1/3})$.

On one or two surviving classes, $G-G(S)-G(F)$ is nonpositive unless there are two classes and the split is exactly $P$. In that case it equals $G$. Taking $u=\lceil C_4t^2\rceil$ with $C_4$ sufficiently large in terms of $B$, and $t$ sufficiently large in terms of $B$, (5) therefore yields
$$
     \mathbb E[G_{v+u}\mathbf1_{\{\text{split }P\}}]\ge t/200
$$
at every such restart. Restore the positive probability of reaching (5) and the original prefix probability $2^{-t}$. This gives $\mu_{v+u}(P)\gg t2^{-t}$ as claimed. All choices of absolute constants can be made before choosing the final $C_1$.

One consequence of (1) is a family of equivalent conditions for universal convergence. Take **any** witnessed mixed word and prove it absent in the basin of 1, even just beyond some fixed point. The missing step is the actual exclusion of such a word. The forbidden column of the table consists only of words without witnesses.
