# A sharp scale for first landing records

[Grid coupling](CollatzGrid.md) · [Fair mergers](CollatzFairPairProof.md) · [Translation patterns](CollatzTranslationPowers.md)

Let $M$ be a uniform integer in $[X,2X)$, where $X,H,R$ are positive integers, $H\to\infty$ and $H=o(X)$. Follow the shortcut map $T$ from a uniform start in $[M,M+H)$ until its first visit to $[1,R]$, allowing time zero. Record the site $y$, the time $t$ and the odd count $q$, using a single symbol $\infty$ if there is no visit. Write $\mu_M$ for the conditional distribution of this record given $M$. Use total variation distance in the convention $\|\mu-\nu\|_{\rm TV}=\sup_E|\mu(E)-\nu(E)|$.

## 1. The transition

Write $Y=X/H$, $b=R/Y$ and $V(M,D)=\|\mu_M-\mu_{M+D}\|_{\rm TV}$ for integer $D$. For each fixed $C>0$,
$$
      \mathbb E_M\max_{|D|\le CH} V(M,D)\longrightarrow 0
                    \quad\Longleftrightarrow\quad b\to0 .          \tag{1}
$$
On the other side, if $b\to\infty$ then
$$
   \mathbb E_M\max_{|D|\le CH}
        \left|\min(1,|D|/H)-V(M,D)\right|\longrightarrow0 .          \tag{2}
$$
Thus at high thresholds the record retains essentially the entire statistical distinction between the two starting intervals. In (1) we can replace $V$ by the supremum of the difference of averages in absolute value over **all** tests satisfying [the elapsed cost identity](CollatzTranslationPowers.md) (1), with the same $R$ as here. This includes tests that distinguish paths with no visit.

More quantitatively, put $a=\log_2(1/b)$. For $a$ sufficiently large and $1\le H\le B\le X/4$, the expectation in (1) even for that larger test class and $|D|\le B$ is
$$
    \ll \frac{1+\log(1+B/H)}{\sqrt a}.                \tag{3}
$$
This bound allows bounded $H$ as well. In particular the allowable shift can exceed the window length by any factor with logarithm $o(\sqrt a)$.

## 2. A bounded intercept at descent

Write $\alpha=\log_2 3$, $A_j=j-\alpha N_j$ with $N_j$ the accumulated odd count, and $\lambda_j=2^{-A_j}$. For every path,
$$
   T^j n=\lambda_j n+F_j,\qquad
   F_j=\frac12\sum_{\substack{0\le i<j\\ T^i n\ {\rm odd}}}
                                      2^{A_{i+1}-A_j}.              \tag{4}
$$
This follows from the contribution of $1/2$ at each odd step propagated by the subsequent slopes.

Let $L_i=i-\alpha P_i$ for the number $P_i$ of ones in the first $i$ independent fair bits. The expected number of visits of $L$ to any unit interval over the whole infinite path is bounded uniformly in its location. Restart at the first visit if one occurs. A visit $j$ steps later requires displacement at most one, an event of probability $O(e^{-cj})$ by positive drift and Hoeffding's inequality, with constants enlarged for small $j$. Consequently for any real $u$ and fixed $K$,
$$
      \mathbb E\sum_{i\ge0} 2^{L_i-u}\mathbf 1_{\{L_i\le u+K\}}
                          \ll_K 1                                   \tag{5}
$$
by summing over unit intervals downwards from $u+K$.

Suppose on some event that $|A_i-L_i|\le K$ through a finite random time $j$, that $L_i\le u+K$ up to $j$ and $A_j\ge u-K$. Then the expectation of $F_j$ **restricted to that event** is $O_K(1)$ by (4) and (5). This uses no independence of the event or the time from the fair path.

## 3. Merging at a record before the first error

We prove the stronger estimate
$$
  \mathbb E_M\max_{|D|\le B}
       \sup_g\left|H^{-1}\sum_{j=0}^{H-1}
             (g(M+j,0,0)-g(M+D+j,0,0))\right|
       \ll \frac{1+\log(1+B/H)}{\sqrt a}.                            \tag{6}
$$
Here $g$ ranges over the tests in §1, bounded in absolute value by one. The estimate holds even for $H=1$, with $H\le B\le X/4$ and $a=\log_2(X/(RH))$ sufficiently large. Assume $\log_2(1+B/H)\le\sqrt a$, since otherwise boundedness suffices. Choose any integer $D=D(M)$ in range.

### 3.1. Two couplings and their conditional error probabilities

Use the construction of [Grid](CollatzGrid.md) §3 with a fixed error exponent, say $A=4$. Keep its fixed grid size $w$ and sufficiently large fixed cutoff $y_*>2w$. Write $m=\log_2 H$ and use a single fair bit stream, independent of $M$. For its block indices put
$$
        y_i=m-L_{iw},\qquad \zeta=\inf\{i\ge0:y_i\le y_*\}.
$$
This index is finite almost surely by the positive drift of $L$. For the two starts use respectively $\theta=M/H$ and $\theta=(M+D)/H$, both at least one. At height $y$ the ordinary law for that value of $\theta$ is the law of $\lfloor2^yu\rfloor$ with $u$ uniform on $[\theta,\theta+1)$.

For each of these two parameters we need the following features of the **single replacement** in Grid §3 at $y>y_*$. Its joint law supplies an ordinary input at $y$, a fair word of length $w$, and a new input ordinary at $y-w+\alpha p$ conditionally on this word, where $p$ is its count. Outside a failure event of probability $O((1+y)^{-5})$, the first block of parities agrees with the word, and the remaining block data at the old input agree with all the block data at the new input. The bound is uniform in $\theta$. We use in particular the counts in these block data.

Draw the ordinary sample at $y_\zeta$ and proceed backwards. At $i<\zeta$, draw the preceding sample and any failure flag by the conditional kernel of the single replacement given the word in block $i$ and the next sample. Block $i$ uses bits $iw+1$ through $(i+1)w$. Use independent auxiliary randomness for the two constructions given $M$ and the stream. Let $\mathscr F_i$ denote the fair words strictly before block $i$, excluding all auxiliary randomness and $M$. Then on $i<\zeta$
$$
 \Pr(\text{at least one failure at }i\mid M,\mathscr F_i)
                                                \ll(1+y_i)^{-5}.    \tag{7a}
$$
Indeed first stop the construction at $\min(\zeta,n)$ for fixed $n>i$. By backward induction given $M,\mathscr F_{j}$ at a used index $j$, the next word is fair and the new input conditional on the word has the required ordinary marginal. Thus for each construction separately the kernel recovers the single replacement law, including its ordinary input marginal. At the stopped index this ordinary marginal holds by definition. These statements pass to the uncapped construction since the laws can be coupled to be identical when $\zeta\le n$, an event tending to probability one. Taking a union bound yields (7a).

At time zero the two input marginals conditional on $M$ are therefore exactly the two desired uniform laws. If all comparisons before $i\le\zeta$ succeed, each **original** trajectory has odd count $P_{jw}$ through time $jw$ for every $0\le j\le i$, by the block data agreements. We never condition (7a) on success of earlier comparisons.

### 3.2. Which records to charge

Call $i\le\zeta$ a record if $y_i<\min_{j<i}y_j$, including $i=0$. The terminal index is a record. At any record $i<\zeta$, use as its stage all comparisons from $i$ inclusive to the next record exclusive. Then
$$
          \Pr(\text{a failure in this stage}\mid M,\mathscr F_i)
                                                \ll(1+y_i)^{-5}.    \tag{7b}
$$
Indeed membership of $j\ge i$ in this stage is known at $\mathscr F_j$, and $y_j\ge y_i$ there. Apply (7a) and sum by conditional expectation. The stage length has uniformly bounded conditional mean, since length exceeding $n$ requires $L_{(i+n)w}-L_{iw}\le0$, an event of exponentially small probability by the independent future bits. We charge the first failure, if any, to the record starting its stage. In the absence of failures charge the terminal record, for which the right side of (7b) also bounds one up to a fixed constant. In either case all comparisons before the charged record succeeded. The upper bound (7b) does not impose this last constraint.

For every integer $j\ge0$ let $U_j$ count visits of $y_i$ to $[j,j+1)$ through $\zeta$. We have $\|U_j\|_2\ll1$ uniformly. Indeed after each visit the expected number of later visits is bounded by the summable probabilities of displacements at most one, as in §2. This gives bounded mean by restart at the first visit, then bounded second moment by summing over ordered pairs. All used $y_i$ are nonnegative, since the depth increment per block is at most $w$. Consequently
$$
      Z_i=\sum_{h<i} 2^{-y_h},\qquad
      \|Z_\zeta\|_2+
      \left\|\sum_{i\le\zeta}(1+y_i)^{-4}\right\|_2\ll1 .           \tag{7c}
$$
For the two norm estimates sum the visit bounds with weights $2^{-j}$ and $(1+j)^{-4}$ respectively.

### 3.3. A block containing the states

Consider the charged record $i$. Up to $iw$, both actual depths differ from the fair ones by at most $\alpha w$, since the grid counts agree. At block starts the input sizes are at least $(3/4)Y2^{y_h}$, $Y=X/H$, and the within-block states can lose at most a factor $2^w$, so there was no visit to $[1,R]$. At time $iw$ both slopes are $\lambda=2^{y_i}/H\le1$ by the record condition. Both intercepts are bounded by $C_w2^{y_i}Z_i$ by (4), since all actual depths in block $h$ are at most $m-y_h+w$.

Thus both states lie in the following block, defined at **every** record as follows.
$$
    [W-r,W+r],\qquad W=\lfloor\lambda M\rfloor,\qquad
    r=\lceil C'_w2^{y_i}(1+B/H+Z_i)\rceil.
$$
Discard $Z_\zeta>2^{a/4}$ at cost $O(2^{-a/2})$ by (7c). For records with $Z_i\le2^{a/4}$ the radius is $o(Y2^{y_i})$ since $Y\ge2^a$. All points in the block stay above $R$ for a further $\ell=\lfloor a/3\rfloor$ steps, by $W\asymp Y2^{y_i}$ and $Y/R=2^a$.

At each record condition on $\mathscr F_i$ **only**. The law of $M$ is still uniform, so the atoms of $W$ are at most $(1+1/\lambda)/X\le 2/(Y2^{y_i})$ on an interval of length $O(Y2^{y_i})$. Failure of the whole block to fuse with equal odd counts by time $\ell$ is periodic in $W$ with period $2^\ell$. Indeed each final state increases by $3^q$ for its count $q$, with the count unchanged. By [Fair mergers](CollatzFairPairProof.md) §4, counting full periods and a possible remainder, the conditional probability of this failure at the given record with $Z_i\le2^{a/4}$ is bounded by
$$
      O_w\left(\frac{1+y_i+\log(1+B/H)+Z_i}{\sqrt a}
                    +\frac{2^\ell}{Y2^{y_i}}\right).              \tag{7d}
$$

Crucially, the block and its failure are determined by $M,\mathscr F_i$, so (7b) applies before averaging this failure over $M$. In bounding the probability that a given record is charged **and** its block fails to fuse, retain just $Z_i\le2^{a/4}$ in place of any restriction on $Z_\zeta$, and use the product of (7d) and $O_w((1+y_i)^{-5})$. Sum over the possible records. By (7c) and Cauchy–Schwarz the result is
$$
               O_w\left(\frac{1+\log(1+B/H)}{\sqrt a}\right).
$$
Together with the discarded probability this proves (6). Indeed on fusion at the charged record the two original inputs have the same state and both accumulated counts before either visits $[1,R]$. All tests in (6) then agree. For each $M$ one may choose $D$ maximizing the supremum of the difference of averages, and use the same coupling for all tests at that shift. Record indicators are admissible by adding the initial charges to the remaining costs. This proves sufficiency in (1).

## 4. Recovering the start from the record

Assume $R\to\infty$. Decode a finite record by
$$
                    \widehat n=y\,2^t3^{-q}.                        \tag{8}
$$
For any $n$ already at most $R$ this is $n$. For a uniform $n$ on the integers of $[X/2,4X)$ we claim, for $K\ge1$,
$$
       \Pr\{\text{no visit or }|\widehat n-n|>KX/R\}
                                \ll 1/K+o(1).                       \tag{9}
$$
When $R\ge4X$ this is immediate. Otherwise apply the grid theorem to the entire interval of length $N\asymp X$ with margin $s'=\tfrac12\log_2(\min(R,X))$ and a fixed exponent, say 2. Apart from probability $o(1)$ it gives $A_J>\log_2 N-s'+1$ at the stop and
$$
                    0\le A_i-\log_2(n/T^i n)\le2^{-s'/2}
                         \qquad(0\le i\le J).
$$
In particular $T^J n\ll 2^{s'}<R$ for large $R$. For $n>R$ and the first visit $t\le J$ we have $R/2<y\le R$. Hence $A_t=\log_2(X/R)+O(1)$ and $A_i\le\log_2(X/R)+O(1)$ for all $i\le t$. As the fair depths are within $\alpha w$ of the actual ones, §2 at $u=\log_2(X/R)$ bounds the restricted expectation of $F_t$. Now $\widehat n-n=2^{A_t}F_t$ by (4). Markov's inequality proves (9).

If $D$ is any function of $M$ with $|D|\le CH$, the marginal atom bound for a uniform start in $[M+D,M+D+H)$ is $O_C(1/X)$, by counting at most $(2C+1)H+2$ possible anchors. Thus (9) applies up to a constant depending on $C$. For any **fixed** shift independent of $M$, even one depending on $X$, the atom bound is $1/X$ and the implied constant is absolute provided the windows lie inside $[X/2,4X)$.

## 5. Separation and necessity

The distance $V(M,D)$ is at most $\min(1,|D|/H)$ by taking the image of the two uniform start laws. For a lower bound use the event that the record is finite and its decoding belongs to $[M,M+H)$. On each window this tests membership of the start in that interval up to the errors in (9) and the two boundary strips of width $KX/R$ on each side. The strips have total relative length $O(K/b+1/H)$ in either window. Taking a shift at each $M$ that maximizes the deficit from the upper bound gives mean deficit
$$
                \ll_C 1/K+K/b+1/H+o(1).
$$
For $b\to\infty$ take $K=\sqrt b$. This proves (2).

Finally suppose $b\ge c>0$ on a subsequence. Here $R\to\infty$ as $H=o(X)$. Choose a sufficiently large fixed $K$ so that for either of two fixed shifts the failure probability in (9) is below $1/8$ eventually. Compare the windows at $M$ and $M+L$ for $L=\lceil(2+3K/c)H\rceil$. The $KX/R$-enlargement of the first interval is disjoint from that of the second. Testing whether the decoded point lies in the first enlarged interval yields $\mathbb E_M V(M,L)\ge 3/4$.

Split $L$ into a bounded number of nonnegative integer shifts of size at most $CH$, fixed before choosing $M$. In the resulting triangle inequality each intermediate anchor is uniform on a translate of $[X,2X)$ by at most $L$. Replacing that law by the original one costs $O(L/X)=o(1)$ per term. Thus the left side of (1) stays bounded below by a positive constant depending on $c,C$ on this subsequence. This proves necessity.

The result concerns empirical distributions. Even identical record distributions in many windows would allow all of them to miss a specified record subset. A proof that every start reaches 1 still needs an additional argument.

## 6. Finite checks

For fixed starting windows $V(M,D)$ is nondecreasing in $R$. The record at a lower threshold is a deterministic function of the record at a higher one. Continue from the recorded site, add the two charged costs and propagate a failed visit as $\infty$. Taking the image of both measures under this function cannot increase their distance.

The [integer check](../checks/verify_records.py) takes $X=2048$, all anchors and all shifts $|D|\le H$ at widths $1,7,16$ and seven thresholds. It compares the ordinary and shortcut records, verifies (4) with integer numerators, compares an incremental count against direct histograms on a subsample, and tests monotonicity and the two distance bounds $0\le V(M,D)\le|D|/H$ throughout. The [exact results](../checks/results/records.txt) give the mean maximum distance and the mean maximum deficit from the upper bound. These can have different maximizing shifts. The finite check stops with an error on an unresolved orbit. It is independent of the limit proof.
