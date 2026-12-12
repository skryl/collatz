# Preserving selected orders across fair pauses

[Fair pairs](CollatzFairPairProof.md) (FP) · [Critical law](CollatzCriticalLaw.md) (CL)

Consider a finite family of shortcut paths on one binary source as in CL §2. At the beginning of an observation the state of label $i$ is $3^{q_i}Z+c_i$, where $q_i$ is its current count, $c_i$ is integral, and $Z$ is the fresh suffix. Each step uses the same fresh bit for all paths, and adds the odd indicator of each path to its count. Two labels are fused when the affine states, including their counts, agree. Fusions persist. For any two labels currently ordered by count, with states $X,3^g X+c$ and count gap $g\ge0$, put $U=|c|/3^g$.

## 1. One pause

Suppose there are at most $N$ labels, all pair offsets $U$ are at most $N^{50}$, and a bounded number of labels are marked. Let $L=\lceil N^{1/5}\rceil$. Draw $J$ uniformly in $[L,2L]\cap\mathbb Z$ independently, and take $J$ fair steps.

**Lemma.** With probability $1-o(1)$ uniformly over the initial data the following hold simultaneously.

* One designated pair with equal counts at the beginning, if specified, is fused at the end.
* For each marked label compared with every label, either they are fused at the end or their count order is strict and the same at both ends. In particular each initial count tie involving a marked label ends fused.

This comparison concerns the endpoints of the pause. It permits crossing during the pause. The marked labels and designated pair may be chosen from the starting data.

**Proof.** Sample $2L$ fair bits independently of $J$. The designated pair fuses by time $L$ with probability $1-o(1)$ by FP (4). The fair contraction in CL §2 gives $\mathbb E\sqrt U\ll N^{25}$ at each time for every pair. A union bound shows that, except on an event of probability $o(1)$, $U\le N^{70}$ for all pairs and all dates. We use the bound only on the prefix where an estimate is made, charging failures separately.

Fix one marked label. Put
$$
      l=\lfloor L/(\log N)^4\rfloor,\qquad
      H=\sqrt L\log N,\qquad h=\sqrt L/\log N .
$$
Counts change over any fixed number of steps on each label by a binomial random variable with parameter $1/2$, since its stride is odd. With probability $1-o(1)$ all centered changes through $2L$ are bounded by $H/4$, and through $l$ by $h/4$, by Hoeffding and the union bound. Thus a label with initial count difference greater than $H$ in absolute value cannot change its order through $2L$. For differences greater than $h$ the order is preserved through $l$.

Among all labels starting within count distance $H$ of the marked label, there are only $O((\log N)^4)$ distinct classes by time $l$ with probability $1-o(1)$. To verify this, split the first $l$ dates into 20 successive intervals as equal in length as possible. At an interval start with $s$ current classes, range at most $3H$, and offsets at most $N^{70}$, sort by count. The expected number $s'$ of classes at the end conditional on this prefix satisfies
$$
                  \mathbb E(s'-1\mid\text{prefix})
                           \ll (H+s\sqrt{\log N})/\sqrt l .
$$
Indeed apply FP (3) to adjacent sorted pairs after $C\log N$ steps of fair contraction. The expected absolute gap by then is at most the initial gap plus $O(\sqrt{\log N})$ by the martingale of signed gaps, and the expected square-root offset is bounded. The sum of initial gaps is at most $3H$. Each separated edge contributes at most one extra class. This is CL §2 at the shorter scale. With failure probability at most $1/\log N$ at each good prefix, Markov gives
$$
                s'\le 1+C'(\log N)^4+N^{-0.08}s
$$
for large $N$. Twenty iterations suffice from at most $N$ labels, and the initial range and offset checks fail at any stage with probability $o(1)$ in total.

Those labels whose initial distance was at most $h$ have range at most $3h$ at time $l$ on the good prefix. Applying the adjacent-pair estimate once more through date $L$ gives expected class count above one at most
$$
                    O((h+(\log N)^{9/2})/\sqrt L)=o(1).
$$
Thus they are all fused to the marked label by date $L$ with probability $1-o(1)$.

There remain only $O((\log N)^4)$ distinct classes at time $l$ to compare with the marked label. For those with initial distance in $(h,H]$ the initial order still holds strictly there. For each take the first subsequent count tie with the marked label through time $2L$, if one occurs. Given the prefix at this tie with offset at most $N^{70}$, the probability of observing a date $J$ at or after the tie before fusion is bounded by
$$
           \frac1{L+1}\left(1+\sum_{r=1}^{2L}
                                C\sqrt{\frac{\log N}r}\right)
                  \ll \sqrt{\frac{\log N}L}
$$
by FP (4) and independence of $J$. Without such a tie no order change is possible. A union bound over these classes and the bounded number of marked labels proves the lemma.

## 2. Repeated use with a tilt

At a prefix with $m\le N$ classes, all offsets at most $N^{30}$, and fixed marked labels, suppose that up to a horizon of at most $N$ further steps we have the following decisions.

* With a tie among distinct classes choose a tied pair. Take a pause conditioned on the conclusions of the lemma. Retain all labels even when classes fuse.
* Without such a tie take one step. Its conditional bit probability may be any number within $.01$ of $1/2$.

One may end this procedure early. At the horizon, either keep going to the end of a last pause or stop steering when fewer than $2L$ steps remain, accounting for a fair final remainder. Below we state the conclusions through the last completed decision. Abort and use fair bits if any pair exceeds $N^{50}$ at a decision time.

The probability of abort is $o(1)$. Indeed at each decision the conditional mean square-root offset after the decision is at most
$$
                      .99\sqrt U+C
$$
for every pair. For single steps this follows from the contraction coefficient
$$
             .51\sqrt{3/2}+.49\sqrt{1/2}<.99 .
$$
For a conditioned pause the initial coefficient is at most $2\chi^L$ by the fair contraction with $\chi=(\sqrt{3/2}+\sqrt{1/2})/2$ and the lower bound $1/2$ on the probability of conditioning. Thus at each numbered decision the expected square-root offset, counted only if the decision is reached, is $O(N^{15})$. The probability of abort is $O(N^3 N^{15-25})$ by Markov and the union bound.

There are at most $m-1$ conditioned pauses since each fuses a designated pair. Their total duration is at most $2mL$. On the space including independent proposed durations, their total log likelihood relative to fair bits with those same uniform proposals is at most $m\log 2$. This follows by multiplying the per-decision likelihoods, conditioning the **joint draw** of duration and bits at each pause. Thus events on the actual bits can be compared using this extended space, or by projection of relative entropy.

In particular, partition the labels at the initial prefix into a fixed number of bins, marking one minimum and one maximum in each bin. On nonabort those same labels remain extrema in their bins at every decision. During a single step a count gap can only change by one and the next decision handles ties. During each completed pause the lemma applies to every comparison involving a marked label, even when marked labels from different bins fuse. If the two marked labels in one bin fuse, that bin collapses by the next completed pause at the latest, provided the procedure continues long enough. Indeed all its counts are then equal, so that any remaining separate class has a tie with a marked label.
