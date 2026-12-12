# Coding the equal-count meeting relation

Use $P_z(j)=(Q_j(z),T^j z)$, its meeting relation $\sim$, and the residual limit $R$ from [the limit theorem](CollatzResidualLimit.md), abbreviated RL. Thus $z\sim z'$ means equality of the pairs at some two times, possibly different. If this occurs the time difference is unique. Our other input is the [excursion estimate](CollatzExcursions.md).

Write $K$ for prefix-free Kolmogorov complexity for a fixed universal machine, and $R{\upharpoonright}n$ for the initial $n$ binary fractional digits, using terminating expansions for dyadic rationals. We prove
$$
                  K(R{\upharpoonright}n)\le .459484\,n+O(\log(2+n)).    \tag{1}
$$
Moreover, on $[1,N]$ the entire table of decisions $z\sim z'$ and the exact integer lag on every affirmative answer can be recovered from
$$
                       .918968\log_2 N+O(\log\log(4+N))               \tag{2}
$$
bits of one fixed right-computably enumerable real of the same Turing degree as $R$. This second real is specified by the counts of equivalence classes visible at successive scales. For recovering the relation directly from $R$, RL §7 gives a larger bit budget. No time bounds or decision procedure without the extra information are claimed. The numerical exponents use ineffective implied constants.

## 1. Marks and their weights

Put $A=.918968$, $B=.355$, $\alpha=\log_2 3$, and $D_j=\alpha Q_j-j$. We use the full-path bound of [Excursions](CollatzExcursions.md) (8). Among the starts in $[0,2^r)$ at most
$$
                            O(2^{Ar+BG})                            \tag{3}
$$
satisfy $D_i\ge-G$ at every $0\le i\le\ell$ for $\ell=\lfloor1.749r\rfloor$ and $G\ge0$.

Mark $1$. Mark $v>1$ if it does not reach $[1,v/2]$ within $\lceil2\log_2 v\rceil$ shortcut steps. Denote the first mark from $n$ by $Z(n)$ and its first visit time by $j(n)$. Then
$$
                        Z(n)\le n,\qquad j(n)\ll (1+\log n)^2.        \tag{4}
$$
Indeed from an unmarked $v$ descend to $[1,v/2]$, stopping earlier at a mark. Any state $w>v$ encountered before descent is itself unmarked because its remaining path to that descent is already sufficient. Iterate from the smaller state, at most $1+\log_2 n$ times. All these tests are decidable with finite integer arithmetic.

Write $I_k=[2^k,2^{k+1})\cap\mathbb N$, for $k\ge0$. We have
$$
 \#\{z\in I_y:z\text{ marked}\}\ll 2^{Ay},\qquad
 \sum_{Z(n)\ge2^y}n^{-2}\ll 2^{(A-2)y}.                \tag{5}
$$
To see both assertions at once take $y$ large. Necessarily $n\in I_k$ for $k\ge y$. The total sum at $k>1.1y$ is $O(2^{-1.1y})$, smaller than $O(2^{(A-2)y})$, so consider $y\le k\le1.1y$. At every time before the first mark the state is at least $2^y$ by (4) applied from that state. After reaching the mark the state stays above $2^{y-1}$ for at least $2y$ more steps. Set $r=k+1$, $G=r-y+2$. Then $\ell\le1.749r<2y$ for large $y$. Use the relative error at each odd input along this initial segment. In detail,
$$
 0\le\log_2(T^\ell n/n)-D_\ell
    =\sum_{\substack{0\le i<\ell\\ T^i n\ {\rm odd}}}
       \log_2\!\left(1+\frac{1}{3T^i n}\right)
                   \ll \ell\,2^{-y}<1.
$$
The same calculation holds at every $i\le\ell$. The bounds $T^i n>2^{y-1}$ and $n<2^r$ give $D_i\ge-G$ throughout.

Use (3) at $k=y$ to bound the marked starts themselves. For the weighted estimate sum (3) times $2^{-2k}$ in the stated range. The geometric ratio is $2^{A+B-2}<1$, proving (5).


## 2. The second real

Let $M_k$ count distinct $\sim$ classes meeting $[1,2^k]$, and $G_k$ the number of distinct pairs $P_z(4(k+1)^2)$ for $z\in[1,2^k]$. By definition $M_k\le G_k$. By the descent rounds in (4), $j(z)\le 2k(k+1)$ on this same interval. Once the triple
$$
                          (Z(z), j(z), Q_{j(z)}(z))
$$
is known, the pair at every later time is determined. By (5) and the two bounded clock coordinates,
$$
                         G_k\ll (1+k)^{O(1)}2^{Ak}.                \tag{6}
$$
Define
$$
                          C=\sum_{k\ge0}
                             \frac{M_k}{G_k(k+1)(k+2)}.
$$
An oracle for $\sim$ computes this real by summing finitely many terms and using the telescoping tail bound. Conversely, $C$ has a computable decreasing sequence of rational upper approximations. For the first finitely many terms refine the equivalence classes by merging on finding witnesses, always making all identifications already known at time $4(k+1)^2$. Bound the remaining tail by the sum of its telescoping weights. Increase the number of terms and the witness search depth without limit. The upper approximations decrease to $C$ since each finite partition eventually stabilizes.

Fix $k=\lceil\log_2 N\rceil$. One approximation to $C$ with error at most $1/(4G_k(k+1)(k+2))$ suffices. Subtract this tolerance as a lower bound and search until the upper approximation includes term $k$ and is within $1/(G_k(k+1)(k+2))$ of the lower bound. A further merger at $k$ would violate that bound, so the partition is final. Lags are recovered by finite search on the affirmative answers. By (6) this proves (2). RL §6 gives the degree equality. In particular the complexity of the whole table of size $2^k$ is at most $Ak+O(\log(2+k))$, including a self-delimiting code for $k$.

## 3. A bound on all large and small changes of the residual approximation

For $z\ge1$ let $L_z$ be the open set of launch times in RL §2 with Haar measure $\mu(L_z)\ll z^{-2}$. Recall RL (7). Use one vertex for each nonempty finite group of starts in $I_k$ having the same triple from §2, keeping distinct octaves separate. Each group is computable and all its members meet with lag zero. Initially assign the vertex the union of $L_z$ over its members, of weight equal to the measure of the union.

Enumerate the proofs of convergence to 1 and all the meeting witnesses among these vertices. A known merger combines two current pieces by the translated union of their sets with the witnessed lag, using the same convention as RL (7). Remove any piece proved to reach 1. In doing this, keep the evidence and also remove any piece later joining a removed piece. Each stage uses finitely many operations and leaves the other vertices untouched. Write $R_i$ for the sum of weights after $i$ stages. Then $R_i$ are uniformly computable reals. Indeed finite unions in any finite collection of vertices can be approximated to any accuracy by RL (5), with shifts accounted for exactly. The untouched vertices have an effective tail by $\mu(L_z)\le18/(z+5/2)^2$ from RL (4). The sequence decreases to $R$ by RL (7), since every finite subcollection is eventually classified correctly and any remaining vertices can change the answer by at most the sum of their initial weights.

For $0<e\le1$ define
$$
                      F_e=\sum_{\text{initial vertices }v}
                                       \min(e,W_v)
$$
where $W_v$ denotes initial weight. The analogous sum over current pieces loses at least $\min(e,d)$ whenever the actual total drops by $d$ in one merger or removal. For a merger of weights $x,y$ to $x+y-d$, here $0\le d\le\min(x,y)$. If both $x,y\le e$ the loss is at least $d$. If $x\ge e$ the loss is $\min(y,e)$, and similarly for $y\ge e$. Removals are immediate. By subadditivity,
$$
                      \sum_{i\ge1}\min(e,R_{i-1}-R_i)\le F_e.       \tag{7}
$$


Put $e=2^{-n}$ and $y=\lfloor n/2\rfloor$. For vertices in octaves $k>n$ use the total untouched mass bound $O(2^{-n})$. For all vertices with first mark at least $2^y$ use the second part of (5). Among the remaining vertices there are at most $(1+n)^{O(1)}2^{Ay}$ choices by the first part of (5) and the bounds on the two clock coordinates. Each costs at most $e$. Thus
$$
                        2^n F_e\ll (1+n)^{O(1)}2^{An/2}.           \tag{8}
$$

Finally use computable rational upper approximations to $R_i$ within $2^{-i}$, taking running minima. Their drops $d_i$ satisfy $d_i\le R_{i-1}-R_i+2^{1-i}$. By (7) this gives
$$
                 \sum_{i\ge1}\min(e,d_i)\le F_e+O((1+n)e).
$$
The number of distinct dyadic intervals of length $e$ visited by this monotone rational sequence is $O(1+e^{-1}\sum_i\min(e,d_i))$. Indeed a drop larger than $e$ begins a new run, and a run of smaller drops visits at most two intervals plus its length divided by $e$. For a nondyadic limit $R$, a program can identify its interval given $n$ and the ordinal of that interval among the visited ones. Use a self-delimiting code for $n$ and a fixed-length code for the ordinal using the bound (8), absorbing fixed program constants and the polynomial factor into $O(\log(2+n))$ extra bits. A dyadic $R$ needs only $O(\log(2+n))$ bits. This proves (1).
