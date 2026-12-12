# Counting endpoints and odd inputs on every interval

A [stronger bound](CollatzTranslatedBarrier.md) gives $O(1.9314502^k)$ joint images for every $14t\ge158k$ in Lean, uniformly in the translate. The explicit estimates below are also useful at finite ranks.

[Finite inverse tests, §13](CollatzFiniteTraces.md) · [Translated intervals in Lean](../formal/Collatz/TraceTranslated.lean) · [Initial intervals in Lean](../formal/Collatz/TraceEntropy.lean) · [Audit](../formal/Audit.lean)

## 1. What the estimate controls

Use the shortcut map $T(2m)=m$, $T(2m+1)=3m+2$. Write $Q_t(n)$ for the number of odd inputs in the first $t$ steps. For any nonnegative integers $s,k,t$, put
$$
  J_t(s,k)=\{(T^t n,Q_t(n)): s\le n<s+2^k\},\qquad
  I_t(X)=\{T^t n:1\le n\le X\}.
$$
Let $p=\log_3 2$ and $H=-p\log_2 p-(1-p)\log_2(1-p)=0.9499555271\ldots$. This is the exponent from a complete binary period at the threshold where the linear multiplier is one.

**Theorem 1.** Whenever $b$ is a nonnegative integer, $bk\le t$ and $k+8\le 8\cdot2^b$,
$$
                   |J_t(s,k)|\le64\cdot 2^{Hk}.                   \tag{1}
$$
For every $b\ge1$ and $t\ge bk$ one also has
$$
               |J_t(s,k)|\le64\cdot 2^{(H+1/(2(2^b-1)))k}.       \tag{2}
$$
Thus any exponent above $H$ is available at linear time. For $L(0)=0$ and $L(k)=k(1+\lfloor\log_2 k\rfloor)$ at $k>0$, both (1) and
$$
                     |I_t(2^k)|\le16\cdot2^{Hk}                   \tag{3}
$$
hold for $t\ge L(k)$. The [alternative linear estimates](../formal/Collatz/TraceImage.lean) use rational tilts. In particular $t\ge12k$ gives $|I_t(2^k)|\le49\cdot 2^{.94995573k}$.

These are upper bounds. No optimality of $H$ for image counts is asserted. Counting one binary period on simple orbits goes back to the arguments of [Valbuena](https://doi.org/10.5281/zenodo.23025885) and [Weaver, §5.1](https://rstation.ai/problems/collatz/papers/176/v1). Here the translated bound keeps the odd count as part of the output, allows different paths to coalesce, and has an explicit time and multiplicative constant. The proof uses neither a convergence assumption nor the [paper estimates for longer barriers](CollatzStrongBarrier.md).

## 2. The cost of large odd counts

For $0\le R\le k$, the number of $n$ in the translated interval with $2\cdot3^{Q_k(n)}\ge 2^R$ is at most
$$
                       2\cdot 2^{Hk+(k-R)/2}.                    \tag{4}
$$
Set $u=\log_3(p/(1-p))$. From $3^5\le2^8$ and $2^{19}\le3^{12}$ one gets $5/8\le p\le12/19$, so $5/3\le3^u\le12/7$ and $0\le u\le1/2$. Direct substitution gives $1+3^u=2^{H+u}$. Over the interval the first $k$ parities enumerate all binary words once, since each lift of a word has precisely one continuation with each next parity. Hence the sum of $3^{uQ_k(n)}$ is $2^{(H+u)k}$. Each qualifying term is at least $2^{uR}/2$, which gives (4). We will use $9/10\le H<1$. For the lower bound, $2^{H-1/2}\ge4/3\ge2^{2/5}$. Strictness in the upper bound follows from $p\ne1/2$.

Write $q=Q_k(n)$. The elementary affine bounds give
$$
         3^q n\le 2^k T^k n\le 3^q(n+2^k).
$$
For a fixed $q$ with $2\cdot3^q\le2^i$ all possible $T^k n$ fit in the interval of $2^i$ integers starting at $\lceil 3^q s/2^k\rceil$. At most one $q$ has $2^{i-1}<2\cdot3^q\le2^i$. Its contribution to the final odd count simply adds $q$ to the count in the remaining steps. Consequently if all rank-$i$ intervals have at most $K2^{Hi}$ possible pairs after another $t'$ steps, for every $i\le R$, the labels with $2\cdot3^q\le2^R$ account for at most
$$
                        \sum_{i=1}^R K2^{Hi}\le4K2^{HR}.           \tag{5}
$$
The geometric sum prevents a factor of $k$ at each stage.

## 3. Paying for all the remaining steps

We prove inductively on $b$ the stronger assertion
$$
 |J_t(s,k)|\le64\cdot2^{Hk+g/2}
 \quad\text{if}\quad bk\le t,\quad k+g+8\le2^b(g+8),             \tag{6}
$$
for every integer $g\ge0$. For $k<g+8$ the trivial bound $2^k$ suffices. This includes the base $b=0$.

Otherwise spend $k$ steps. Set $R=k-g-8$ and $g'=2g+8$. The large counts in (4) cost at most $32\cdot2^{Hk+g/2}$. For each $i\le R$ we have $(b-1)i\le t-k$ and
$$
                   i+g'+8\le k+g+8\le2^{b-1}(g'+8).
$$
Use the induction hypothesis and (5) with $K=64\cdot2^{g'/2}$. This costs at most another $32\cdot2^{Hk+g/2}$ since
$$
            Hk+g/2-HR-g'/2=(H-1/2)(g+8)\ge3.
$$
This proves (6). Take $g=0$ for (1) or $g=\lfloor k/(2^b-1)\rfloor$ for (2).

For (3) the smaller endpoints lie directly in $[1,2^R]$. This avoids the geometric sum. Use the analogous induction with $g+1$ in place of $g+8$, constant 16 and next parameter $2g+1$. For $k\ge g+1$ large endpoints cost at most $4\cdot2^{Hk+g/2}$. The smaller ones cost at most $12\cdot2^{Hk+g/2}$ since $2^{(H-1/2)(g+1)}\ge4/3$. For $k<g+1$ take $R=0$, paying for at most one small endpoint. Then start at $g=0$ with $b=1+\lfloor\log_2 k\rfloor$ for $k>0$. Rank zero is immediate.

## 4. Consequences for finite searches

* All periodic points in $[s,s+2^k)$ together number at most $64\cdot2^{Hk}$. Inside $[1,2^k]$ the bound is $16\cdot2^{Hk}$. A common iterate is injective on them, since equality persists forward to a simultaneous return. Any family of points on pairwise disjoint forward trajectories also satisfies the bounds.
* A simple finite segment has at most $64\cdot2^{Hk}+L(k)$ visits to any translated interval of $2^k$ consecutive integers. Discard the last $L(k)$ positions to ensure their images remain on the segment. The earlier positions have distinct images.
* Suppose $A\subseteq[1,2^k]$ is the set explored by a forward search with seeds $S$. It suffices that every $x\in A\setminus S$ has a direct predecessor in $A$. Then $|A|\le16\cdot2^{Hk}+L(k)|S|$. Follow predecessors up to $L(k)$ times. Each point is either at depth less than $L(k)$ from a seed or belongs to the image in (3). The search may merge paths and include cycles.
* In the [compressed equivalence](CollatzFiniteTraces.md), choose $t=L(k+2)$ on $2^k\le M<2^{k+1}$. Both the number of retained values and the depth $m(M)$ of the recurrence are at most
$$
        |I_t(2^{k+2})|+t\lfloor\sqrt{2^{k+1}}\rfloor
             \le192\cdot2^{Hk}.                                   \tag{7}
$$
Indeed $t\le(k+2)^2\le64\cdot2^{2k/5}$, so the second term costs at most $128\cdot2^{Hk}$. The first term costs at most $64\cdot2^{Hk}$ by (3). The stability comparison still uses the doubled depth $2m(M)$. Neither the number of targets nor the depth alone is a bound on the full computational cost. At small ranks the original candidate count can be a better numerical bound. The comparisons required for universal convergence remain open.

The [independent checker](../checks/verify_images.py) compares direct iteration with lifting the low bits for 163,835 starts, including translates near $2^{137}$. At $k=14,s=1$, the 16,384 starts give 5,425 pairs after 14 steps and 2,553 after 28. Dropping the odd-count labels leaves 1,693 distinct endpoints. It also checks 1,830 binomial sums, 28,769 transitions of (6), and the resource calculation in (7). [Output](../checks/results/images.txt)

## 5. A finite search with a prescribed ceiling

Here is a paper application of the estimates with a [small implementation](../checks/verify_images.py). Given $2\le X\le Y$, seek a descent below each $u=2,\ldots,X$. First screen each $u$ by its first $k=1+\lfloor\log_2 u\rfloor$ iterates. A seed passes if all of these are at least $u$. Only the subsequent graph search has ceiling $Y$.

One can generate the seeds without scanning all $X$ starts. At precision $i\le k$ a surviving prefix must satisfy
$$
     2^i\le 3^{Q_i(u)}(1+2^i/u)\le 3^{Q_i(u)+1}.
$$
The count $Q_i$ depends only on the low $i$ bits. Lift one bit at a time, keep only residues satisfying this necessary condition, and perform the full screen on residues of bit length $i$ up to $X$. As in (4), tilt by $v=\log_3(p/(1-p))$. This time the prefactor is $3^v$ in place of $2^v$, still at most two. Thus $O(2^{Hi})$ residues survive at level $i$. The number of trials over all levels is $O(X^H)$, and each needs polynomially many bit operations in $1+\log X$.

Process the resulting seeds in increasing order. Follow each shortcut path until it drops below its seed, joins a previously cleared path, exceeds $Y$, or repeats. In the first two cases mark the new path as cleared. A drop leads to a smaller start already known to converge by induction. A previous path has also been justified. An exit stops the test with an unresolved result. A repetition before any other stop exhibits a cycle above one. If every seed clears, every start through $X$ converges.

All vertices explored within the ceiling satisfy the third bound of §4 with $2^k$ rounded up from $Y$. With a balanced dictionary, the search uses $O(Y^H(1+\log Y)^{O(1)})$ bit operations and space, including the initial screening. This bounds the cost **with the specified stopping rules**. There is no guarantee that a particular ceiling suffices.

For $X=262{,}144$ the screen leaves 8,395 seeds. At ceiling $X$ the search exits on the path from 1,819. At ceiling $2^{40}$ it clears all seeds, visiting 98,412 distinct vertices during the graph search. The example checks the seed list separately by exhaustive screening, outside the stated running time. The proof of the image bounds and the finite-set counting lemma is in Lean. The search implementation and its complexity analysis are separate.
