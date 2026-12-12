# Elementary pair and block estimates for the merger argument

This appendix supplies the fair-bit estimates used in the [early merger proof](CollatzFusionProbability.md). The pair estimates are due to [David Leen, *Exact rates in Collatz synchronization*, Section 2](https://doi.org/10.5281/zenodo.23268751). The block bound is due to [Jivatmanx](https://github.com/Jivatmanx/open-math-agents/blob/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf). We give the details to make the early merger theorem checkable without assuming either paper. The pair proof uses a bounded correction to the offset moment at successive moves. For the block proof we use two further sorting steps after [Weaver's stopped-slope reduction](https://rstation.ai/problems/collatz/papers/124). The stationary classification in the separate critical law and the density inputs for applications are outside the scope of this appendix.

## 1. Fair evolution of a pair

Let $T(x)=x/2$ for even inputs and $(3x+1)/2$ for odd inputs. The anchor is uniform modulo every power of two. All unmarked logarithms are natural. After $j$ steps, writing the anchor as $n_0+2^jZ$ for its known low residue $n_0$, each endpoint has the form $3^{q_i}Z+b_i$ where $q_i$ is its current odd count and $b_i$ is an integer fixed by the residue. This follows by induction, with each next step removing one binary bit and preserving an odd coefficient. After each revealed binary prefix every member has a fresh fair next parity, since its endpoint is an affine function of the remaining binary digits with odd slope. This remains true at any finite stopping time by partitioning into the prefix cylinders at which it stops.

Order two members by their accumulated counts of odd inputs. Write their endpoints as $x,3^k x+c$ with count gap $k\ge0$ and $c\in\mathbb Z$. Set $z=c/3^k$, retaining the sign. In particular $c$ is a prefix-measurable integer by cancellation of the common suffix. Break count ties by taking the current ordering. Stop at absorption $(k,c)=(0,0)$, or keep this state thereafter. Denote the time until absorption by $A$. The following table lists the updated $(k',z')$ in terms of the parity of the lower-count member. It follows directly by applying the two shortcut branches. In the last entry the ordering reverses.

$$
\begin{array}{c|c|c}
 &x\text{ even}&x\text{ odd}\\ \hline
 c\text{ even}&(k,z/2)&(k,3z/2+(3^{-k}-1)/2)\\
 c\text{ odd},\ k>0&(k+1,z/2+3^{-k-1}/2)&(k-1,3z/2-1/2)\\
 c\text{ odd},\ k=0&(1,z/2+1/6)&(1,-z/2+1/6)
\end{array}
$$

For $k>0$ a **segment** consists of the steps from a given state through the next change in $k$. Write $\nu_2$ for the 2-adic valuation, allowing $\nu_2(0)=\infty$. The mean length of a segment is at most
$$
             w(k)=2+\nu_2(3^k-1),\qquad
             \sum_{i=1}^h w(i)\le 4.5h.                           \tag{1}
$$
Indeed, while $c$ is even the updates of $c$ are $c/2$ or $(3c+1-3^k)/2$. For $\nu_2(c)$ below $v=\nu_2(3^k-1)$, both updates decrease it by one. At or above $v$, at least one update gives valuation $v-1$. Hence there are at most two steps on average to leave that upper region, followed by at most $v-1$ further holds and one move. Factoring $3^k-1$ by repeated squaring gives $v=1$ at odd $k$ and $v=2+\nu_2(k)$ at even $k$. Summing proves (1).

At positive levels the successive moves form a simple symmetric walk stopped at zero. The moving bit is fresh because whether a step moves is decided by the prefix before that bit. In particular every excursion returns almost surely by one-dimensional recurrence and the holding bound.

## 2. A bound on visits to zero before absorption

Observe the pair at successive epochs, using a whole segment as one transition at positive levels and a single step at level zero. Denote $r=9/10$ and put $W(k,z)=r^k\sqrt{|z|}$. At each original positive-level step the conditional expectation of the new $W$ is at most $W+r^{k-1}$. Indeed the multiplicative coefficient in the two positive-level rows of the table is bounded respectively by
$$
 \frac{1/\sqrt2+\sqrt{3/2}}{2}<1,\qquad
 \frac{r/\sqrt2+\sqrt{3/2}/r}{2}<1.
$$
The remainder follows by subadditivity of the square root. The expected increase over a segment starting at level $k$ is at most $w(k)r^{k-1}$. This follows by first stopping after a bounded number of steps, summing the conditional inequalities, then using (1) and Fatou's lemma.

The correction
$$
          f(k)=2\sum_{j\ge1}\min(k,j)\,w(j)r^{j-1}
$$
is bounded, nonnegative and vanishes at zero. Its drop in expectation at a move from $k>0$ is $w(k)r^{k-1}$ by the second difference of $\min(k,j)$. Thus $V=W+f$ has nonpositive expected increment at every positive-level epoch. At a nonabsorbed level-zero epoch its next conditional expectation is at most $\chi V+C$ for some absolute $C$ and $\chi=(1/\sqrt2+\sqrt{3/2})/2<1$, by both applicable rows of the table. Choose an integer $B$ large enough that the expected decrease is at least one whenever $k=0$ and $|c|>B$.

The expected number of epochs with $k=0$, $0<|c|\le B$ is bounded by an absolute constant from every starting state. To see this, each such state admits a finite word of parity choices that absorbs the pair. Each digit specifies parity at the current lower-count base, including after reordering. For even $c$ use an even base to divide $c$ by two. For odd $|c|>1$ the base words $01$ when $c\equiv3\bmod4$ and $11$ when $c\equiv1\bmod4$ return to level zero with offsets $(3c-1)/4$ and $-(3c+1)/4$ respectively, strictly reducing magnitude. Offsets $1,-1$ are absorbed by $001,101$ respectively. These identities follow from the table. Let $b$ bound all selected word lengths for the finite set. Starting at its first visit, absorption occurs within the next $b$ epochs with conditional probability at least $2^{-b}$, since each epoch lasts at least one step. For a trial started at epoch $i$ count visits in $[i,i+b)$ and, if necessary, try again at the next visit at or after $i+b$. These trials cover at most $b$ visits each and their number has a geometric upper tail.

Let $J$ count all nonabsorbed zero-level epochs. Sum the drift inequalities for $V$ over a bounded number of epochs. The expected number of large-offset zero-level epochs is at most the initial $V$ plus $C$ times the expected number of small nonzero visits. Use nonnegativity of $V$ and then monotone convergence. This proves
$$
                      \mathbb E J\le C'(1+\sqrt{|z|}).            \tag{2}
$$
In particular absorption occurs almost surely since each positive excursion returns almost surely.

## 3. The uniform pair bound

Stop an excursion of the fair walk from $s>0$ at 0 or $H$, where $H>s$. It hits $H$ with probability $s/H$. Its expected number of visits to $i$ before exit is
$$
          \frac{2\min(s,i)(H-\max(s,i))}{H}\le2s
          \qquad(1\le i<H).
$$
Both formulas follow from the elementary difference equation on $[0,H]$ with the two boundary values, and a unit source at $i$ for the visit formula. By (1), the expected duration through exit in original shortcut steps is at most $9sH$.

Apply this to the initial excursion, if any, and to each excursion from 1 after a zero-level departure. Stop at absorption or reaching $H$ for the first time. The probability of reaching $H$ before absorption is at most $(k+\mathbb E J)/H$, and the expected truncated time is at most $9H(k+\mathbb E J)+\mathbb E J$. These follow by summing over excursion starts using their conditional bounds. Choose $H=\lceil\sqrt t\rceil$ and apply Markov's inequality, using the trivial bound if $k\ge H$. By (2), for $t\ge1$,
$$
            \Pr_{k,c}(A>t)\le C\frac{1+k+\sqrt{|c|/3^k}}{\sqrt t}.    \tag{3}
$$

At $k=0$ the stronger form is
$$
            \Pr_{0,c}(A>t)\le C\sqrt{\frac{1+\log(1+|c|)}t}.          \tag{4}
$$
Indeed the table gives $\mathbb E(\sqrt{|z'|}\mid k,c)\le\chi\sqrt{|z|}+1$ for every state. After $b=\lceil C_1(1+\log(1+|c|))\rceil$ steps with $C_1$ sufficiently large the square-root moment is bounded, and the expected gap is at most $\sqrt b$ because the squared gap increases by at most one in conditional expectation. Use (3) over the remaining time if $t\ge2b$ and the trivial bound otherwise. This proves all pair bounds used in the early merger theorem.

## 4. The fair upper tail for a block

Let $K_s$ be the number of distinct pairs of endpoint and odd count among $D$ consecutive starts after $s$ steps. Write $T_D=\inf\{s:K_s=1\}$. Put $M=\lceil100\log(D+1)\rceil$. For each start stop at the first time $j$ its slope $\lambda_j=3^{q_j}/2^j$ is at most $1/D$, with $q_j$ its count. A miss at $M$ implies $q_M>0.6M$, so the expected number of misses is at most $D e^{-0.02M}\le1$. At each stop the slope lies in $(1/(2D),1/D]$, determining at most one count for that $j$. The affine intercept is at most $j/2$ because it is a sum of at most $j$ terms $\lambda_j/(2\lambda_l)$ at a record minimum. On a common integer lift the endpoints from that time span length at most $1+j/2$. Equality persists, hence $\mathbb E K_M=O(M^2)$.

Take $s\ge M$ and retain one representative per class at time $s$. At the current time denote by $\lambda_i,F_i$ the slope and intercept on the initial input $n+i$ for a retained representative. Put $U_i=D\lambda_i+F_i$. At time $s$, $U_i+1\le (3/2)^s(D+1)$ by one-step induction. Since $U_i$ updates as $(3^eU_i+e)/2$ with $e$ a fair parity, its square-root moment contracts with factor $\chi$ and additive constant one. Thus at time $10s$, conditionally on the prefix at $s$,
$$
                   \mathbb E \sum_i\sqrt{U_i}\le C K_s .
$$
Here $9|\log\chi|>\tfrac12(\log(3/2)+1/100)$ absorbs the initial size. At time $10s$ sort the retained representatives by current count. Across adjacent edges the sum of gaps is at most $10s$, and the normalized offset of each pair is at most the sum of its two $U_i$ by cancellation of the anchor term. Applying (3) conditionally to these edges gives, for $u>10s$,
$$
             \mathbb E(K_u-1)\le
                \frac{C(s+\mathbb E K_s)}{\sqrt{u-10s}}.             \tag{5}
$$
Indeed deleting the edges still unfused splits the list into at most one more piece than the number deleted, and each piece is a single class.

First use (5) from $M$ to $11M$, then from $11M$ to $121M$. This gives $\mathbb E K_{11M}=O(M^{3/2})$ and $\mathbb E K_{121M}=O(M)$. A final application from $121M$ to $N\ge2420M$ gives
$$
           \Pr(T_D>N)\le\mathbb E(K_N-1)
                        \ll(1+\log D)/\sqrt N .
$$
For smaller $N$ the same probability bound follows by increasing the constant. This supplies the sharp-order upper tail used in Section 6 of the companion proof.
