# Natural density and short windows in Lean

Let $T$ halve even integers and send odd $n$ to $(3n+1)/2$. Write $h$ for the limiting proportion of positive integers whose ordinary Collatz orbit reaches 1. The first result establishes that this limit exists. For $X,D\ge1$, let $M_X(D)$ be the fraction of $1\le n\le X$ for which none of the $D$ starts $n,\ldots,n+D-1$ reaches 1. Windows may extend beyond $X$.

**Theorem.** There is a single $h\in(0,1]$ such that
$$
 \frac{\#\{1\le n\le X:n\text{ reaches }1\}}{X}\to h,\qquad
 M_X(D(X))\to 1-h\quad\text{if}\quad
 \log D(X)=o(\sqrt{\log X}).
$$
Moreover $h=1$ if and only if every positive integer reaches 1. The [formal statement](../formal/Collatz/MeanCoverage.lean) uses integer binary logarithms. It applies even to oscillating positive integer widths. The value of $h$ remains open.

Density has precedents. See Valbuena's [Theorem 16](https://doi.org/10.5281/zenodo.23025885) on unions of tail components, [Leen](https://doi.org/10.5281/zenodo.23269488) on fixed targets, and [Petojević and Tamura](https://arxiv.org/abs/2611.39424v1) on invariant sets. Here the argument runs entirely in Lean. It uses the finite progression and merger estimates, a two-scale comparison and a maximum principle. The positive lower bounds enter only in the final identification of $h=1$.

## 1. An approximate averaging identity

Fix $B\ge0$. Allow **every** function $f:\mathbb N\to[0,1]$ with $f(Tn)=f(n)$ for $n\ge B$, including real weights. Use
$$
 F(N)=\frac1N\sum_{n=0}^{N-1} f(n),\qquad
 q(N)=\lfloor\log_2 N\rfloor .
$$
For all large $N$, uniformly in these $f$, put $m=\lfloor N/2\rfloor$. We claim
$$
 \left|F(N)-\tfrac12(F(m)+F(3m))\right|\le q(N)^{-4}.                \tag{1}
$$

Start with $N=2m$ and $m=2^t M$ for positive $M$. Replacing $f(n)$ by $f(Tn)$ costs at most $B/(2m)$. This gives one half of $F(m)$ and one half of the average of $f(3i+2)$ for $0\le i<m$. To compare the latter with $F(3m)$, shift both tests by $t$ steps. Above or at $B2^t$ the shift preserves all labels since $Tn\ge n/2$. The exceptional row contains at most $B2^t/3$ terms, and the full sample at most $B2^t$. By the [progression estimate](CollatzUniformPassage.md) with one ternary digit, the two shifted means differ by at most $D_t(0)$. Including the factor $1/2$, the [total cost](../formal/Collatz/MeanPeriod.lean) is at most
$$
                  \frac{D_t(0)}2+\frac B{3M}+\frac B{2m}.
$$

For general $N$ round $m$ down to $2^tM$ with $M=\lfloor m/2^t\rfloor$. For $0<a\le b$, the elementary [endpoint bound](../formal/Collatz/MeanEndpoint.lean) is $|F(a)-F(b)|\le(b-a)/b$. The endpoints $N,m,3m$ each cost at most $1/M$ when $M>0$. Thus $D_t(0)+(3B+10)/M$ suffices. Take
$$
         k=\left\lfloor\frac{q(N)}{100^{60}+2}\right\rfloor,\qquad
         t=100^{60}k .
$$
Now $M\ge 2^k$ at large ranks, and the [digit bound](../formal/Collatz/PassagePower.lean) gives $D_t(0)=O(k^{-5})$. The [schedule](../formal/Collatz/MeanSchedule.lean) therefore proves [(1)](../formal/Collatz/MeanHarmonic.lean). The large fixed constants only enter the cutoff.

## 2. Oscillation over a factor of two

Let $\delta_t$ be the fraction in a full binary period of length $2^t$ for which the two neighboring starts have yet to merge with equal odd counts by step $t$. The [finite comparison](../formal/Collatz/MeanPairs.lean) is
$$
          |F(2N)-F(N)|\le (B+1)2^t/N+2\delta_t .
$$
Indeed $f(2n)=f(n)$ above the threshold, and the two terms from $2n,2n+1$ agree if the paths merge while still above the threshold. Discard a low initial segment and a final partial period. Counting bad pairs over all residues bounds the bad even starts, at cost at most twice the full proportion.

The [merger bound](../formal/Collatz/BlockTail.lean) gives $\delta_t\ll1/\sqrt t$. First choose $t$ large, then take $N$ large. Thus doubling changes $F$ by $o(1)$. Equation (1) at $2N$ now gives $F(3N)-F(N)=o(1)$ too. Both estimates are uniform, and telescoping extends them to each fixed power of two or three.

For any $\varepsilon>0$ there are [powers](../formal/Collatz/MeanPowers.lean) $u<v$ of these respective bases in some order with $v/u\le1+\varepsilon$. Place sufficiently many distinct $3^j/2^{q(3^j)}$ into bins of width at most $\varepsilon$ in $[1,2)$. Two in the same bin yield the required ratio. For $N\le m\le2N$ choose the first $i$ with $v^iN\ge u^im$. Since $(v/u)^u\ge(1+1/u)^u\ge2$, this takes at most $u$ steps and
$$
           u^im\le v^iN\le(1+\varepsilon)u^im.
$$
Compare $F(m)$ to $F(u^im)$, then to $F(v^iN)$ by the endpoint bound, then to $F(N)$. Only finitely many multipliers are needed for this $\varepsilon$. The [oscillation](../formal/Collatz/MeanFlat.lean) on $[N,2N]$ thus tends to zero uniformly in $f$.

## 3. A maximum principle on the entire tail

Fix sufficiently large $N$ and $\varepsilon>0$. On $n\ge N$ consider
$$
                    G(n)=F(n)+1/q(n)-\varepsilon q(n).
$$
It tends to $-\infty$ and attains a maximum. For $n\ge2N$, the two children $\lfloor n/2\rfloor$ and $3\lfloor n/2\rfloor$ have ranks $q-1$ and at most $q+1$, where $q=q(n)$. Both are in the tail. The average of the linear penalties is at least $-\varepsilon q$. The reciprocal terms gain at least
$$
       \frac12\left(\frac1{q-1}+\frac1{q+1}\right)-\frac1q
       =\frac1{q(q^2-1)}>\frac1{q^4}.
$$
By (1), at least one child has larger $G$. Thus a maximum lies in $[N,2N)$. To bound $F(n)$ for any given $n\ge N$, choose $\varepsilon=1/q(n)^2$, cancelling the extra terms at that point. The [tail bound](../formal/Collatz/MeanMaximum.lean) reads
$$
               F(n)\le\max_{N\le m<2N} F(m)+1/q(N).
$$
Apply the same argument to $1-F$. The preceding octave estimate now gives a [uniform Cauchy bound](../formal/Collatz/MeanLimit.lean). Every label has a mean, with a convergence cutoff depending only on $B$ and the requested accuracy. For a set of positive integers the count through $N$ divided by $N$ differs from its zero-based indicator average by at most $1/N$.

## 4. Consequences for windows and first landings

Visiting a fixed target $b$ in ordinary time is unchanged by a shortcut step from $n>b$. The skipped value on an odd step is $3n+1>b$. Hence every such [target has a density](../formal/Collatz/MeanApplication.lean). For $b=1$, let $H_X$ be the visiting fraction and $h$ its limit. A miss implies a failing anchor. Conversely, if a failing anchor is in a balanced merger of its whole window then all starts there fail. Taking $q=q(X)\ge1$, a sample of size $X$ fits into at most two binary periods of length $2^q$. The [block tail estimate](../formal/Collatz/BlockTail.lean) gives the [finite comparison](../formal/Collatz/MeanWindows.lean)
$$
         0\le 1-H_X-M_X(D)\le K\frac{1+q(D)}{\sqrt q}.
$$
This proves the stated limit. [Positive predecessor density](CollatzFormalReduction.md) gives $h>0$, and $1-h>0$ if a counterexample exists. For $\log D$ comparable to $\sqrt{\log X}$ this comparison alone leaves an error of constant order.

For a second application, consider first entry into $[1,2^R]$ under $T$. For any set $A$ of landing sites the event of either never entering or first entering in $A$ is invariant above $2^R$. Its density $b_R(A)$ exists, with convergence uniform over $A$ for each fixed $R$. Taking limits in the [finite deadline bound](CollatzUniformPassage.md) gives, for any $c>1$,
$$
       b_R(A)\le K_c c^R\big(0.9659067^R+|A|2^{-R}\big)\qquad(R\ge8).
$$

If $P$ is invariant under $T$ at every positive integer, let $h_P$ be its density and $\ell_R$ the density of first landing in $P\cap[1,2^R]$. Every such landing starts from $P$. A start in $P$ missed by this count must avoid the entire barrier forever. The [checked estimate](../formal/Collatz/MeanLanding.lean) for every $r>0.9659067$ is
$$
           0\le h_P-\ell_R\le K_r r^R \qquad(R\ge0).
$$
The constant works simultaneously for every $P$. This controls the part of the density invisible below a barrier. It leaves open the limiting mass of landing sites that fail to reach 1.

The [independent checks](../checks/verify_means.py) include the rank identity, close powers, and the worst recurrence error over all first-landing tests for 150 finite distributions. See [recorded output](../checks/results/means.txt) and the [Lean audit](../formal/Audit.lean).
