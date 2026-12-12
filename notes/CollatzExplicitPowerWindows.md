# An explicit power gain for locating fast Collatz runs

Use the ordinary Collatz map $C$ and the shortcut map $T$, where the odd input maps to $3n+1$ under $C$ and to $(3n+1)/2$ under $T$. Write $\tau(n)$ for the first time $C$ reaches 1, with value infinity on failure. Put $\alpha=\log_2 3$. Unmarked logarithms are natural.

**Theorem.** There exist absolute $b,c,\kappa,A>0$ such that the following holds for every sufficiently large integer $K$ and every real $X\ge2^{3K}$. Let $q$ be the largest convergent denominator of $\alpha$ at most $\kappa K$. The interval
$$
                         (X,\ X+AX/q^{1.059}]
$$
contains at least $2^{cK}$ pairwise disjoint runs of $\lfloor\exp(b\sqrt K)\rfloor$ consecutive positive integers. At a single ordinary time $h\le\log_2 X+K$, every member of every selected run first reaches 1.

This gives width $O(X/K^{1.059})$ on infinitely many budgets, including $K=\lceil q_0/\kappa\rceil$ for convergent denominators $q_0$. At all large budgets the 2018 two-logarithm bound gives width $O(X/K^{1.059/4.116201})$, in particular $O(X/K^{0.257})$. With Chudnovsky's preprint the same conclusion holds for each exponent below $1.059/2=0.5295$. In fact $\|m\alpha\|\gg m^{-\nu}$ implies $q\gg K^{1/\nu}$ because the next denominator exceeds $\kappa K$. Taking $K=\lfloor0.1\log_2 X\rfloor$ gives the corresponding widths in powers of $\log X$ with first arrival by $1.1\log_2 X$. [2018 estimate, Theorem 1](https://www.chebsbornik.ru/jour/article/download/422/362) · [Chudnovsky, Theorem 11.1](https://arxiv.org/abs/2610.28079)

The [preceding power estimate](CollatzPowerWindows.md) obtains some positive gain depending on the lower density of fast seeds and the constant in a pair-synchronization estimate. Here the exponent is explicit. We show that almost every integer in a seed octave has many nearby integers with the same counted trajectory after a short prefix. A second-moment estimate for dilated grids then shows that almost every integer has such a neighbor near one of the required phases. The onset and the constants in the theorem still depend on prior research estimates.

## 1. The seed selection problem

Take any convergent $p'/q$ of $\alpha$ and put
$$
 U=q^{1.059},\quad H=\lfloor q^{0.060}\rfloor,\quad
 t_0=\lceil 7.2\log H\rceil,\quad P=2^{t_0}.
$$
Here $P\asymp q^\gamma$ with $\gamma=0.432\log 2=0.299439\ldots$. By Mazur's positive-density estimate a dyadic octave $[Y,2Y)$, $Y\asymp U$, contains $\gg Y$ integers with $\tau(n)\le A_0\log U$ for an absolute $A_0$. Indeed, discard a sufficiently small fixed initial fraction of the count up to $U$, then choose one of finitely many octaves. We can require $\gg Y$ such integers to be 1 modulo 6: move each to the next integer in that class by a shift from 0 to 5. For any of these fixed shifts, the balanced pair tail through $t_0$ shortcut steps excludes only $O(Y/\sqrt{t_0}+P)=o(Y)$ origins by period counting. Identical values and odd counts at $t_0$ give the same ordinary elapsed time, and every path stays above 1 through this prefix since $Y/2^{t_0}>1$. Each image has at most six preimages. Removing boundary points has negligible cost. Call the resulting integers fast seeds. [Mazur, Theorem 1.1](https://proofatlas.ai/formalizations/positive-density-log-time-collatz/) · [Leen, Theorem 2.11 and exact binary cylinders](https://doi.org/10.5281/zenodo.23268751)

Let $W=Y/q\asymp q^{0.059}$. For any real $\theta$ consider the $q$ points $Y2^{\{\theta+j\alpha\}}$, $0\le j<q$. For every fixed $F>0$ we will show that some point $y$ has an integer $u\equiv1\bmod6$ satisfying
$$
             F+1 < u-y < F+30,\qquad \tau(u)\le A_0\log U .
 \tag{1}
$$
The estimate is uniform in $\theta$. This suffices to use the same lifting argument as in the preceding power estimate.

## 2. Most integers have many nearby partners

Call two starts partners at time $t_0$ if both their shortcut endpoints and their accumulated odd counts agree at $t_0$. This relation for a given shift is periodic in the first start modulo $P$. Translating a start by $P$ preserves its parity word and changes its endpoint by $3^s$ where $s$ is its count. In particular
$$
 S(n)=\{0\le l<H:\ 6\mid l,\ n+l\text{ is a partner of }n\}
$$
depends only on $n\bmod P$. We claim
$$
 \Pr_{n\bmod P}\big\{|S(n)|<H/(\log H)^4\big\}=o(1).
 \tag{2}
$$

Consider $H$ consecutive starts with uniform first residue modulo $P$. For one start put $a_j=3^{s_j}/2^j$, where $s_j$ counts the first $j$ shortcut odd inputs. Stop at the first $j$ with $a_j\le1/H$. The probability of missing the stop by $t_0$ tends to zero. Indeed failure gives
$$
 s_{t_0}/t_0 >(\log2-1/7.2)/\log3 >1/2.
$$
Every binary parity word of length $t_0$ occurs once modulo $2^{t_0}$, by successive parity lifting using the odd prefix coefficient $3^{s_j}$. Hence the binomial upper tail applies. The expected number of misses in the block is $o(H)$.

At a first stop $a_j\in(1/(2H),1/H]$, so each $j$ admits at most one count $s_j$. The affine intercept for that word is $\frac12\sum_{k=1}^j e_k a_j/a_k\le j/2$, with $e_k$ the parity of input $k$, since $a_j$ is a record minimum. Thus among the block's starts stopping at $j$ the endpoints lie in an interval of length at most $1+j/2$. At most $O(t_0^2)$ distinct pairs of endpoint and count at $t_0$ arise from all starts that stopped: equality of both persists. This is an elementary form of the stopped-slope argument. [Prior stopped-slope estimates, equations (9)–(10)](https://rstation.ai/problems/collatz/papers/124) · [Affine intercept verification](../formal/CollatzParityInterceptMean.lean)

Divide each class into at most six subclasses by position modulo 6. Only the last $\lceil H/(\log H)^4\rceil$ members of any subclass could have too few partners to the right. Together with the misses their expected count is $o(H)$, since $t_0=O(\log H)$. Every position is itself uniform modulo $P$. The partners to its right within the block are counted by $S(n)$ at its own starting value. Dividing by $H$ proves (2).

## 3. Uniform low binary digits conditional on position

Write $q\theta=b_0+a_0$ with $b_0\in\mathbb Z$, $0\le a_0<1$, and $\lambda=q^2(\alpha-p'/q)$, so $|\lambda|<1$. The index $j_i\in[0,q)$ with $p'j_i+b_0\equiv i\bmod q$ has $j_i/q=\{\phi+i\sigma\}$, where $\sigma$ is an inverse of $p'$ modulo $q$ divided by $q$, and $\phi=-b_0\sigma$. For $1\le i\le q-2$ the rotation points are therefore
$$
                    y_i=Y2^{(i+a_0+\lambda\{\phi+i\sigma\})/q}.
$$
We omit the two indices at the ends to avoid wrapping. Divide the unit interval of $x=i/q$ into $1000H$ equal subintervals. Uniformly in each subinterval and each residue $r\bmod P$, the fraction of its indices satisfying $\lfloor y_i\rfloor\equiv r\bmod P$ is
$$
                          (1+o(1))/P .
 \tag{3}
$$

Here are details of this restricted discrepancy estimate. Write $e(a)=\exp(2\pi i a)$, $g(x)=Y2^{x/q}$ for real index $x$, and $r_i=\{\phi+i\sigma\}$. Put $Q=\lfloor Pq^{0.0005}\rfloor$. For $1\le h\le Q$,
$$
 e(hy_i/P)
 =e(hg(i)/P)\ e(\Omega_i(a_0+\lambda r_i))+O(hW/(Pq)),
 \qquad
 \Omega_i=h g'(i)/P.
$$
The error follows from Taylor's theorem. On each subinterval the sequence $\Omega_i$ is monotone with total variation $O(hW/(PH))=O(q^{-0.0005})$, since the subinterval length in the index variable is $O(q/H)$.

The function $e(\Omega(a_0+\lambda r))$ on the grid $r=0,1/q,\ldots,(q-1)/q$ has normalized Fourier coefficients of summed absolute value $O(\log(2q))$ uniformly in real $\Omega$. Indeed the coefficient of frequency $k\bmod q$ is bounded by $\min(1,1/(2\,{\rm dist}(\Omega\lambda-k,q\mathbb Z)))$ using a geometric sum, with bound 1 at zero distance. The same summed bound holds for the derivative with respect to $\Omega$, by partial summation against the bounded linear factor $2\pi i(a_0+\lambda r)$. Since $r_i$ belongs to this grid and $e(kr_i)=e(k\phi+k\sigma i)$, expansion and partial summation in $i$ reduce the normalized sum of $e(hy_i/P)$ to at most $O(\log(2q))$ times the largest partial sum of
$$
                     e\big(hg(i)/P+k\sigma i\big)
$$
divided by the full subinterval's number of indices, plus the Taylor error. The coefficient variation costs at most the summed derivative bound times the variation of $\Omega$.

The phase has second derivative comparable to $hW/(Pq)$. The van der Corput second derivative estimate on any partial interval gives the normalized bound
$$
                 \ll \sqrt{\frac{hW}{Pq}}+H\sqrt{\frac P{hqW}} .
$$
For this range of $h$, the first term is $O(q^{-0.47025})$ and the second is $O(q^{0.060+(\gamma-1-0.059)/2})=O(q^{-0.319})$. The Taylor error is $O(q^{-0.9405})$. The Erdős–Turán inequality for arcs with cutoff $Q$ now bounds the discrepancy in each subinterval by
$$
                 O(Q^{-1}+q^{-0.319}\log^2(2q))=o(P^{-1}).
$$
The residue condition selects an arc of length $1/P$, proving (3). No information on the next convergent denominator is needed.

## 4. A randomly dilated grid meets an arbitrary large set

Set $N=\lceil10H/W\rceil\asymp q^{0.001}$. Take any $S\subset[0,H)\cap\mathbb Z$ of size at least $H/(\log H)^4$, and deterministic $v_l=l+a_l$, $|a_l|\le1$, for $-N\le l\le N$. Let $A=(\log2)W2^x$ with $x$ uniform on $[0,1)$ and $d'$ independent uniform on $[0,H)$. We seek indices with
$$
        F+12\ \le\ s+d'-Av_l\ <\ F+13,\qquad s\in S.
 \tag{4}
$$
The probability that there are fewer than $c_6 N/(\log H)^4$ such indices is $O(N^{-2/3}\log^9(2H))$ for some absolute $c_6>0$, uniformly in $S$ and all the perturbations. Use half-open intervals with either endpoint convention in this estimate.

To prove it put $g_S=\sum_{s\in S}\mathbf1_{(s-F-13,s-F-12]}$. These intervals are disjoint, so $\|g_S\|_2^2=|S|$. The count is $Z=\sum_l g_S(Av_l-d')$. Its continuous comparison is
$$
 \int_{-N-1/2}^{N+1/2}g_S(Av-d')\,dv=|S|/A
$$
for the given range of $d'$ and $A$, by the choice of $N$ and $H$ large compared with $F$. The right-hand side is at least $2c_6 N/(\log H)^4$ for small enough $c_6$.

Write
$$
 D_A(\xi)=\sum_{l=-N}^{N}e(\xi Av_l)
               -\int_{-N-1/2}^{N+1/2}e(\xi Av)\,dv .
$$
For $W|\xi|\le N^{-1/3}$, comparison of each term to its unit interval gives $|D_A(\xi)|\ll NW|\xi|\ll N^{2/3}$. Otherwise the integral term is $O(1/(W|\xi|))$. In the square of the sum the pairs with $|l-k|\le 3$ contribute $O(N)$. For larger separations $|v_l-v_k|\ge |l-k|/2$. Integrating the exponential for each such pair over $A$ with density $1/(A\log2)$ on $[(\log2)W,2(\log2)W]$ gives $O(1/(W|\xi|\,|l-k|))$ by integration by parts. Consequently
$$
                 \sup_\xi\mathbb E_A|D_A(\xi)|^2\ll N^{4/3}\log(2N).
$$
For the mean squared difference between the discrete and continuous counts, extend the integral of their squared difference in $d'$ to the real line. Plancherel and the preceding bound give
$$
 \mathbb E_{A,d'}|Z-|S|/A|^2
 \le H^{-1}\int_{\mathbb R}|\widehat{g_S}(\xi)|^2
                      \mathbb E_A|D_A(\xi)|^2\,d\xi
 \ll N^{4/3}\log(2N).
$$
Chebyshev proves the assertion about (4).

For the application the perturbations have form
$$
       a_l=\lambda(r_l-\mathbf1_{r_l\ge z}),\qquad
       r_l=\{l\sigma\},\quad 0\le z\le1 .
$$
The estimate can guarantee a hit for **every** cutoff $z$ at once, with probability $1-o(1)$. Order the $2N+1$ indices by $r_l$, breaking ties arbitrarily. Take $O((\log H)^6)$ prefixes in that ordering, including the empty and full prefixes, with consecutive lengths differing by at most $\lceil N/(\log H)^6\rceil$. Each gives one deterministic perturbation vector. Sum the failure probabilities of (4) over the list. They total $o(1)$ because $N\asymp q^{0.001}$. Every actual cutoff differs from a listed prefix on fewer than $c_6 N/(\log H)^4$ indices for large $q$, leaving at least one successful index. This avoids any independence assumption on the cutoff and the other variables.

## 5. Passing from the continuous average to integer starts

Sample $i$ uniformly among $1,\ldots,q-2$ and independently sample $d$ uniformly among the integers $0,\ldots,H-1$. Set
$$
              n=\lfloor y_i\rfloor+d .
$$
For any fixed $d$ and any one of the subintervals of $i/q$ from Section 3, (3) implies a conditional mass at most $(1+o(1))/P$ on each residue of $n$. We may discard boundary indices where $i\pm N$ leaves $[1,q-2]$ at a cost $O(N/q)=o(1)$.

For each residue $r\bmod P$ with $|S(r)|\ge H/(\log H)^4$, apply Section 4 to that deterministic set. Partition the $(x,d')$ rectangle into the subintervals of Section 3 times the unit intervals $[d,d+1)$. Mark a cell acceptable for $r$ if it contains at least one point at which Section 4 guarantees a hit for every cutoff. The fraction of unacceptable cells is $o(1)$, uniformly in $r$, since they lie entirely in the continuous exceptional set and all cells have equal area. Each cell has probability $O(1/(1000H^2))$ in the discrete sample. Its probability with $n\equiv r$ is at most this bound times $(1+o(1))/P$. Sum over the unacceptable cells for each residue and then over the residues. This costs $o(1)$. Residues with a smaller set $S(r)$ cost $o(1)$ by (2) and (3).

For each remaining discrete sample choose an acceptable point in its cell and use the cutoff $z=1-\{\phi+i\sigma\}$. An actual neighboring point satisfies
$$
 y_{i+l}=y_i+(\log2)W2^{i/q}(l+a_l)+O\big(W(N+1)^2/q\big),
 \qquad |l|\le N ,
$$
by Taylor expansion and the difference of the two fractional parts. The error tends to zero. Replacing $2^{i/q}$ by $2^x$ in this expression changes it by at most $2W(N+1)/(1000H)<1$ eventually. The integer rounding of $y_i$ and the change from $d'$ to $d$ cost less than two more units. Thus (4) supplies an $s\in S(n)$ with
$$
                        F+1<n+s-y_{i+l}<F+30 .
$$

Finally, the sample $n$ has positive probability of being a fast seed congruent to 1 modulo 6. Interior fast seeds in $[Y+2H,2Y-2H)$ number $\gg Y$. For each such seed $n$ the real interval $[n-H+1,n]$ contains $\gg H/W$ points $y_i$, counted by indices, since the largest gap is $O(W)$ and $H/W\to\infty$. Every such $i$ gives a valid distinct pair $(i,d)$ with $n=\lfloor y_i\rfloor+d$. Dividing their total count by $(q-2)H$ proves the claim. This positive fraction intersects the preceding set of probability $1-o(1)$. The integer $u=n+s$ is still 1 modulo 6, and is fast because its trajectory agrees with $n$ at the same ordinary clock above 1. This proves (1).

## 6. From the seed to the claimed first arrivals

Use the merger and modular routing inputs of [Sections 4–5 in the preceding proof](CollatzPowerWindows.md). In brief, a length-$d$ block has a fusion residue $r\bmod 2^t$ at some $t\ll(1+\log d)^2$, $d=\lfloor\exp(b\sqrt K)\rfloor$. Its $d$ members $r+2^t k+i$, $0\le i<d$, have a common shortcut endpoint $v+3^s k$ and common odd count $s\le t$, where $s\ge1$, $3\nmid v$, and $2^t v=3^s(r+E)$ for $0\le E<2^t$. Set $M=3^s$ and $x'=M(X+E)/2^t$. [Jivatmanx, synchronization theorem](https://github.com/Jivatmanx/open-math-agents/blob/a76eaf13a310a8f18033623894d298d770d085d6/block-fusion/CollatzBlockFusion.pdf)

Choose $\kappa>0$ small with $3(1+\alpha)\kappa<1/2$, then $b>0$ small enough that
$$
 t\le K/4,\qquad s\le t\le\min\{\kappa K/2,\ \delta_*\kappa K/2,\ \kappa K\log(4/3)/(4\log 3)\}.
$$
The routing constant $\delta_*$ and the absolute offset bound $F$ come from Lemma 7 and the proof of Theorem 8 of paper 48. Apply (1) for $\theta=\log_2(x'/Y)+\lceil\kappa K\rceil\alpha$. This selects $J\in[\lceil\kappa K\rceil,\lceil\kappa K\rceil+q)$ with
$$
 y=Y2^{\{\log_2(x'/Y)+J\alpha\}},\qquad x'=2^R(4/3)^Jy .
$$
Here $R=\lfloor\log_2(x'/Y)+J\alpha\rfloor-2J\ge K$ eventually by $X\ge2^{3K}$ and $\log Y=O(\log K)$. Route the one odd unit $u$ of (1) to the residue $2^{-R}v\bmod M$. There are $\gg(4/3)^J/(3^s\sqrt J)$ distinct odd endpoints $(4/3)^J(u-\beta)$, $0<\beta\le F$, each returning to $u$ in exactly $3J$ ordinary steps. This count follows from dividing the lower probability in (76) by the common geometric word mass after the bounded first letter in the proof of Theorem 8. [Fixed-total modular routing, §9, equations (76) and (82)–(83)](https://rstation.ai/problems/collatz/papers/48/v2)

Multiply each endpoint by $2^R$ to obtain $m\equiv v\bmod M$. Since $m/x'=(u-\beta)/y$ lies strictly between 1 and $1+(F+30)/Y$, the anchor $r+2^t(m-v)/M$ lies above $X$ within $O(X/Y)$. All members fit after enlarging the constant since $d=o(X/Y)$. Distinct anchors are separated by at least $2^{t+R}>d$ and their number is at least $2^{cK}$ by the bound on $s$. The common first-arrival time is
$$
 t+s+R+3J+\tau(u)
 =\log_2(X+E)+(1+\alpha)(s+J)-\log_2y+\tau(u)\le\log_2 X+K .
$$
Indeed the initial merger stays above 1 by $X/2^t>1$. No path leading to $u>4$ can have reached 1 earlier, and $\tau(u)=O(\log K)$. This finishes the proof.

This is an analytic proof using the cited preprint results. The exponent $1.059$ is a convenient explicit choice with margins in the Fourier estimates. The smaller additive windows in the universal convergence criterion remain open.
