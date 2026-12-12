# Exponential spectral tail for parity counts

Use the shortcut map $T(2a)=a,\ T(2a+1)=3a+2$, and write $Q_n(a)$ for the number of odd inputs in the first $n$ moves. Write $e(v)=\exp(2\pi i v)$, with all frequencies in $\mathbb R/\mathbb Z$. We use only the adjacent balanced merger estimate from [Fair Pair §3](CollatzFairPairProof.md), or Leen as cited there.

The [Lean proof guide](CollatzModeProof.md) covers the frequency equations, the mass normalization and the estimates (2)–(5). It states the high-frequency condition using chord length. The tail estimate (1) remains a paper argument.

## 1. A twisted family and its sparse lists

For $0\le p\le n,\ t\in\mathbb R/\mathbb Z$, take the $2^n$ frequencies $\xi$ satisfying $2^n\xi=3^pt$ and put
$$
 F_{n,p,t}(\xi)=2^{-n}\sum_{0\le a<2^n}
      \mathbf1_{Q_n(a)=p}e(tT^n(a)-\xi a).
$$
Write $\mu_{n,t}$ for the measure on $(p,\xi)$ with weights $|F_{n,p,t}(\xi)|^2$. This is a probability by Parseval. There are absolute constants $c,C>0$ such that whenever $1\le u\le n$ there is a list of at most
$$
                  \exp\big(Cu\log(en/u)\big)
$$
pairs carrying $\mu_{n,t}$-mass at least
$$
                  1-C\exp\left(-\frac{cu^2}{n\log^2(en/u)}\right).
                  \tag{1}
$$
Here and in logarithms $\mathrm e=\exp(1)$. Constants are uniform in the terminal twist $t$. The lists are structural. They can be generated without computing any Fourier coefficient.

For $t=0$ use their frequency projections to approximate **all** bounded functions of $Q_n$ at once. For $|g|\le1$ the squared $L^2$ error of projecting $g(Q_n)$ onto this same list is bounded by $n+1$ times the error in (1), by Cauchy–Schwarz.
The same conclusion applies to terminal parity using $t=1/2$, with the twisted grid then the odd frequencies on the $2^{n+1}$-period. In particular for $0<\delta<1$ and $u=\lceil n^{(1+\delta)/2}\log n\rceil$ the list size is $\exp(O(n^{(1+\delta)/2}\log^2 n))$ and the errors are $\exp(-\Omega(n^\delta))$.

A path from $\xi$ to $t$ of length $n$ and count $p$ is given by
$$
 \xi_0=\xi,\quad \xi_n=t,\qquad
 2\xi_j=3^{b_j}\xi_{j+1}\quad(0\le j<n),\qquad
 b_j\in\{0,1\},\quad \sum b_j=p .
$$
For each choice of bits with that total there is exactly one path. Indeed at date $i$ with partial sum $q$ the frequency $v$ solves
$$
                   3^q v=2^i\xi,\qquad 2^{n-i}v=3^{p-q}t.        \tag{2}
$$
The coprime multipliers and the consistency identity give existence and uniqueness, with the successive relations following in the same way.

Call a frequency high if $\|\xi\|>1/10$, where the norm denotes distance to the nearest integer. Let $S_{n,p,t}(\xi)$ be the **minimum** number of high dates $0\le j<n$ over these paths. Use as list all pairs with $S\le u$. Given the indices of $l$ high dates, designate also the edges incident with those dates and the final edge as exceptional. There are at most $2l+1$ such edges. At each exceptional edge going backwards there are at most four choices, counting its bit and a lift. On a run of $r$ other edges there are at most $r+1$ possibilities for the frequency at the start and the number of ones on the run.
Indeed the signed representatives on every such edge satisfy the equation over the reals by the $1/10$ threshold. The entire run then depends only on its total. Multiplying these bounds using arithmetic–geometric mean for the runs and summing over all date sets with $l\le u$ gives the claimed size.

## 2. Disintegration and a restricted difference estimate

Cut at any $1\le i\le n$. For fixed $p$ and $w=2^i\xi$ one has
$$
 F_{n,p,t}(\xi)=\sum_q F_{i,q,v}(\xi) F_{n-i,p-q,t}(v),         \tag{3}
$$
where $q$ is feasible, meaning $0\le q\le i,\ 0\le p-q\le n-i$, and $v=v(q)$ is given by (2). To check this, write the input $a+2^iz$ with $0\le a<2^i$, $Q_i(a)=q$, and substitute $T^i(a)+3^qz$ in the remaining period. Shifting this argument by $2^{n-i}$ leaves the remaining count unchanged and multiplies the exponential by $e(3^{p-q}t)$ on its support. Hence the twist cancels and the substitution is a permutation.

Let $G_{p,w}$ be (3) restricted to **any** subset of feasible $q$ chosen using $p,w,t$ but independent of the lift $\xi$ over $w$. In particular one may impose a test on
$$
               s_q=S_{n-i,p-q,t}(v).
$$
The squared norm over all lifts is exactly
$$
       \sum_{2^i\xi=w}|G_{p,w}(\xi)|^2
                 =\sum_{q\ \mathrm{selected}} b_i(q)
                            |F_{n-i,p-q,t}(v)|^2,                 \tag{4}
$$
where $b_i(q)=2^{-i}\binom iq$.
This follows from Parseval on the initial words, which have disjoint supports and binomial count by the odd-slope induction. On high lifts alone,
$$
       \sum_{2^i\xi=w,\ \xi\ \mathrm{high}}|G_{p,w}(\xi)|^2
                \le C\sum_{q\ \mathrm{selected}} d_i(q)
                              |F_{n-i,p-q,t}(v)|^2,               \tag{5}
$$
for weights independent of $p,w,t$ with $\sum_q d_i(q)\le C/\sqrt i$. Indeed the function of $a$ giving these Fourier coefficients is
$$
        \mathbf1_{\mathrm{selected}}(q)
                e(v(q)T^i(a)) F_{n-i,p-q,t}(v(q)),\qquad q=Q_i(a),
$$
extended by zero for infeasible $q$. Its continuation to integer $a$ has boundary multiplier $e(w)$ under $a\mapsto a+2^i$. Its adjacent difference vanishes whenever $a,a+1$ agree in both count and endpoint by time $i$. The proportion of exceptional edges in the full period, including the last, is $O(1/\sqrt i)$ by [Fair Pair (3)](CollatzFairPairProof.md). One may take for $d_i(q)$ the sum of the two frequencies of endpoints of exceptional edges with count $q$, divided by the period length if counted as integers. Parseval on the adjacent difference now gives (5), since $|1-e(\xi)|$ is bounded below on high lifts. The equality of counts at successful pairs is important for retaining the unrestricted choice of tests.

When summing (4) or (5) over $p,w$, at each fixed $q$ the variables $p-q,v$ range exactly once over the remaining frequency pairs. The inverse is $p=(p-q)+q,\ w=3^qv$.

## 3. An exponential moment recursion

Abbreviate $S=S_{n,p,t}(\xi)$. Put
$$
 A_n(\theta)=\sup_t\int e^{\theta S}\,d\mu_{n,t}.
$$
Applying (4) to the entire sum with $i=1$, and using $S-\mathbf1_{\mathrm{high}}(\xi)=\min_q s_q$, gives for $\theta>0$
$$
                 A_n(\theta)\le A_{n-1}(\theta)
               +\theta\sup_t\int_{\xi\ \mathrm{high}}e^{\theta S}\,d\mu_{n,t}. \tag{6}
$$
We bound the last term by cutting again at a longer date, without assuming that any minimizing paths agree.

For every $W>0,\ \theta'>\theta$, and $1\le i\le n$,
$$
 \sup_t\int_{\xi\ \mathrm{high}} e^{\theta S}\,d\mu_{n,t}
 \le C_0\left(\frac{e^{\theta W}}{\sqrt i}
         +(i+1)^2 e^{-(\theta'-\theta)W} A_i(\theta')\right) A_{n-i}(\theta).
                                                                  \tag{7}
$$
To see this, first restrict to $S>r$, for any real $r$. In (3) split the sum into $s_q>r-W$ and the complementary part. Bound the square by twice the sum of their squares. For the first part use (5) and drop the condition on $S$. For the second use Cauchy–Schwarz with factor $i+1$. By concatenation,
$$
             S\le s_q+S_{i,q,v}(\xi),
$$
so that only local terms with $S_{i,q,v}(\xi)>r-s_q\ge W$ remain. Integrate this estimate in $r$ with measure $\theta e^{\theta r}dr$ on $\mathbb R$. The first contribution is at most $C e^{\theta W} i^{-1/2}A_{n-i}(\theta)$ by the change of variables after (5). The local lift sum in the second contribution at fixed $p,w,q$ is bounded by
$$
 e^{\theta s_q}\sum_{\substack{2^i\xi=w\\S_{i,q,v}(\xi)>W}}
          e^{\theta S_{i,q,v}(\xi)}|F_{i,q,v}(\xi)|^2
          \le e^{\theta s_q-(\theta'-\theta)W}A_i(\theta').
$$
Multiplying by the remaining squared coefficient and summing first over $p,w$, then the $i+1$ possible $q$, proves (7).

For $0<\theta\le1$, with $D=\log(\mathrm e/\theta)$, the result is
$$
                 A_n(\theta)\le
             \exp\big(C_1(\theta\sqrt n+\theta^2 D^2n)\big).           \tag{8}
$$
Here are details of the uniform induction. Choose $C_2$ a sufficiently large absolute multiple of $1+C_0$, then choose an absolute $\tau\in(0,1)$ sufficiently small, and set $C_1=C_2/\tau$. If $\theta D^2\ge1/C_1$, (8) follows from $S\le n$. In the remaining range $\theta D\le1/C_1$. For $n\ge2$ set
$$
 i=\min(\lfloor n/2\rfloor,\ \lfloor \tau^2/(\theta^2 D^4)\rfloor),
 \qquad \theta'=10D\theta,\qquad W=1/\theta .
$$
Then $i\ge1,\ \theta'\le1$. Induction at $i$ gives
$$
 A_i(\theta')\le
          \exp(C_1(10\tau/D+100\tau^2))\le \exp(10 C_2+1)
$$
for $\tau$ sufficiently small. The second term in parentheses in (7) is at most $i^{-1/2}$ since $i\le\theta^{-2}$ and $\exp(1-10D+10C_2+1)(i+1)^{5/2}\le1$ by further decreasing $\tau$.
Inserting in (6) costs at most $C_0(\mathrm e+1)\theta/\sqrt i$ in the exponent beyond the inductive upper bound at $n-1$, because both earlier upper bounds are increasing with the horizon. This is bounded by
$$
 C_1\big(\theta(\sqrt n-\sqrt{n-1})+\theta^2D^2\big)
$$
by the choice of $C_2$, completing induction from $n=0,1$. Finally take $\theta=c_0 u/(n\log^2(\mathrm en/u))$ for a sufficiently small absolute $c_0$. Then $C_1\theta^2D^2n\le\theta u/4$, while $C_1\theta\sqrt n\le C_1\theta^2D^2n+C_1$. Markov's inequality proves (1).

## 4. Checking the two identities

The [finite calculation](../checks/verify_sparse_samples.py) checks (2) and (3) at every cut, count and frequency for $1\le n\le6$ and $t=0,1/2,1/4,3/8$. It also checks (4) with all feasible counts, only even counts and only odd counts. It represents the unnormalized sums as exact lists of phase multiplicities. For a primitive dyadic root of order $m\ge2$, conjugation negates the exponent, and shifting it by $m/2$ negates the value. Reduction in this basis checks equality without floating-point tolerances. The [output](../checks/results/sparse_samples.txt) records 16,368 convolution comparisons and 8,892 Parseval comparisons.
