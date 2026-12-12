# Sums of two starts with finite deadlines in Lean

[Integer test](../formal/Collatz/AdditivePairCompare.lean) · [Early pairs](../formal/Collatz/AdditivePairBasis.lean) · [Average limit](../formal/Collatz/AdditivePairDeadline.lean) · [Three summands](CollatzAdditive.md) · [Pointwise paper proof](CollatzClockPairs.md) · [Checks](../checks/results/clock_pairs.txt)

Lean proves that **almost every integer** is the sum of two positive starts reaching 1 early. The two deadlines may be any fixed number of standard deviations before the center, chosen separately. A related mixed count gives a test of the full conjecture with only natural numbers and finite iterations. The proof uses [uniform Fourier cancellation](CollatzAdditive.md) and the [Gaussian first-visit law](CollatzGaussianClocks.md). The separate paper result for every sufficiently large integer uses additional inputs.

## 1. What to count

Use ordinary Collatz steps including a possible hit at time zero. At each sum $k\ge0$ set
$$
  x=1+\lfloor\log_2(k+1)\rfloor,\qquad c=\frac3{2-\log_2 3},
  \qquad u_t=\max(0,\lfloor cx+t\sqrt{x}\rfloor),
  \qquad v=\lfloor723x/100\rfloor.
$$
Write $h$ for the density of starts reaching 1 and $\Phi$ for the standard normal distribution function. With $\alpha=\log_2 3$, the ordinary variance per bit is $\sigma^2=(1+\alpha)^2/(4(1-\alpha/2)^3)$. Count positive ordered pairs $i+j=k$ in two ways.

* $A_{t,z}(k)$ counts pairs for which $i$ hits by $u_t$ and $j$ hits by $u_z$.
* $R(k)$ counts pairs for which $i$ hits by $u_0$ and $j$ has **no** hit by $v$.

The denominator $k+1$ counts all nonnegative splits. Zero inputs have weight zero. For all fixed $t,z\in\mathbb R$ the [two-clock limits](../formal/Collatz/AdditivePairDeadline.lean) give
$$
\begin{aligned}
 \frac1X\sum_{0\le k<X}\left|\frac{A_{t,z}(k)}{k+1}
          -h^2\Phi(t/\sigma)\Phi(z/\sigma)\right|&\longrightarrow0,\\
 \frac1X\sum_{0\le k<X}\left|\frac{R(k)}{k+1}
          -\frac h2(1-h)\right|&\longrightarrow0 .
\end{aligned}                                                       \tag{1}
$$
The first limiting constant is positive. The set where $A_{t,z}(k)=0$ thus has density zero. The second constant vanishes exactly when $h=1$, equivalent to Collatz by [positive density of a failure basin](CollatzNaturalDensity.md).

For integers $d,X\ge0$ define
$$
                  F(d,X)=\#\{0\le k<X:dR(k)<k+1\}.
$$
The [integer equivalence](../formal/Collatz/AdditivePairCompare.lean) is
$$
  \boxed{\quad
  (\forall d\ \exists D\ \forall L\ \exists X\ge L:\ X<D F(d,X))
                     \quad\Longleftrightarrow\quad \text{Collatz}.\quad} \tag{2}
$$
All quantifiers on the left range over natural numbers. In words, the qualifying sums must have positive upper density for every denominator $d$. The lower bound on this density may depend on $d$.

Indeed if $h=1$, each unqualified sum contributes at least $1/d$ to the second absolute error for $d>0$. Thus $F(d,X)/X\to1$ for every $d$, including $d=0$, and $D=2$ works. If $0<h<1$, choose $d$ with $1/d<h(1-h)/4$. Each qualifying sum contributes at least $h(1-h)/4$ to that error, so $F(d,X)/X\to0$. Proving positive upper density for every $d$ remains open.

## 2. Varying a test separately at every sum

For a family $f_i$ of functions on nonnegative integers with values in $[0,1]$ use the two hypotheses below, and similarly for $g_j$.

1. The family is [regular](../formal/Collatz/AdditiveRegular.lean). For every fixed $a,b,r\ge0$, the average absolute difference between $f_i(2^a3^b n+r)$ and $f_i(n)$ over $0\le n<N$ tends to zero uniformly in $i$.
2. The family is [nested](../formal/Collatz/AdditivePairRows.lean). Any two members are comparable in pointwise order.

Write $\bar f_N=N^{-1}\sum_{n<N}f(n)$. The [Fourier bound](../formal/Collatz/AdditiveFourier.lean) for $f_i-\bar f_{i,N}$ is $o(N)$ uniformly in the index and in frequencies on the unit circle. For positive integers $a,b,c$ and nonnegative $r,t$, let
$$
     P_k(f,g)=\sum_{\substack{0\le n,m<N\\an+bm+r=ck+t}} f(n)g(m),
     \qquad E_k(f,g)=|P_k(f,g)-\bar f_N\bar g_N P_k(1,1)|.
$$
These coefficients are independent of the regularity hypothesis and can vary with $N$. The [diagonal estimate](../formal/Collatz/AdditivePairDiagonal.lean) states that
$$
                  \sum_{k<N} E_k(f_{i(k)},g_{j(k)})=o(N^2)           \tag{3}
$$
uniformly in the coefficients and the two arbitrary assignments $i(k),j(k)$.

First keep the two indices fixed. Weight the signed errors by phases of modulus at most one so their sum is the sum of absolute errors. The result is a three-variable equation with an arbitrary bounded third weight. Expanding the difference as $(f-\bar f_N)g+\bar f_N(g-\bar g_N)$ leaves one small Fourier factor in each term. [The pair form bound](../formal/Collatz/AdditivePairForm.lean) gives at most $2UN$ if both centered sums are at most $U$, by the same orthogonality and Parseval calculation as for three summands. This is uniform for the fixed pair of indices.

For the varying indices use the point $(\bar f_N,\bar g_N)$ in the unit square associated to each pair of tests. Nestedness gives
$$
            \sum_{n<N}|f(n)-f'(n)|=N|\bar f_N-\bar f'_N|.
$$
For a fixed target and either coordinate, there is at most one partner. Changing tests therefore changes the weighted count by at most $N$ times the distance of the two mean points in the sum norm. The same holds for the centering term. Cover the square by finitely many sets of diameter at most $\delta$ and choose one represented test pair for each occupied set. For that set the sum of the fixed-pair errors over **all** targets is $o(N^2)$, even when the representative depends on $N$. Across the targets assigned to the representatives the total replacement cost is at most $2\delta N^2$. First let $N$ increase and then let $\delta$ decrease to zero. Lean packages this argument as a [finite cover inequality](../formal/Collatz/AdditivePacking.lean).

## 3. Centering at the length of the actual split

Take $a=b=c=1$, $r=t=0$. For each $k<N$ write $f=f_{i(k)}$, $g=g_{j(k)}$ and
$$
    e_k=\left|\frac1{k+1}\sum_{n=0}^k f(n)g(k-n)
                       -\bar f_{k+1}\bar g_{k+1}\right|\le1 .
$$
Applying (3) also with either test replaced by the constant one [allows a change of center](../formal/Collatz/AdditivePairLocal.lean), since
$$
       (k+1)e_k\le E_k(f,g)+E_k(f,1)+E_k(g,1).
$$
The [weighted estimate](../formal/Collatz/AdditivePairMean.lean)
$$
          \left(\sum_{k<N} e_k\right)^2\le 2\sum_{k<N}(k+1)e_k
$$
follows by expanding the square and bounding earlier errors by one. Thus the unweighted mean of $e_k$ tends to zero, uniformly even for assignments changing with $N$.

[Deadline tests](../formal/Collatz/AdditiveClock.lean) satisfy both hypotheses. Taking their complements on positive inputs preserves the hypotheses and changes the mean to one minus the old mean up to $1/(k+1)$ for tests vanishing at zero. The [profile theorem](../formal/Collatz/AdditivePairProfile.lean) combines the vanishing average error with ordinary convergence of the individual means by Cesàro averaging. The Gaussian law supplies those means at $u_t,u_z$. Since $723/100>c$, the hit probability at $v$ tends to $h$. This proves (1).

## 4. Finite verification

In (2) the [central deadline](../formal/Collatz/AdditiveInteger.lean) is the largest $l\le 8x$ with $4^l\le2^{3x}3^l$. The [Boolean visit test](../formal/Collatz/DeadlineCheck.lean) and the count $F$ use only integers. Lean checks $R(29)=1$ and the strict boundary $F(29,30)=29$, $F(30,30)=28$ by kernel reduction.

The [independent script](../checks/verify_clock_pairs.py) uses integer polynomial multiplication for all sums through $262144$ and direct enumeration on a subsample including every sum from 2 through 1024. It checks the same boundary and reports $F(d,262145)$ for nine denominators. The [finite values](../checks/results/clock_pairs.txt) give no limit estimate. For example, both deadlines are equal at these bit lengths and first differ at 35 bits.
