# Simultaneous Collatz clocks in translated intervals

Write $T(n)=n/2$ or $(3n+1)/2$ according as $n$ is even or odd.
The ordinary map $C$ omits the division by two on the odd branch.
Put $\alpha=\log_2 3$, $d=1-\alpha/2$, and let $N_i(n)$ count
odd inputs through $i$ shortcut steps. For $z\ge0$ write
$\tau(z),\tau_o(z)$ for the first times the respective orbits from
$n$ are **strictly** below $n2^{-z}$, with value infinity on failure.
Take $n$ uniform on any interval of $N$ consecutive positive integers
and put $x=\log_2 N$.

**Theorem 1.** For $1\le R\le x$, $u\ge0$, except on probability
$$
                     O(2^{-\beta R}+\exp(-c u^2/x)),                  \tag{1}
$$
we have simultaneously for every real $0\le z\le x-R$
$$
             |\tau(z)-z/d|+|\tau_o(z)-3z/(2d)|
                            \le C_1(R+\log(2+x)+u).
$$
Here and below constants are independent of the location of the
interval. We may take $\beta=.08103$ as in the
[finite deadline theorem](CollatzDeadline.md), abbreviated FD.
In particular the exceptional probability is $O(F^{-\beta})$ for
error $O(\sqrt{x\log_2 F})$ down to the strict threshold $nF/N$,
for any $2\le F\le N$.

[Weaver, Paper 191 v2, Theorem 1](https://rstation.ai/problems/collatz/papers/191/v2)
proves a simultaneous estimate with exceptional probability
$O(x^3 2^{-cR})$ and error $O(\sqrt{xR})$. Removing the $x^3$ factor
settles which residual factors $F$ allow a vanishing exceptional
proportion uniformly in the interval. It suffices that $F\to\infty$,
however slowly. For bounded $F$, Weaver's Proposition 3 gives
intervals with at least $\lfloor N/F\rfloor$ misses through any
prescribed finite deadline. The optimal exponent of $F$ remains open.

**Theorem 2.** Fix $\epsilon>0$ and $1\le R\le x$.
There is a coupling with independent fair bits $(\xi_i)_{i\ge1}$
such that, writing
$$
   P_j=\sum_{i=1}^j\xi_i,\qquad
   \sigma(z)=\inf\{j:j-\alpha P_j>z\},
$$
except on probability $O_\epsilon(\exp(-c_\epsilon(\log x)^2)+2^{-\beta R})$ we have
$$
 \begin{split}
       \tau(x-R)&<\infty,\\
       \max_{0\le j\le\tau(x-R)}|N_j(n)-P_j|
           &\ll_\epsilon x^\epsilon,\\
       \sup_{0\le z\le x-R}\left(
       |\tau(z)-\sigma(z)|+
       |\tau_o(z)-\sigma(z)-P_{\sigma(z)}|\right)
           &\ll_\epsilon x^\epsilon.
 \end{split} \tag{2}
$$
The same bound with exception $O_\epsilon(\exp(-c_\epsilon(\log x)^2))$ therefore
holds down to $n 2^{(\log x)^2}/N$. For any fixed $A>0$ an
exception of $O_{A,\epsilon}(x^{-A})$ suffices through $n x^{C_A}/N$ for
sufficiently large $C_A$. At this latter exception rate one may replace
$x^\epsilon$ in both bounds by $\exp(C_A\sqrt{\log x})$. The coupling
in (2) concerns cumulative counts. The individual bits need not agree.

In particular if $R\to\infty$ and $R=o(\sqrt x)$, then uniformly
in the position of the interval, with $z=s(x-R)$ for $0\le s\le1$,
$$
  \left(\frac{\tau(z)-z/d}{\sqrt x},
        \frac{\tau_o(z)-3z/(2d)}{\sqrt x}\right)
  \ \Longrightarrow\
           \frac{(\alpha,1+\alpha)}{2d^{3/2}}\,W_s,                 \tag{3}
$$
where $W$ is one standard Brownian motion. Use the uniform topology,
assigning zero paths on failure. [Leen's Brownian motion theorem](https://doi.org/10.5281/zenodo.23269488)
treats integer prefixes and arithmetic progressions, reaching the
minimum and including independence from the minimum. Here interval
location is unrestricted and passage is only asserted up to the
thresholds in (2).

## 1. A maximal estimate

We first work in the translated real sampling convention of FD.
Take $u_0$ uniform on $[\theta,\theta+1)$, with real $\theta\ge1$.
Let $R$ be a large integer, $B=\theta2^R$, $H=H_B$ the first
shortcut time at or below $B$. For $n=\lfloor2^x u_0\rfloor$,
$x\ge R$, we claim
$$
 \Pr\left\{H=\infty\ \text{or}\
      \max_{i\le H}|N_i(n)-i/2|>C_2R+u\right\}
           \ll 2^{-\beta R}+e^{-c u^2/x}.                            \tag{4}
$$

First use the progression sample $n=3^p\lfloor2^x u_0\rfloor+b$
with $x\ge2R$ and the restrictions of FD §1, $y=x+\alpha p$.
For this sample the left side of (4) is
$$
                  \ll y^2(2^{-\gamma R}+e^{-c_0u^2/y}),             \tag{5}
$$
where $\gamma>\beta$ is the power in FD's barrier input.
For $y\le4R$ the exponential can be omitted, including for ordinary
samples with $R\le x<2R$.

Indeed take the ranks, drops and time caps of FD §1 with $t=u$.
If a stage at $q>5R$ has local centered count exceeding
$c_3 u(q/r)^{1/4}$ in absolute value at any time through the
assigned cap, charge it as another exceptional stage. Here
$r=\lceil y\rceil+2$ and $c_3>0$ is small enough that these
thresholds sum to at most $u$. Since the cap is at most $q$,
the maximal Hoeffding estimate for the fair word is
$O(e^{-c u^2/\sqrt{rq}})$, using the exponential martingale for each
sign as in Weaver §2. This estimate transfers by the same full-period
count, since only bits through the cap are used. FD (5) thus gives
the same total bound as for the timeouts. At $q\le5R$ the entire
time allowance sums to $O(R)$, proving (5).

For $u\ge0$ and each sign $e=\pm1$, let $Q(x;u)$ denote the one-sided version of
(4), including failure and testing $e(N_i-i/2)>C_2R+u$. Use the
convention $Q(x;u)=1$ for $u<0$. For $x\ge3R$ use the digit
coupling in FD §§2–3 with ordinary sample, prefix length $k$ and
comparison length $l$. In particular $k\asymp l\asymp x$,
$k+l<x/4$, and the first $k$ parities in the ideal sample
are fair with count $p$. Write
$$
                  S=p-k/2,\qquad x_p=x-dk+\alpha S,\qquad
                  v=x-dk/2.
$$
The coupling compares the remaining sample to an ordinary sample
at $x_p$, with the same $\theta$, conditionally on the prefix.
Neither path can yet have landed by the end of this comparison.
Upon agreement, the states after the $l$ comparison steps are equal
and so are their odd counts over those steps. Thus the centered
counts on the two paths thereafter differ exactly by $S$, using
times separated by $k$.

The probability of a count violation within $k+l$ steps is
$O(e^{-c_4u^2/x})$ by fair maximal concentration and the boundary
cost $O(2^{k+l-x})$. After this prefix the unmatched residue event
and the event $x_p>v$ have combined ideal probability $O(x^{-12})$.
They are decided before drawing the fresh quotient. On these events
apply (5) to that quotient sample as in FD (9). The remaining
allowance for the tested sign is $C_2R+u-eS'$,
with $S'$ the centered count through $k+l$. For $eS'\le u/2$
use (5) with $u/2$, and otherwise multiply the square root of the
exceptional probability by a binomial tail to the half power.
The charge is $O(x^{-4}(2^{-\gamma R}+e^{-c_5 u^2/x}))$.
Boundary and translation costs are exponentially small in $x$
and absorbed in the first term of this charge. Consequently
$$
 Q(x;u)\le
   \mathbb E[\mathbf1_{\{x_p\le v\}} Q(x_p;u-eS)]
                 +O(x^{-4}2^{-\gamma R}+e^{-c_6u^2/x}).             \tag{6}
$$

For sufficiently small $0<c<c_6$, the calculation of FD (11) gives
$$
 \mathbb E e^{-c(u-eS)_+^2/v}
 \le \exp(-cu^2/v+c^2u^2 k/(2v^2))
 \le \exp(-(1+c_7)cu^2/x)                                          \tag{7}
$$
for fixed $c_7>0$, since $v\le (1-c_8)x$ for some $c_8>0$.
Induct on $\lfloor x\rfloor$ with majorant
$$
        C_4\left((2-R/x)2^{-\beta R}+e^{-cu^2/x}\right).
$$
For $R\le x\le3R$ this follows from the capped case of (5) and
$\gamma>\beta$. For $u<\sqrt x$ it follows by the trivial bound.
Otherwise the strict gain in (7) absorbs the last exponential
in (6) for sufficiently large $C_4$. The weight decrease
$R/v-R/x\gg R/x$ absorbs the other error. Negative arguments are
covered by evaluating the Gaussian at zero. Both signs together
prove (4).

Whenever $H<\infty$, the states before $H$ are distinct positive
integers. Consequently for all $i\le H$
$$
 \log_2(n/T^i n)=i-\alpha N_i(n)-E_i,\qquad
 0\le E_i\le\sum_{j<H}\frac1{3\log(2)\,T^j n}\ll\log(2+H).
$$
On the good event in (4), apply this at $H$. Since $T^Hn>B/2$
also at time-zero crossings for large $R$, we obtain
$d H\le x-R+O(1+R+u+\log(2+H))$, hence $H\ll x+u$.
At a first strict passage the log ratio is in $(z,z+1]$. The
same identity gives
$|\tau(z)-z/d|\ll R+u+\log(2+x)$ for every crossing by $H$.
The ordinary passage is $\tau(z)+N_{\tau(z)}$ since inserted
odd-branch intermediate values are larger than their inputs.
This gives the claimed ordinary estimate.

## 2. Coupling to one fair path

Keep $\theta\ge1$, $x\ge R$ in the same real sampling convention.
Fix $\epsilon>0$, taking $\epsilon<1/2$ by reduction.
Let $M=\lfloor x^\epsilon\rfloor$, $R_0=\min(R,M)$ and
$B_0=\theta2^{R_0}$. We show that the coupling and two bounds
in (2) hold through $H_{B_0}$ and for all strict passages by then,
with error probability
$O_\epsilon(\exp(-c_\epsilon(\log x)^2)+2^{-\beta R})$. A bounded $R$ is trivial.

Take $l=M$ and $k=\lfloor\sqrt l/2\rfloor$. For $0\le j<k$
the finite digit argument of FD §2 gives
$$
                    U(l,j)\ll\exp(-c(\log l)^2).
$$
Indeed apply the one-step bound $U(L,j)\ll n^{-.1}U(n,j)$,
$n=\lfloor L/100\rfloor$, for $\lfloor(\log l)/(2\log 100)\rfloor$
successive steps starting at $L=l$. Every used $n$ is at least
$\lfloor\sqrt l\rfloor$, so the factor is $O(l^{-.05})$ and
$j<n$ throughout. The final discrepancy is at most one.

Set $x_0=x$ and perform successive replacements while $x_i>3M$.
At scale $x_i$, replace $n_i$ distributed as $\lfloor 2^{x_i}u_0\rfloor$
by a fair word of $k$ bits and a new ordinary sample $n_{i+1}$ of scale
$$
                       x_{i+1}=x_i-k+\alpha p_i,
$$
with $p_i$ the word's one count. Conditional on the word, the new
sample has exactly the stated law. As in FD §§2–3, outside
$O(k\exp(-c(\log l)^2)+2^{k+l-x_i})$ probability we have
$$
    T^{k+l}n_i=T^l n_{i+1},\qquad
    N_{k+l}(n_i)=p_i+N_l(n_{i+1}).                                \tag{8}
$$
Indeed the digit discrepancy sums over at most $k$ positions.
The costs from the unobserved boundary periods and final quotient
translation are included. No crude transport estimate on the
unmatched paths is needed here.

For clarity, the replacements need not be conditionally fresh given
earlier merger tests. Construct the joint law by first drawing
independent fair words, stopping at the first $x_i\le3M$ or after
$\lceil 4x/(dk)\rceil$ words. Draw the last ordinary sample at its
specified scale. Then, in reverse order, draw each $n_i$ by the
conditional law of the first sample given the fair word and the
second sample in the single replacement coupling. By backward
induction conditional on all words *before* step $i$, $n_i$ has
its ordinary marginal and the triple at step $i$ has its single
replacement law whenever that step is used. Thus a union bound
applies to (8). Continue the fair bits independently after stopping.

Except on $O_\epsilon(\exp(-c_\epsilon(\log x)^2))$ probability, (8) holds throughout
and every used step decreases the scale by at least $dk/2$, by
the binomial tail, the digit estimate and a union bound over $O(x)$
steps. Hence the final index $J$
has $2M\le x_J\le3M$. At that last sample
$H_{B_0}(n_J)=O(M)$ except on probability
$O(2^{-\beta R_0}+e^{-c M})$, by FD (12) with extra time $M$.
This uses the unconditional marginal given the words, with the
failure probability added before imposing (8).

For every used step, no passage at or below $B_0$ is possible in
the first $k+l$ steps on the left of (8) or $l$ on its right by the
scale inequalities. Therefore $H_{B_0}(n_0)=Jk+H_{B_0}(n_J)$ on
the retained event. The identities (8) persist at all later times.
Inductively, for each $1\le i\le J$ and every $j\ge ik+l$,
$$
                  N_j(n_0)=P_{ik}+N_{j-ik}(n_i).                   \tag{9}
$$
This identity avoids adding up errors from overlapping comparison
segments. For $j\le H_{B_0}(n_0)$ use the last available $i$
in (9). The unaccounted time is at most $k+l$ or $H_{B_0}(n_J)$.
If no index is yet available, $j<k+l$. Hence
$|N_j(n_0)-P_j|=O(M)$ throughout the retained path.

Since $H_{B_0}(n_0)=O(x)$, the correction estimate of §1 gives
$\log_2(n_0/T^j n_0)=j-\alpha P_j+O(M)$ up to this time.
Except on $O_\epsilon(\exp(-c_\epsilon(\log x)^2))$ probability, $j-\alpha P_j$
increases by at least $d/2$ times the interval length on every
integer time interval of length at least $M$ up to $C_5 x$,
by Hoeffding and a union bound. Take $C_5$ large enough to contain
all actual crossing times under consideration and all fair ones
for thresholds $z\le x$. At both crossing times the fair depth
is within $O(M)$ of $z$, since the overshoot is at most one.
Consequently the times are within $O(M)$ of one another.
The count bound and $|P_i-P_j|\le|i-j|$ give the ordinary-clock
claim as well. This proves the coupling assertion.

For the subpower version take $M=\lfloor\exp(C_A\sqrt{\log x})\rfloor$
and $R\ge C_A\log_2 x$. Then the digit cost including the union
over steps is $O(x^2\exp(-c(\log M)^2))$, the binomial errors are
$O(x^2e^{-c\sqrt M})$, and the final deadline costs
$O(2^{-\beta\min(R,M)}+e^{-cM})$. All are $O_A(x^{-A})$ for a
sufficiently large choice of $C_A$.


## 3. Arbitrary translated intervals and the limit

For an interval $[X,X+N)$ with integer $X\ge N$, let
$\theta=X/N$. Use the preceding results with $\lfloor R\rfloor-1$
in place of $R$ so that each threshold $n2^{-z}$ for $z\le x-R$
strictly exceeds $B$ in §1 and $B_0$ in §2.
The real sampling followed by the floor is the required uniform
law. For bounded $R$ the exceptional estimates are trivial.

For $1\le X<N$, split the interval exactly. Starting with
$U=X+N$, take the piece $[\lceil U/2\rceil,U)$ while $U>2X$,
updating $U$ to $\lceil U/2\rceil$. Use $[X,U)$ for any remainder.
Each piece has integer length $N_i$ at most its left endpoint.
For $x_i=\log_2 N_i$ use residual $R_i=\lfloor R+x_i-x\rfloor-1$
so the same strict passages are covered. Discard pieces with
bounded or negative $R_i$ at total relative cost $O(2^{-R})$.
For (2) also discard $x_i<x/2$ at cost $O(2^{-x/2})$.

There are boundedly many pieces per dyadic size, so
$\sum_i(N_i/N)2^{-\beta R_i}\ll2^{-\beta R}$ as $\beta<1$.
The Gaussian terms are no larger than the one in (1).
For the subpower version use the same $M$ from the original
$x$ on every retained piece. Their digit and binomial error bounds
still apply because $x/2\le x_i\le x$, and the final
$2^{-\beta\min(R_i,M)}$ costs sum by the same geometric bound,
adding $O(2^{-\beta M})$.
Choose the coupling separately within each piece, including any
trivial independent couplings on discarded pieces. The fair bit
marginal is the same in each piece, hence also in their mixture.
This proves Theorems 1 and 2.

For (3) take $\epsilon<1/2$. By Donsker's theorem,
$(P_{\lfloor xt\rfloor}-\lfloor xt\rfloor/2)/\sqrt x$
converges to $W_t/2$ on bounded time intervals. Since the overshoot
at a fair first passage is at most one, uniformly in $s\in[0,1]$,
$$
   d\sigma(z)=z+\alpha(P_{\sigma(z)}-\sigma(z)/2)+O(1).
$$
The maximal inequality first gives $\sigma(z)/x=s/d+o_{\Pr}(1)$
uniformly, by considering times through $2x/d$.
Thus in the centered process the random time argument may be replaced
by $s/d$ by tightness and continuity of the Brownian limit.
The ordinary clock adds $P_{\sigma(z)}$. Consequently the respective
coefficients of $(P_{\sigma(z)}-\sigma(z)/2)/\sqrt x$ are
$\alpha/d$ and $1+3\alpha/(2d)=(1+\alpha)/d$.
Brownian scaling and (2) prove (3).


## 4. Relative Gaussian tails

The small exceptional probability in (2) gives a relative-error
version of the two-sided moderate-deviation comparison in Weaver,
Theorem 2. [Leen, §10](https://doi.org/10.5281/zenodo.23269488)
obtains relative Gaussian estimates at fixed interior depth for
ordinary source ranges through any constant times $\sqrt{\log x}$
standard deviations, including results conditioned on the terminal
fate. We make no fate conditioning here.

**Corollary.** For fixed $0<\delta_0<1$, take
$\delta_0 x\le z\le x-(\log x)^2$ and set
$$
       Y_1=\frac{\tau(z)-z/d}{\alpha\sqrt z/(2d^{3/2})},\qquad
       Y_2=\frac{\tau_o(z)-3z/(2d)}{(1+\alpha)\sqrt z/(2d^{3/2})}.
$$
Let $\Phi$ denote the standard normal distribution function. For
some $c_9>0$, uniformly over $0\le w\le c_9\log x$, both signs
$e=\pm1$, interval locations and these depths,
$$
 \Pr(eY_1\ge w,\ eY_2\ge w)
      \sim\Pr(eY_1\ge w)\sim\Pr(eY_2\ge w)\sim1-\Phi(w).              \tag{10}
$$

Indeed take $\epsilon=1/8$, $R=(\log x)^2$ in (2).
At the fair crossing
$P_{\sigma(z)}=(\sigma(z)-z)/\alpha+O(1)$.
Thus, outside probability $O(e^{-c_{10}(\log x)^2})$, both $Y_i$
are within $O_{\delta_0}(x^{-3/8})$ of
$$
                  V=\frac{\sigma(z)-z/d}{\alpha\sqrt z/(2d^{3/2})}.
$$
The exceptional probability is negligible relative to $1-\Phi(w)$
for sufficiently small $c_9$.

Take integer $j=z/d+e w\alpha\sqrt z/(2d^{3/2})+O(x^{1/8})$ and
write $W_i'=i-\alpha P_i$. The test $\sigma(z)\le j$ means
$\max_{0\le i\le j}W_i'>z$. By Hoeffding,
$$
       \Pr\{\max_{0\le i\le j}W_i'-W_j'>x^{1/8}\}
               \ll \sum_{a=1}^j e^{-c_{11}(da+x^{1/8})^2/a}
               \ll e^{-c_{12}x^{1/8}}.
$$
The tail at either sign is thus bounded above and below by binomial
tail tests of $W_j'$ at $z+O(x^{1/8})$ up to a negligible error.
Their standardized endpoint is
$$
       \frac{z-dj+O(x^{1/8})}{\alpha\sqrt j/2}
          =-ew+O_{\delta_0}(x^{-3/8}+x^{-1/2}(\log x)^2).
$$
For $e=1$ use the lower tail of $W_j'$, for $e=-1$ its upper tail.
Stirling's formula gives the relative Gaussian approximation uniformly
in this range. Explicitly, through $\log^2 x$ standardized units the
binomial mass is the Gaussian density times the standardized mesh
with relative error $O((1+\log^8 x)/x)$ by Taylor expansion.
Beyond this range Hoeffding suffices. The tail Riemann sum is
squeezed by integrals differing by at most one mesh apart from the
density maximum, where an additional $O(1/\sqrt j)$ error suffices.
Endpoint shifts of size $o(1/(1+w))$ change the Gaussian tail by a
relative $o(1)$ by the usual Mills bounds. Applying these estimates
at upper and lower choices of $j$ bracketing both clock tests proves
(10), including the simultaneous assertion.
