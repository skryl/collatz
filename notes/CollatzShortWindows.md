# The first correction to coverage in short windows

Take $T(n)=n/2$ for even $n$ and $(3n+1)/2$ for odd $n$. Let $f$ be a binary label with $f(Tn)=f(n)$. Write $h$ for its [natural mean](CollatzNaturalDensity.md). We use
$$
 x=\log_2 X,\qquad \alpha=\log_2 3,\qquad d=1-\alpha/2,\qquad
 c_h=2\sqrt{d/\pi}\,h(1-h).
$$
Sample the integer anchor $n$ uniformly from $1\le n\le X$. Put $H_X=\mathbb E f(n)$ and let $M_X(D)$ be the probability that all labels in $[n,n+D)$ are zero. Thus $1-H_X-M_X(D)$ is the probability of acquiring a success by looking beyond an unsuccessful first start. We keep the observed mean $H_X$ in the main term. This avoids requiring a rate of convergence to $h$.

## 1. The gain from looking farther

Let $a=\log_2 D\to\infty$ with $a=o(\sqrt x)$. Then
$$
 1-H_X-M_X(D)=\big(c_h\Gamma_0+o(1)\big)\frac a{\sqrt x},
 \qquad \Gamma_0=\frac d{\kappa-\alpha}.                              \tag{1}
$$
Here $\kappa$ is the [optimal inverse cost](CollatzEarlyRange.md). The probability of seeing both labels is twice the right hand side, to the same precision. We will also locate the transition between the labels in the ordering by early odd counts. Formula (1) gives the derivative suggested by the [critical profile](CollatzOverview.md) in a simultaneous limit where its absolute error alone would be insufficient.

For the basin of 1, proving a gain $o(a/\sqrt x)$ even on one such sequence would imply universal convergence. In fact, for $H_X<1$ the conditional probability of success elsewhere given failure at the first start is $(2\sqrt{d/\pi}\,h\Gamma_0+o(1))\,a/\sqrt x$ if the conjecture fails. The [positive-density theorem](CollatzFormalReduction.md) gives $0<h<1$ in that case. Estimating the gain from below alone is therefore insufficient.

The following form treats arbitrary patterns of offsets, including fixed ones. Let $\mathcal I\subseteq\{0,\ldots,D-1\}$ contain at least two members and $r\in\mathcal I$. Give the anchor independent fair binary digits. Write $q_i(t)$ for the number of odd inputs in the first $t$ shortcut steps from $n+i$. Define
$$
 G_t=\max_{i\in\mathcal I}q_i(t)-\min_{i\in\mathcal I}q_i(t),
 \qquad L(\mathcal I)=\lim_{t\to\infty}\mathbb E G_t .
$$
Each expectation here is a finite average over $2^t$ residues, with no label information. We prove $1\le L(\mathcal I)\ll a$. For $m=|\mathcal I|$, whenever
$$
                        a\log(2m)=o(x)
$$
we have uniformly
$$
 \Pr\{f(n+r)=0,\ \exists i\in\mathcal I:\ f(n+i)=1\}
           =\big(c_h+o(1)\big)\frac{L(\mathcal I)}{\sqrt x}.          \tag{2}
$$
The same formula holds with the two labels interchanged. For a singleton take $L=0$ and both events are empty. In particular (2) applies to fixed-size samples from windows of **any** subpower width, and to arbitrary samples from widths with $a=o(\sqrt x)$. We give a distributional application in the [local moments note](CollatzShortMoments.md).

## 2. A span estimate uniform in the set

At time $t$ a state is an affine function $3^{q_i(t)}Z+b_i$ of the common unread suffix. Let $K_t$ be the number of distinct such functions. Members of the same class have the same count and all future bits agree. Write $J_t=K_t-1$. All expectations in this section are for fair digits. The span is a submartingale, since the counts less $t/2$ are martingales. Each pair's absolute gap has bounded expectation for fixed offsets by [the fair pair proof, §2](CollatzFairPairProof.md). Its only positive drift occurs at a tie and is at most one per nonabsorbed visit there. Summing over pairs proves existence and finiteness of $L=L(\mathcal I)$. Two different initial starts at distance $b$ have identical parities for $\nu_2(b)$ steps and then opposite parities. This gives $L\ge1$.

There are absolute constants such that for every $t\ge C_0 a$,
$$
 \mathbb E J_t\ll L/\sqrt t,\qquad
 0\le L-\mathbb E G_t\ll L/\sqrt t,\qquad
 \mathbb E G_t^3\ll L\big(t+a\log(2m)\big).                          \tag{3}
$$
In particular, the first two bounds measure errors by the actual limiting span even when the set is sparse.

**Sorting and contraction.** Use $\lambda_i=3^{q_i(t)}2^{-t}$ and $F_i$ for the slope and intercept on input $n+i$ at time $t$, and put $V_i=D\lambda_i+F_i$. Fix $s\ge\lceil100\log(D+1)\rceil$ and keep one representative per class at $s$, only on $J_s>0$. Then at any $v\ge10s$,
$$
              \mathbb E\sum_i\sqrt{V_i(v)}\ll\mathbb E J_s .
$$
This is the [square-root contraction, §4](CollatzFairPairProof.md), using $K_s\le2J_s$ on that event. At $v$ keep one per remaining class and sort by count. For each adjacent edge ordered by count write its two states as $w,3^g w+c$. Cancellation gives $|c|/3^g\le V_i+V_j$. Write $W_v$ for the sum of $1+\sqrt{|c|/3^g}$ over this list of edges, zero for a single class. Then $\mathbb E W_v\ll\mathbb E J_s$. Each count gap contributes to the sum exactly once, with total $G_v$.

Deleting edges not absorbed by a later time $u>v$ leaves runs each contained in one class at $u$. Hence the [pair tail, (3)](CollatzFairPairProof.md) gives
$$
   \mathbb E J_u\ll
           \frac{\mathbb E G_v+\mathbb E J_s}{\sqrt{u-v}}.            \tag{4}
$$
Also $G_u$ is at most the sum of the absolute gaps at $u$ along this **same** list. Each such gap has further expected increase bounded by a constant times its summand in $W_v$ by the [visit bound, (2)](CollatzFairPairProof.md). Sending $u$ to infinity yields
$$
                 L-\mathbb E G_v\ll\mathbb E J_s .                  \tag{5}
$$

For the full block the [fair block bound, §4](CollatzFairPairProof.md) gives $\mathbb E J_s\ll a/\sqrt s$ for $s\ge s_0=2420\lceil100\log(D+1)\rceil$. Restriction to any set of offsets can only reduce the class count. Take $s=s_0,v=10s_0$ in (5), giving $L\ll a$ since $G_v\le v$. With $u=11s_0$, (4) gives $\mathbb E J_u\ll 1+L/\sqrt a\ll L$. Use (4) again with $s=11s_0$, $v=10s$ and $u\ge20s$. This proves the first estimate of (3). Now take $s=\lfloor t/10\rfloor$, $v=t$ in (5) for the second. The same construction gives
$$
                       \mathbb E W_t\ll L/\sqrt t                   \tag{6}
$$
when $t\ge C_0a$, increasing $C_0$ if necessary. It also bounds the square root of the normalized offset between the two extreme representatives in expectation on $J_t>0$, using the very same representatives.

**Third moment.** Take $b=\lceil C_0 a\rceil$. Set $R=\lceil C_1\sqrt{b\log(2m)}\rceil$. The chance of ever attaining $R$ by $b$ is at most $L/R$, by stopped submartingale expectation. After reaching $jR$ the chance of reaching $(j+1)R$ by $b$ is at most $1/2$ conditionally, if $C_1$ is large enough. Indeed the span changes by at most twice the maximum absolute centered increment from that time. Use the maximal exponential bound for each fair walk of at most $b$ steps and sum over $m$ members. Levels cannot be skipped since the span changes by at most one. Thus
$$
 \mathbb E G_b^3
 \le R^2\mathbb E G_b+\sum_{j\ge1}((j+1)R)^3\,2^{1-j}L/R
 \ll L a\log(2m).
$$
For $s\ge b$, $0<u\le s$, keep one representative per class at $s$. If there is only one class the change is zero. Otherwise each representative has a centered binomial increment over $u$ steps with conditional absolute third moment $O(u^{3/2})$. By bounding the cube of the maximum by the sum of cubes,
$$
          \mathbb E|G_{s+u}-G_s|^3\ll u^{3/2}\mathbb E J_s\ll Ls .
$$
Use the $L^3$ triangle inequality along $b,2b,4b,\ldots$ ending with a possibly shortened interval at $t$. The norms form a sum bounded by $O((Lt)^{1/3})$ after the initial term. This proves (3).

The proof also gives $L\ll\sqrt{a\log(2m)}$. Indeed at a sufficiently large absolute multiple of $a$ the second estimate of (3) gives $\mathbb E G_t\ge L/2$, while the binomial union bound gives $\mathbb E G_t\ll\sqrt{t\log(2m)}$. Thus the scale in (2) tends to zero throughout its stated range.

## 3. Comparing only the surviving edges

First sample $n$ on the integers of $[2^x,2^{x+1})$, with $x$ real. Expose $N=\lfloor\delta x\rfloor$ bits, where $0<\delta<0.005$ is fixed. Removing incomplete residue periods at either end costs $O(2^{N-x})$ in probability. This leaves a fair prefix and an independent common suffix $Z$ in an interval of $H=2^{x-N}+O(1)$ consecutive integers starting at $2^{x-N}+O(1)$. Since $a=o(x)$, every state at $N$ has the form $3^pZ+b'$ with $0\le p\le N$, $0\le b'\le3\cdot3^p$. Indeed the initial low residue plus offset is at most $2\cdot 2^N$, and the affine intercept divided by $3^p$ is at most $\sum_{j=1}^N2^{j-1-N}\le1$.

Consider either the adjacent edges in the ordering at $N$ or just the two extreme classes, using the representatives from §2. Break ties by any prefix rule. In either case skip the list if $J_N=0$. For an edge ordered by increasing count, the two states are
$$
        w=3^p Z+b',\qquad 3^g w+c,\qquad y=x-N+\alpha p.
$$
By [the two-coordinate progression comparison and its application, §§1–2](CollatzSiblingLoss.md), conditional on the prefix the probability of labels $(0,1)$ is
$$
               h(1-h)\operatorname{erf}(\sqrt d\,g/\sqrt y)+o(1)
$$
uniformly for $g\le\sqrt x$ and $|c|/3^g\le x^{10}$. The same holds in reverse. In detail, $p\le0.01\log_2 H$, so the comparison removes the stride $3^p$ at cost $o(1)$. Shifting the resulting interval to $[2^y,2^{y+1})$ costs $O(1/H)$. The [conditional critical comparison, §3](CollatzCriticalSets.md) applies on that interval to the pair, since $|c|\le\exp(O(\sqrt y))$. The separation is $g/(d\sqrt y)$, giving the displayed nonmeeting probability before multiplication by $h(1-h)$. The cases $h=0,1$ follow as well from the two one-coordinate means on the progressions.

For either orientation, subtract $c_h g/\sqrt x$. The absolute conditional error is at most
$$
 o_\delta(1)+O\!\left(\delta g/\sqrt x+g^3/x^{3/2}
                      +x^{-5}\sqrt{|c|/3^g}\right).                 \tag{7}
$$
This follows by Taylor's formula and $y/x=1+O(\delta)$ in the stated range. Outside it the last two terms cover the trivial probability bound and the linear term. The error for a pair of identical classes is zero. Summing over the actual edges and then averaging gives total error
$$
          \left(O(\delta)+o_\delta(1)\right)\frac L{\sqrt x}.          \tag{8}
$$
Indeed there are at most $J_N$ edges, (6) controls the offsets, and $\sum g=G_N,\ \sum g^3\le G_N^3$. Estimate (3) gives (8) since $a\log(2m)=o(x)$. The constant multiplying $\delta$ in (8) is absolute. The dependence on fixed $\delta$ in the other term is harmless.

Orient the chain of adjacent edges away from the class containing $r$. A zero label at $r$ and a one elsewhere require a directed edge of type $(0,1)$. Thus (7)–(8) give an upper bound $c_h\mathbb E G_N/\sqrt x$ plus (8). The same bound holds with colors exchanged. These two events partition the mixed windows. Their sum is at least the probability of unequal extreme labels, which by the single extreme edge gives twice the common main term up to (8). This proves both bounds in (2), first letting $x$ tend to infinity at fixed $\delta$ using (3), then $\delta$ to zero. In fact the same squeeze holds conditionally in $L^1$ over the prefix, with main term $c_hG_N/\sqrt x$ and error (8) at fixed $\delta$.

For $1\le n\le X$ split downwards into octaves with lower logarithms $x-j$ where $x=\log_2X$. The part below $2^{x/2+1}$ is negligible. The estimate applies uniformly on the others by the same sequence hypothesis, and the weighted mean of $(x-j)^{-1/2}$ is $(1+o(1))/\sqrt x$ by geometric summability. Endpoints cost at most $O(x/X)$. This proves (2) as stated.

## 4. Consecutive starts and subsets chosen by the early counts

Take $a\to\infty$ with $a=o(\sqrt x)$, and put $M=\lceil44\log D\rceil$. We now allow $\mathcal I$ and $r\in\mathcal I$ to depend on the first $M$ digits of the anchor. Use the notation $G_M(\mathcal I)$ for the span on this subset. The full-block case will give (1). The precise conditional form is
$$
 \Pr\{f(n+r)=0,\ \exists i\in\mathcal I:\ f(n+i)=1
                      \mid n\bmod2^M\}
       =\frac{c_h}{\sqrt x}G_M(\mathcal I)
                       +o_{L^1}(a/\sqrt x).                         \tag{9}
$$
For an empty set read both sides as zero. This additive precision is uniform even for a subset chosen on a rare prefix event.

Use §3 at $N$ with the same subset. All edge counts and cube errors are bounded by those for the full block in (3). Choose representatives at $\lfloor N/10\rfloor$ for members in the subset, as in §2. The contraction argument still costs at most a constant times the expected full $J_{\lfloor N/10\rfloor}$, so (8) holds with $a$ in place of $L$. It remains to show, under fair bits,
$$
        \mathbb E\left|
          \mathbb E(G_N(\mathcal I)\mid n\bmod2^M)-G_M(\mathcal I)
                  \right|=o(a).                                    \tag{10}
$$

The expression inside absolute values is nonnegative by the submartingale property. At $M$ there are $O(a^2)$ classes except on a set of probability $\exp(-\Omega(a))$. Indeed a failure to reach slope $\le1/D$ by $M$ implies a count exceeding $M/2+4.7\log D$ for large $D$, since $44\log2-26.7\log3>1$. A union bound over all $D$ members gives the stated error because $2(4.7)^2>44$. At each first crossing the slope is in $(1/(2D),1/D]$, determining the count, and the intercept is at most $M/2$ by the record property. Hence there are $O(M)$ classes per crossing time, as in the [early range proof](CollatzEarlyRange.md).

Between $M$ and $10s_0$ the expected change on good prefixes is $O(\sqrt{a\log(2a)})$ by the binomial union bound for these representatives. Bad prefixes cost $O(a)\exp(-\Omega(a))$. From $10s_0$ to $N$ the increase costs $O(\sqrt a)$ by the argument for (5) with the full $\mathbb E J_{s_0}$. This proves (10) and, with $N$ allowed to tend to infinity for the full family, also proves
$$
         L(\{0,\ldots,D-1\})=\mathbb E G_M+O(\sqrt{a\log(2a)}).
$$
The [early range theorem](CollatzEarlyRange.md) gives $\mathbb E G_M/a\to\Gamma_0$. Thus (2) proves (1). For (9), take conditional expectation down to the first $M$ bits in §3 and apply (10). Discarded incomplete periods cost at most a constant times their mass in the averaged absolute error. The same octave summation works for (9) by the triangle inequality, using $G_M\le M=O(a)$.

## 5. Where the two labels separate

Assume $0<h<1$, and condition on seeing both labels in the full window. Assign to index $i$ the coordinate
$$
                      z_i=\frac{q_i(M)-(M-a)/2}{a}.
$$
There are a random $U_X$ and a binary $S_X$ such that in this conditional law
$$
 (U_X,S_X)\ \Longrightarrow\
       \operatorname{Unif}[0,\Gamma_0]\otimes\operatorname{Bernoulli}(1/2).
$$
For every fixed $\varepsilon>0$, with conditional probability tending to one, **all** members with $z_i<U_X-\varepsilon$ have label $S_X$, and all with $z_i>U_X+\varepsilon$ have label $1-S_X$. This describes the ordering by early counts.

Here are details. The [early range theorem](CollatzEarlyRange.md) gives Hausdorff convergence of the set of $z_i$ to $[0,\Gamma_0]$ in probability before conditioning. It still holds after conditioning. For any exceptional prefix event of probability $o(1)$, apply (9) in both orientations on that event, using $G_M=O(a)$. Its intersection with a mixed window has probability $o(a/\sqrt x)$.

Sort the list by $z_i$, breaking ties by index. Fix an integer $l\ge2$ and select the two ends and one representative nearest each interior grid point $j\Gamma_0/l$, in order, allowing repeated representatives and zero spans. Divide the list into $l$ consecutive pieces overlapping at the selected endpoints. By (9) applied to a piece and to its two endpoints, each piece is mixed with conditional probability $1/l+o(1)$, and has opposite endpoint labels with the same probability. Each endpoint orientation costs $1/(2l)+o(1)$. These claims follow by taking expectations in (9) before dividing by the full mixed probability, since every piece span divided by $a$ tends to $\Gamma_0/l$ and is bounded. A mixed list has at least one mixed piece. Since the expected number given mixing tends to one, with conditional probability tending to one there is exactly one and it has opposite endpoint labels.

Take $S_X$ to be the first label and $U_X$ the coordinate of the first subsequent member with a different label. On the event just described all ambiguity lies inside the unique mixed piece. Its two coordinates at the ends approach consecutive grid points. First keep the grid fixed and then increase $l$ to obtain both conclusions.
