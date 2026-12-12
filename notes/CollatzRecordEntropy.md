# Entropy of an exact Collatz landing record

[Grid coupling](CollatzGrid.md) (G) · [Landing variation](CollatzLandingVariation.md) (LV) · [Exact clocks](CollatzExactClock.md) (EC) · [Record spectrum](CollatzRecordSpectrum.md) (RS)

Choose integers $1\le R\le X$, let $n$ be uniform in $[X,2X)$
on the integers, and put
$$
      Y=X/R,\qquad x=\log_2 Y,\qquad M=R\sqrt{1+x}.
$$
Follow the shortcut map from $n$ until the first visit to $[1,R]$.
Write $Z$ for the record $(y,t,q)$ of landing site, elapsed time and
odd count, assigning one extra symbol $\infty$ to nonarrival.
Set $h=\Pr(Z\ne\infty)$. Use entropy and logarithms in bits.

**Theorem.** With absolute constants, uniformly in both parameters,
$$
      H(Z)= h\log M+O(1).                                         \tag{1}
$$
The same holds with only $(y,t)$ recorded on arrival.
For $j=0,1,\ldots$ put
$$
      Q_j=\max_{\substack{A\text{ finite records}\\ |A|\le M2^{-j}}}
                    \Pr\{ Z\in A\}.
$$
The maximum excludes the extra symbol. We have
$$
                     \sum_{j\ge0}\sqrt{Q_j}\ll 1.                 \tag{2}
$$
Conversely for each $\delta>0$ at most $O_\delta(M)$ finite
records suffice for probability at least $h-\delta$.
These conclusions too hold for $(y,t)$.

In particular the additive cost of the time in (1) is
$\tfrac12 h\log(1+x)$ up to bounded error, over and above the
$h\log R$ site budget. There is no assumption of a limit for $h$.

For the Fourier energy of the orthonormal encoding of RS, (2)
implies that no $o(M)$ cells can carry more than $1-h+o(1)$ of the
energy. Its cell entropy is at least $h\log M-O(1)$. Both bounds
also hold for a suitable assignment of scalar signs to records.
This concerns actual records and their spectra. It leaves open
whether every start arrives.

## 1. Coding a finite record

Write $\alpha=\log 3$, $d=1-\alpha/2$, $A_j=j-\alpha N_j(n)$
with $N_j$ the odd count, and $D_j=\log(n/T^j n)$.
Use a fair bit stream and its depth $L_j=j-\alpha P_j$ as in G.
Take its fixed block width $w$ for error exponent 6. We can assume
$x$ sufficiently large. Indeed bounded $x$ gives $X=O(R)$, so raw
input encoding on finite arrivals costs at most $h\log M+O(1)$
including the flag, and the matching lower bounds below will use
only the decoder in that case.

For $s_0\le s\le x/4$ with $s_0>4w+10$ fixed put
$$
                  J_s=\min\{iw>0:L_{iw}>x-s+1\}.
$$
On $[X,2X)$ use G with margin $s+\log R$ simultaneously for the
needed $s$. Outside probability $O(s^{-6})$ we have the agreements
of G (1) through $J_s$. In particular $D_i\le A_i$ and
$|A_i-L_i|\le\alpha w$ up to that date. Since
$L_i\le x-s+1+w$ throughout, there is no visit by $J_s$. Also
$$
      A_{J_s}=L_{J_s}\in(x-s+1,x-s+1+w],\qquad
      A_{J_s}-D_{J_s}\le1.
$$
Hence the state at $J_s$ lies below $2R\,2^s$ and the odd count
has $O_w(1)$ possible values given $s,J_s$. The state and both
costs determine the full future record by determinism.

We use all dyadic $s=s_0 2^i\le x/4$. Take the first successful $s$
or a fallback $s=x$ if none succeeds. Denote this random choice by
$S$. Then $\mathbb E S=O(1)$ and $H(S)=O(1)$ by the preceding
probabilities, taking $s_0$ integral. On fallback, recording the raw
input uses $\log R+S$ bits. For ordinary choices the current state
uses at most $\log R+S+O(1)$ bits. It remains to quantify the
date cost.

Uniformly over the dyadic choices,
$$
             \mathbb E|J_s-(x-s)/d|^2\ll x .                     \tag{3}
$$
Indeed the first grid passage has finite mean $O(x)$ by the
exponential binomial tail for the grid process at every date above
$C x$. Stopping the centered block martingale $L_j-dj$ has second
moment $O(\mathbb E J_s)$ by orthogonality, and the overshoot is
bounded by $w$. For the selected date this gives
$$
  \mathbb E\left[\mathbf1_{\{S\ne x\}}
                  |J_S-(x-S)/d|\right]
      \ll\sqrt x\sum_{s\ne x}\sqrt{\Pr(S=s)}\ll\sqrt x
$$
by Cauchy–Schwarz and the dyadic tail. The expectation can include
a further restriction to finite arrivals.

Record the arrival flag first. On arrival encode $S$ and the
corresponding state or fallback input and, when needed, the odd
count given $S,J_S$. For the date conditional on $S=s\ne x$
compare to a probability on integer dates proportional to
$2^{-|j-(x-s)/d|/\sqrt x}$. Its normalizer is $O(\sqrt x)$.
The resulting cross-entropy contribution after weighting by
arrival and the choice of $s$ is at most $\tfrac12 h\log x+O(1)$.
This proves the upper bound in (1). The auxiliary coding data need
not be functions of the record, since they determine it.

Also with probability at least $1-\delta$ we can use bounded $S$
and a date in a fixed multiple, depending on $\delta$, of $\sqrt x$
from $x/d$ by (3). For large $x$ these choices exclude fallback.
Their total number of codes is $O_\delta(M)$, proving the stated
list upper bound. Bounded $x$ for this purpose, with the bound allowed
to depend on $\delta$, again permits raw input coding.

## 2. Counting records in arbitrary lists

For $R\ge2$ write $b=\log R$. Use the decoder
$\widehat n=y\,2^t3^{-q}$ on finite records. LV §4 gives, for $K\ge1$,
$$
    \Pr\{Z=\infty\text{ or }|\widehat n-n|>K Y\}
                      \ll K^{-1}+(1+b)^{-6}.                      \tag{4}
$$
Use G with margin $b/2$ and exponent 6 to retain the indicated
error in that proof. Bounded $R$ is covered by increasing the
constant. We recall that on the global grid success used there,
the actual depth and the logarithmic descent differ by at most
one up to the visit, for all sufficiently large $R$. Thus
$$
      x\le A_t\le x+3,\qquad A_i\le x+3\quad(0\le i\le t).         \tag{5}
$$
Indeed before the visit the state exceeds $R$, and at the visit
it exceeds $R/2$. This gives **only boundedly many choices for $q$
given $t$** on that event. In what follows we discard global
grid failure once in the estimates using (4)–(5).

Let $A$ be any list of $L$ finite records, even if specifying just
$(y,t)$. From (4)–(5),
$$
            \Pr(Z\in A)\ll K L/R+K^{-1}+(1+b)^{-6}.                \tag{6}
$$
There are $O(L)$ decoder centers, each with $O(KY)$ possible starts.
We sharpen this for $s_0\le s\le x/4$ to
$$
         \Pr(Z\in A)\ll
              Ks L/M+K^{-1}+s^{-6}+(1+b)^{-6}.                   \tag{7}
$$
For this take $s_0$ sufficiently large. Write $J$ for the first
positive grid date $iw$ at which the **actual** depth exceeds
$x-s+1$. Under (5) this date is at most $t$, since at the last
grid date at or before $t$ the depth is at least $x-w$.
Under global grid success $J$ equals $J_s$ of §1 on the fair stream
for that global comparison. Furthermore
$$
             0\le t-J\le Cs                                      \tag{8}
$$
except on an additional event of probability $O(e^{-cs})$.
In fact take $k$ a multiple of $w$ comparable to $Cs$.
If $t>J+k$, then $L_{J+k}\le x+3$ by (5) and the grid agreements.
But after the fair grid crossing $J_s$ the next $k$ increments are
fresh, and their sum exceeds $s+2$ outside exponentially small
probability for $C$ large enough. This upper bound does not condition
on the success of any comparison.

Now cover the decoder neighborhoods of radius $K Y$ on the octave
by $O(K L)$ cells of a fixed grid of consecutive integer intervals
of length $H=\lfloor Y\rfloor$, starting at $X$. Use a full last
cell even if it extends beyond $2X$. In any cell apply G independently
as a statement about the **unconditional uniform law there**, with
the same exponent and $w$, taking margin $s+\log H-x$.
This lies in $[s-1,s]$ and gives precisely the depth $x-s+1$.
Across all cells the failure cost is $O(s^{-6})$, since the
sum of their lengths divided by $X$ is bounded. This cost is paid
once even if decoder neighborhoods overlap.

For one candidate record in one of its cells, on local success $J$
equals the **local** fair grid crossing. For a fixed possible
date $j$,
$$
       \Pr(J_s=j)\le\Pr\{x-s+1<L_j\le x-s+1+w\}\ll x^{-1/2}
$$
by the binomial atom bound and $j\gg x$ on this event.
Therefore (8) costs $O(s/\sqrt x)$ on the local fair marginal.
Multiply by $H/X\le1/R$ and sum over the $O(KL)$ candidate
record and cell pairs. This proves (7). To clarify the use of two
streams, one may draw their conditional laws independently given the
start. Neither is required to be fair after conditioning on the
other or on the observed record. We use the global marginal to pay
for all exceptions to (8), and the local marginals on the fixed
cells to count dates in deterministic intervals.

Finally EC (2) with the shortcut clock gives a different estimate,
uniform even at bounded $R$,
$$
                       \Pr(Z\in A)\ll L/\sqrt{1+x}.              \tag{9}
$$
Indeed every listed finite record is a first visit to its site
at its specified time. Enlarge the octave to $[1,2X]$ at bounded
cost in probability and use $\log(2X)\ge 1+x$.

## 3. Summing the estimates

Use also $b=\log R$ at $R=1$. When $j\ge b$, (9) gives
$Q_j\ll 2^{b-j}$. For $0\le j<b$, (6) and (7) give
$$
           Q_j\ll 2^{-j/4}+(1+b)^{-6}.                           \tag{10}
$$
Indeed for $j\ge\log(1+x)$ take $K=2^{j/4}$ in (6). Otherwise
for large $x$ take $K=2^{j/4}$, $s=s_0 2^{j/4}$ in (7).
Bounded $x$ in this latter case means bounded $j$, covered by
$Q_j\le1$. These two summable ranges prove (2).

Sort the finite atom probabilities $p_i$ of $Z$ in decreasing
order starting at $i=1$. Then $p_i\le1/i$, so
$$
    h\log M-H(Z)
       \le\sum_i p_i\big(\log(M/i)\big)_+
       \le\sum_{j\ge0} Q_j=O(1).
$$
This proves (1) also for the reduced record, since (6)–(9) never
needed $q$ in specifying the list.

## 4. The Fourier consequence

Use either of the spectral measures of RS on the unit circle,
with cells indexed by $\lfloor X\xi\rfloor$. Write $P_j$ for the
largest mass in at most $M2^{-j}$ cells. We show that
$$
                       \sum_{j\ge0}(P_j-(1-h))_+\ll1 .            \tag{11}
$$
This suffices for the asserted list bound by monotonicity, and
for the entropy lower bound by the same sorted-atom argument,
applied now to the cell probabilities. In fact
$\log M-H(\lfloor X\xi\rfloor)\le\sum_{0\le j\le\log M}P_j$.

For orthonormal labels the individual record indicators contribute
additively. The nonarrival contribution is at most $1-h$ in total.
Each finite record of probability $p_i$ contributes at most $p_i^2$
per cell by the elementary Fourier bound. Thus with
$L=\lfloor M2^{-j}\rfloor\ge1$ the first $L$ finite records cost at
most $Q_j$ in total, and all later ones cost at most
$L\sum_{i>L}p_i^2\le Lp_{L+1}\le Q_j$ on these cells.
This proves (11).

For scalar signs choose them independently and fairly on all records,
including nonarrival. At index $j$ with $L\ge1$, set
$r=\lfloor M2^{-\lfloor j/2\rfloor}\rfloor\ge L$.
On the finite records of rank above $r$, the expected sum of
squared cell masses for the restricted sign function is $O(1/r)$.
Indeed each probability is at most $1/r$, so apply the fourth-moment
estimate of RS §4, which uses only this atom bound and a total
probability of at most one. By Cauchy–Schwarz the expected maximum
mass on $L$ cells from these ranks is $O(\sqrt{L/r})$.
Adding the first $r$ finite records and squaring by the triangle
inequality, the expected maximum mass on $L$ cells for the function
restricted to finite records is
$$
                    O\big(Q_{\lfloor j/2\rfloor}+2^{-j/4}\big).
$$
For any choice of cells the nonarrival part has mass at most $1-h$.
The expected positive excess over $1-h$ for the full function is
therefore at most a constant times
$\sqrt{Q_{\lfloor j/2\rfloor}}+2^{-j/8}$ by the same triangle
inequality and Jensen. This applies to the maximum as well since
the finite part already used a maximum. Sum by (2) and choose
signs attaining (11) for both conventions at once by adding their
two objectives.

The constants concern the unconditioned law and the actual arrival
probability. For instance when $R$ stays fixed there may be positive
nonarrival mass. No estimate here requires that this mass be zero.
