# Matching Collatz parity counts on a fixed grid

Let $T(n)=n/2$ or $(3n+1)/2$ according as $n$ is even or odd,
$N_j(n)$ the number of odd inputs to the first $j$ steps, and
$\alpha=\log_2 3$, $d=1-\alpha/2$. Sample $n$ uniformly in
**any** interval of $N$ consecutive positive integers and put
$x=\log_2 N$. On a stream of independent fair bits write $P_j$
for the number of ones through the first $j$ bits. Set
$$
       L_j=j-\alpha P_j,\qquad A_j=j-\alpha N_j(n),\qquad
       D_j=\log_2(n/T^j n).
$$
All three start at zero. The fair and actual first passage times
are $\sigma(z)=\inf\{j:L_j>z\}$ and $\tau(z)=\inf\{j:D_j>z\}$,
possibly infinite.

**Theorem.** For each fixed $A>0$ there is a fixed positive integer
$w=w_A$ and a coupling of the start and the fair bits such that for
every $1\le R\le x$, outside probability $O_A(R^{-A})$, the following
hold. Stop at the first positive multiple $J$ of $w$ at which
$L_J>x-R+1$. Then
$$
 \begin{aligned}
       N_{iw}(n)&=P_{iw} &&(0\le iw\le J),\\
       \max_{iw\le j\le(i+1)w} A_j
          &=\max_{iw\le j\le(i+1)w} L_j &&(0\le iw<J),\\
       |N_j(n)-P_j|&\le w,\quad 0\le A_j-D_j\le2^{-R/2} &&(0\le j\le J).
 \end{aligned}                                                       \tag{1}
$$
In particular the joint law of all complete block counts through this
fair stopping point can be copied from one stream of independent
$\operatorname{Bin}(w,1/2)$ variables up to the stated error.
The coupling is the same for all $R$. For the actual process one
may equivalently define the grid stopping point using $A_{iw}$.
There is no claim of agreement of the individual parity bits.

For every real $0\le z\le x-R$, on the same event,
$$
            \sigma(z)-w\le\tau(z)\le\sigma(z+2^{-R/2})+w .          \tag{2}
$$
In particular this controls the counts up to the first actual
strict passage below $n2^R/N$. At a single prescribed $z$ in
this range and any $t\ge0$ we have
$$
   \Pr\{|\tau(z)-\sigma(z)|>w+t\}
                  \ll_A R^{-A}+e^{-ct}.                            \tag{3}
$$
For the supremum over these $z$, the same bound holds with
$w+t$ replaced by $w+C\log(2+x)+t$.
Thus whenever $R\to\infty$ the uniform error in the cumulative
counts is bounded by a constant with probability tending to one.

This result uses the comparison from [the finite deadline
theorem](CollatzDeadline.md), abbreviated FD, with a different
finite digit estimate. It needs neither FD's barrier input nor the
Subspace Theorem. [The simultaneous passage argument](CollatzPassage.md)
gives smaller exceptional probabilities at the cost of larger errors
in the counts. Our extra ingredient is to retain a short description
of each block in every digit comparison. Its entropy cost can be
made small per bit, even with the block size fixed.

## 1. A digit estimate with block data

All entropies here use base two. For $l$ independent fair parity bits
write $s$ for their count of ones and $Z$ for their affine numerator
as in FD §2, so $2^l T^l(v)=3^s v+Z$ for this parity word.
Partition the positions by cutting at every $w$th boundary with
any choice of phase, so only the two end pieces may have length
less than $w$. For each piece record its count and the position
and count at the first maximum of its local depth
$i-\alpha \#\{\text{ones through }i\}$, including position zero.
Denote the list of these data by $F$. Thus
$$
                  H(F)\le3(l/w+2)\log_2(w+1).                     \tag{4}
$$
The data still determine $s$. Subdividing any piece refines the
information since the data of two consecutive subpieces determine
those of their concatenation.

For a choice of partition define
$$
 U_F(l,j)=\sum_f\sup_\phi
          |\mathbb E[\mathbf1_{\{F=f\}}\phi(Z)]|.
$$
Here, with $s$ given by $f$, the test is real, bounded by one in
absolute value, of period $3^{s+j+1}$, and sums to zero on the
three residues over each residue modulo $3^{s+j}$. Write $U_w(l,j)$
for the maximum over phases. We claim that given any $A>0$ we may
choose $w$ so that
$$
                 U_w(l,j)\ll_A l^{-A-3}\quad(0\le j<w).             \tag{5}
$$

First for a single partition and $k\le l/10$,
$$
                \sum_{j<k}U_F(l,j)\ll\sqrt{k(H(F)+1)}.             \tag{6}
$$
Indeed the word is determined by $Z$ and $s$ by parity peeling, so
$H(Z\mid F)=l-H(F)$. Also $\mathbb E\sqrt{Z/2^l}=O(1)$ since the
nonnegative affine offset is updated by multiplication by $1/2$
or $3/2$ with equal probabilities, followed by addition of zero or
$1/2$ respectively. Its square-root moment contracts up to a constant.

Let $Q=\lfloor Z/3^{s+k}\rfloor$, $V=Z\bmod3^{s+k}$. Then
$$
            H(Q\mid F)\le\mathbb E(l-\alpha(s+k))_++O(1).
$$
For fixed $F$ compare the distribution of $Q$ by nonnegative
relative entropy to probabilities proportional to
$M^{-1}(1+q/M)^{-2}$ for $q\ge0$, where
$M=\max(1,2^l/3^{s+k})$. Their normalizing sum is at most two.
The conditional entropy is at most $\log_2 M+1$ plus the conditional
mean of $2\log_2(1+Z/2^l)$, whose unconditional mean is bounded
by the moment estimate. By the entropy chain rule and the binomial
tail $\mathbb E(\alpha(s+k)-l)_+\ll1$ we obtain
$$
       \mathbb E[\alpha(s+k)]-H(V\mid F)\le H(F)+O(1).
$$
The left side is the sum of the mean relative entropies of the
successive ternary digits against the uniform law, conditioning
on $F$ and all lower digits. This identity is applied separately
for each $f$, with $s+k$ digits. At digit $s+j$ the corresponding
test has zero mean for a uniform digit. Pinsker's inequality bounds
its conditional expectation in absolute value by a constant times
the square root of that digit's relative entropy. Summing over
the last $k$ digits by Cauchy–Schwarz proves (6).

## 2. Amplification with a variable cut

Put $n=\lfloor l/100\rfloor$ and suppose $n\ge w^2$. In reverse
chronological order split $l$ into a prefix and three pieces of
lengths $96n,t,n$, where $\lceil n/2\rceil\le t\le n$.
Subdivide the block data at these cuts, keeping the orientation
of each piece's internal data chronological. In this refinement the
different pieces are independent.

The product estimate of FD §2 applies with the data in place of
total counts. Explicitly, if the later chronological piece has
data $f$ giving $b$ ones and the earlier piece has length $m$ and
data $g$ giving $c$ ones, the full numerator is
$2^m Z_f+3^b Z_g$, where each subscript indicates the piece.
For fixed $Z_f$ the test in $Z_g$ is centered at digit $c+j$.
Averaging it with the indicator of $g$ therefore costs at most
the $g$ summand of $U$ for this earlier piece. The resulting
function of $Z_f$ is centered at digit $b+c+j$ since $2^m$ is
a ternary unit. This proves the product estimate. Refining the
data can only increase the upper bound by the triangle inequality.

Bound the prefix by its total mass one, and the spacer of length
$t$ with count $c$ by $m(t,c)=2^{-t}\binom tc$, summing all
its finer data. For the length-$n$ piece write $b_g$ for the
count given by $g$ and $u_g$ for its summand at offset $j$.
These numbers are independent of $t$. The remaining length-$96n$
piece has a partition $F_r$ depending on $t$ only via $r=t\bmod w$.
Thus, for each $t$,
$$
 U_F(l,j)\le\sum_g u_g
         \sum_{c=0}^t m(t,c)\,U_{F_r}(96n,c+b_g+j).                \tag{7}
$$

We average over all indicated $t$. Counts $c<n/8$ contribute
$O(e^{-c_1 n})$ inside the sum over $g$ by Hoeffding. For each
$c\ge n/8$ and each residue $r$ we have
$$
      \sum_{t\equiv r\bmod w}m(t,c)\ll1/w ,
$$
even summing over all $t\ge0$. Indeed this sequence as a function
of $t$ is unimodal by the ratio of consecutive terms, has total
two by the binomial series, and maximum $O(c^{-1/2})$ by the central
binomial bound. A residue class sum differs from the average by at
most twice this maximum, by summing the oscillations on successive
length-$w$ intervals. Here $c^{-1/2}\ll1/w$.

For $j<w$ all offsets in (7) are at most $3n$. Summing in $c$ for
each fixed $r$ and using (6) at $k=3n+1$ bounds the average inner
sum by
$$
 O(e^{-c_1 n})+
 O\left(\frac1{nw}\sum_{r=0}^{w-1}\sqrt{n(H(F_r)+1)}\right)
            \ll\sqrt{\log_2(w+1)/w}.
$$
By (4) the implied constant is absolute. Taking $w$ large enough
makes the multiplier at most $100^{-A-3}$, uniformly over the
original phase. Thus $U_w(l,j)\le100^{-A-3}U_w(n,j)$.
Iterate until $n<w^2$ and use $U_w\le1$ for the remainder.
This proves (5).

## 3. Coupling through every sufficiently large residual scale

First take the interval $[X,X+N)$ with $X\ge N$. Put $\theta=X/N$.
The ordinary sample at real scale $y$ is $\lfloor2^y u\rfloor$ for
$u$ uniform on $[\theta,\theta+1)$. At $x$ this gives the desired
uniform law. Choose $w$ as in (5) and let $y_*$ be a sufficiently
large constant depending only on $A$.

At $y>y_*$ take $l=w\lfloor y/(4w)\rfloor$. There is a coupling
of an ordinary sample $n_0$ at $y$, a fair word of length $w$ with
$p$ ones and a new sample $n_1$ whose conditional law given this word
is ordinary at $y-w+\alpha p$, such that except on probability
$O_A(y^{-A-3})$ the following hold.

* The first $w$ parities of $n_0$ are the fair word.
* The remaining list of block data for $n_0$ from time $w$ onward
  equals the full list for $n_1$, using consecutive blocks of length
  $w$ on both sides.

Here is the construction. In (7)–(8) of FD take $k=w$, $D=1$.
Use a uniform low residue $r$ modulo $2^w$, recording its fair
parity word. Up to errors $O(2^{w+l-y})$ the two inputs to the
comparison after exposing this word have forms
$$
       3^p(2^l z+i)+b,\qquad 3^p(2^l z'+i')+b',
$$
where $b=T^w r$, $b'$ is uniform on $[0,3^p)\cap\mathbb Z$,
$i,i'$ are uniform modulo $2^l$ in their respective marginals,
and the quotients have the law of $\lfloor2^{y-w-l}u\rfloor$.
Each marginal uses independent choices. The stated errors come
from the two incomplete periods. In fact, conditional on $r$,
the nominal first input is $T^w$ applied to
$2^w(2^l z+i)+r$. The second nominal input uses full periods
of length $3^p2^l$ at scale $y-w+\alpha p$.

Both words of the following $l$ parities are fair since each stride
is odd. After those steps each state has form $3^{p+s}z+c$ or
its primed counterpart with
$$
        0\le c\le4\cdot3^{p+s},\qquad
        2^lc\equiv Z+3^s b\bmod 3^{p+s}.
$$
Take the data $F$ for all $l/w$ blocks, so $s$ is determined.
The laws of $(F,c\bmod 3^{p+s})$ differ by at most
$\sum_{j<p}U_w(l,j)$ in total variation. Indeed test an indicator
of the displayed pair, multiply the residue by $2^l$ by relabelling,
and erase the highest $p$ digits one by one by uniform averaging.
The difference at each step, after the fixed shift $3^s b$, is
a centered test at the corresponding digit. All tests may depend
on $F$, and erasing the $p$ digits exactly averages the new shift
$3^s b'$. Apply (5).

Match the two joint laws maximally and draw the other residue
data conditionally. On a match translate the fresh quotient by
at most four to make the states identical, paying another
$O(2^{w+l-y})$ in total variation by its interval length. These
operations precede drawing the quotient, except for the translation
itself. The comparison now preserves every one of the first $l/w$
blocks and also all later ones by determinism. Correcting the
boundary laws by maximal couplings gives the exact required
marginals with the claimed total error.

Draw one infinite fair stream and write
$$
                        y_i=x-L_{iw}.
$$
Use the single replacement for each successive word of length $w$
until the first $y_i\le y_*$. This stopping index is finite almost
surely by positive drift of the fair depth. To specify the joint law
draw an ordinary sample at the stopped scale, then proceed backwards,
drawing each preceding sample by the conditional law in the single
replacement given that word and the next sample. Given the past words
before a used step, its triple has the single replacement law.
This follows by backward induction for a deterministic cap on the
number of steps, then by sending the cap to infinity since the
construction is unchanged on paths that have already stopped.
Consequently the probability of a failed comparison at any used step
with $y_i\ge R-1$ is at most
$$
                 O_A\left(\mathbb E
                     \sum_{i\ge0:\ y_i\ge R-1} y_i^{-A-3}\right)
                         \ll_A R^{-A-2}                            \tag{8}
$$
for $R$ large. Indeed the expected number of visits to each unit
interval is bounded uniformly. After its first visit, the probability
of being there again $m$ steps later is at most
$\Pr(L_{mw}\le1)$ by independent increments, summable by Hoeffding
since $d>0$.

Take $R>y_*+2$. Every step before reaching the grid time $J$ has
$y_i\ge R-1$. Thus except for the failures in (8), repeated equality
of the remaining block lists gives precisely the fair block data
on the first $J/w$ blocks of the original sample. This proves
the two equalities in (1) and the count inequality.

Finally $T^j n\ge 2^{-A_j}n$ and $n\ge N$. For $iw\le j<(i+1)w\le J$
we therefore have $T^j n\ge2^{y_i-w}$. By the affine correction at
each odd step,
$$
           0\le A_j-D_j\le\sum_{b<J}\frac1{3\log(2)\,T^b n}
                        \ll_w\sum_{i:\ y_i\ge R-1}2^{-y_i}
                              \qquad(0\le j\le J).
$$
The last sum has expectation $O_w(2^{-R})$ by the same visit
bound. Markov's inequality proves the slightly stronger correction
bound $2^{-2R/3}$ outside probability $O_A(R^{-A})$.

## 4. All intervals and the crossing clocks

If $X<N$, split $[X,X+N)$ by repeatedly taking $[\lceil U/2\rceil,U)$
from the current upper endpoint $U$ while $U>2X$, then take the
remainder if nonempty. Each piece has length $N_i$ at most its left
endpoint. Sample a piece with probability $N_i/N$ and use its
coupling above, which preserves the fair law. For the analysis set
$x_i=\log_2 N_i$, $R_i=R+x_i-x$. The pieces with $R_i<3R/4$
have total relative length $O(2^{-R/4})$ by geometric summation.
On each other piece $x_i-R_i=x-R$ and $2^{-2R_i/3}\le2^{-R/2}$.
This proves (1) without restriction on $X$.

For $z\le x-R$ both $\sigma(z+2^{-R/2})$ and $\tau(z)$ are at most
$J$ by (1). When $D_j>z$ the maximum of $A$ in the block containing
$j$ exceeds $z$, so the fair depth crosses by the end of that block.
When $L_j>z+2^{-R/2}$, the actual depth crosses $z$ by the end of
that block by the matched maximum and the correction bound.
This proves (2).

For prescribed $z$, after $\sigma(z)$ the stream is fresh and a
further increase of one suffices. Thus the probability of needing
more than $t$ further steps is at most $\Pr(L_{\lfloor t\rfloor}\le1)$,
which proves (3) by Hoeffding. For the uniform version, except for
probability $O(e^{-cx})$ all $\sigma(z)$ with $z\le x$ are at most
$\lceil 2x/d\rceil$, again by Hoeffding. Union bound over these
possible starting times with $C\log(2+x)+t$ further steps, taking
$C$ sufficiently large. The additional $O(e^{-cx})$ term is
absorbed into $O_A(R^{-A})$.

## 5. Additional prescribed observations

The comparison can keep considerably more information than the grid.
Here is one quantitative form. Fix $A>0$, $0<\epsilon<1/2$ and
positive integers $b,r$. Allow $w$ and implied constants to depend
on all four parameters.

**Additional observations theorem.** For any specified $1\le R\le x$,
choose in advance up to $R^{1/2-\epsilon}$ arbitrary positive bit
positions and up to $b$ intervals of at most $R^{1-\epsilon}$
consecutive positive bit positions each. The coupling of (1)–(2)
can be chosen so that with the same exceptional probability
$O_{A,\epsilon,b,r}(R^{-A})$ the following also hold.

* On every chosen position $i\le J$ the parity of $T^{i-1}n$ is
  the $i$th fair bit, and $N_i(n)=P_i$.
* For each binary string of length at most $r$, its number of
  occurrences, including overlaps, in the first $iw$ parities
  equals its number in the first $iw$ fair bits for every $iw\le J$.

Here the coupling can depend on $R$ and the chosen positions.
For example, for any fixed $0<\lambda<1$, the law of all bits
on the chosen positions up to time $(1-\lambda)x/d$ differs
in total variation from independent fair bits by $O(x^{-A})$
when their stated size bounds use $R=\lambda x/2$. This follows
because $\Pr(J<(1-\lambda)x/d)\ll_\lambda e^{-c_\lambda x}$
by a union bound over binomial tails.

First augment the data in every grid piece by all pattern counts
in question and its first and last $\min(r,\text{length})$ bits.
Concatenation determines the new data since all occurrences
straddling a boundary are determined by these end bits. This changes
only the constant in (4), now depending on $r$. Next mark every bit
in each whole grid block meeting a selected position or interval.
Matching these marked bits in addition to the grid data gives
the claims, since the starting count of every such block is known.
In any comparison we therefore have at most $wR^{1/2-\epsilon}$
individual marks and $b$ marked intervals of length at most
$R^{1-\epsilon}+2w$. The positions in that comparison are
translated according to its time of occurrence in the full stream.

We check (5) with these refinements for comparison lengths
$l\ge R/10$, assuming $R$ sufficiently large. For data $F$ on
any piece let $F'$ refine them by revealing $q$ additional
parity bits there. We have
$$
          \sum_{j\ge0}(U_{F'}(l,j)-U_F(l,j))^2\ll q,                \tag{9}
$$
with $l$ here the piece length. Indeed replace the conditional law of
digit $s+j$ given $F'$ and all lower digits by its conditional law
given $F$ and all lower digits. With this substitution the tests
depending on the extra data may be averaged given $F$ and the lower
digits, producing an admissible test for $F$. The replacement error
is at most twice the mean total variation of these conditional laws,
so its square is bounded by a constant times the conditional mutual
information between the extra data and this digit given $F$ and the
lower digits, by Pinsker and Cauchy–Schwarz. The differences in (9)
are nonnegative by refinement. The chain rule conditional on each
$f$ bounds the sum of the information terms by $H(F'\mid F)\le q$.
This proves (9).

In applying (7) retain the information at marked positions on each
piece. Iterate on the earliest chronological piece of length $n$,
retaining all its marks. Use the iteration only while
$n\ge l_0^{1-\epsilon/2}$, where $l_0$ is the initial comparison
length. If the region of positions $(n,l]$ of the current word
meets one of the $b$ marked intervals, use only the bound one on
the multiplier of the earliest piece. These regions are consecutive
disjoint ranges as the iteration shrinks $l$ to $n$. Each is longer
than any marked interval for large $R$ since $l_0\ge R/10$.
Thus at most $2b$ iterations use this trivial bound.

In all other iterations the length-$96n$ data have at most
$q\le wR^{1/2-\epsilon}$ additional individual bits. At each fixed
$t,g$ apply (9) in the sum over $c$ in (7). The extra cost in the
multiplier is
$$
      O\left(\sqrt{q\sum_c m(t,c)^2}\right)
                =O(\sqrt q\,n^{-1/4})=o(1),
$$
uniformly since $\max_c m(t,c)\ll n^{-1/2}$ and
$n\ge l_0^{1-\epsilon/2}$. This step permits the additional
positions to vary arbitrarily with $t$. The remaining data on that
piece depend only on the phase $t\bmod w$, so §2 applies as before.

There are at least $(\epsilon/2)\log_{100} l_0-O(1)$ iterations.
Take $w$ sufficiently large depending on $A,\epsilon,r$, and then
$R$ sufficiently large, to make the multiplier on the nontrivial
iterations at most $100^{-3(A+3)/\epsilon}$. This proves (5)
for the refined data in the required range, uniformly in the marks.
In §§3–4 the only comparisons requiring an estimate have
$y_i\ge3R/4-1$ and hence $l\ge R/10$. On success the entire list
of refined data agrees after each removal of one fair block, since
the forward states agree exactly beyond the comparison window.
The same construction and estimates prove the additional
observations theorem.

## 6. Independence from terminal labels

For $0<\eta<1$ allow any label $\mathcal L$ on positive integers with
$$
   \mathcal L(Tm)=\mathcal L(m)\qquad(m>2^{(1-\eta)R}).             \tag{10}
$$
Its range is countable. This includes the first landing site at
any threshold at most $2^{(1-\eta)R}$, retaining a separate value
for failure ever to land. It also includes the eventual minimum
clipped to this threshold, recording only a failure symbol when
the minimum exceeds it.

**Independence theorem.** Suppose the interval $[X,X+N)$ has
$X/N$ bounded. Take the list of data in §§1 or 5 through the first
positive grid time with $A_{iw}>x-R+1$, including the data of that
last block. Use a failure symbol if no such time exists.
Uniformly in (10), the joint law of this list and $\mathcal L(n)$
is within $O(1/\log(2+R))$ in total variation of the product of

* the list for independent fair bits stopped at $J$, and
* the natural limiting distribution of $\mathcal L$.

With the classical lower bound for linear forms in logarithms the
error is $O(R^{-c})$ for $c=1/(2D+2)$ as in §6.1. Constants here may also
depend on $\eta$ and the bound on $X/N$. In particular positive
density terminal events with densities bounded away from zero
permit conditioning on those events with the same order of error.
The convergence of the periodic-grid and extra parity observations
here is in total variation, stronger than convergence after scaling
the counts. See [Leen's fate and clock theorem](https://doi.org/10.5281/zenodo.23269488)
for joint weak convergence of the minimum and the rescaled clocks.

### 6.1 Uniform density estimate

We give a variant of [the natural density proof](CollatzNaturalDensity.md)
to keep track of the threshold. For a test $f$ of the label valued
in $[0,1]$, extend to zero by a value in $[0,1]$ and set
$$
             F(y)=\int_0^1 f(\lfloor 2^y u\rfloor)\,du.
$$
This is Lipschitz with absolute constant by the endpoint bound.
For $y\ge(1-\eta/2)R$,
$$
 F(y)=\tfrac12(F(y-1)+F(y-1+\alpha))+O_\eta(y^{-4}).                \tag{11}
$$
Indeed, first round $2^y$ down to an even integer $2m$, costing
$O(2^{-y})$. Shifting by $T$ yields the average over $[0,m)$
and the average over $3i+2$, $0\le i<m$, with weight half each,
up to $O(2^{(1-\eta)R-y})$. To replace the latter by the average
over $[0,3m)$ apply the comparison of FD §2 with one ternary digit,
using $l=\lfloor\eta y/16\rfloor$ comparison bits. The error
probability for equal states at step $l$ is
$O(l^{-13}+2^l/m)$ by FD (6)–(8) and the boundary periods.
Here only the ordinary digit estimate is needed. Discard starts
at most $2^{(1-\eta)R+l}$ in each marginal as the label could
change during these steps. Their relative mass is exponentially
small in $y$. Restoring the real endpoints proves (11).

Put $Y=(1-\eta/4)R$. For $y\ge Y$ iterate (11) for
$k=\lfloor\eta y/16\rfloor$ steps, both from $y$ and from $y+\alpha$.
All intermediate scales exceed $(1-\eta/2)R$. The two averages
at $y-k+\alpha p$ use a binomial law and its translate by one,
whose total variation distance is the largest binomial atom by
unimodality. Thus $|F(y+\alpha)-F(y)|\ll_\eta y^{-1/2}$.
Applying (11) at $y+1$ gives the same estimate for
$|F(y+1)-F(y)|$.

Fix $Q\ge2$ and take two consecutive continued fraction convergents
$p_i/q_i,p_{i+1}/q_{i+1}$ to $\alpha$ with $q_i\le Q<q_{i+1}$.
Put $q=q_{i+1}$. Each $0\le u\le1$ is within $2/q$ of
$b\alpha-a$ for some $0\le b<q$ and integer $a$ of size $O(q)$,
nonnegative apart from the case below.
Indeed the fractions $bp_{i+1}/q$ give the full grid modulo one
and replacing $p_{i+1}/q$ by $\alpha$ costs at most $1/q$.
For $u$ nearest 1 on the grid one may take $b=0$, $a=-1$.
Compare $F(y)$ and $F(y+u)$ by going up by $b\alpha$ and $a$
respectively, using the one-shift directly in the last exceptional
case. The Lipschitz estimate gives
$$
          \sup_{0\le u\le1}|F(y+u)-F(y)|
                       \ll_\eta q_{i+1}/\sqrt y+1/Q.
$$
Since $|q_i\alpha-p_i|<1/q_{i+1}$ and $|3^{q_i}-2^{p_i}|\ge1$,
we have $q_{i+1}\ll3^Q$. Taking $Q=\lfloor(\log_3 y)/4\rfloor$
gives $O_\eta(1/\log y)$.
For a power rate, take $D$ such that $|b\alpha-a|\gg b^{-D}$ for all
positive integers $b$ and integers $a$. Such a $D$ exists by
[Baker and Wüstholz](https://doi.org/10.1515/crll.1993.442.19)
and one may take $D=4.116201$ by
[Bondareva, Luchin and Salikhov, Theorem 1](https://www.chebsbornik.ru/jour/article/download/422/362)
applied with zero constant term. Then $q_{i+1}\ll Q^D$.
Taking $Q=\lfloor y^c\rfloor$ gives $O_\eta(y^{-c})$ for
$c=1/(2D+2)$, in particular $c>0.0977$ at the stated $D$.

From any $z>Y+1$ iterate (11) until $z-L_j\le Y+1$. This occurs
almost surely with stopped scale in $[Y,Y+1]$. The expected sum
of the errors is $O_\eta(Y^{-3})$ by the unit-interval visit bound
of §3 with step length one. Equivalently stop first at a deterministic
cap and take limits by bounded convergence and summability of errors.
Consequently the oscillation of $F$ over the entire tail $[Y,\infty)$
is $O_\eta(1/\log Y)$ or $O_\eta(Y^{-c})$ respectively.

For each fixed label these estimates hold at arbitrarily large $R$
and are uniform over all its tests. The prefix laws are Cauchy in
total variation and hence have a natural limiting distribution
$\mu_{\mathcal L}$ by completeness of $\ell^1$. The same oscillation
bounds control the error at every $y\ge Y$. Subtracting two prefix
integrals, the sample $\lfloor2^y u\rfloor$ with $u$ uniform on
$[\theta,\theta+1)$, $\theta\ge1$, has label law within
$O_\eta(\theta/\log R)$ or $O_\eta(\theta R^{-c})$ of this limit.

### 6.2 Applying the estimate

For $X\ge N$, use the construction of §3 with
$l=w\lfloor\eta y/(16w)\rfloor$ and stop the backward construction
at $J$ itself. This is a fresh choice of coupling for this assertion.
All estimates remain valid with constants depending on $\eta$.
In particular in §5 one only needs $l\ge c_\eta R$ with a fixed
positive $c_\eta$, which gives the same proof. During every
successful comparison both trajectories stay above the threshold
in (10) through the times $w+l$ and $l$ respectively, since the
current scale is at least $R-1$. Thus the original and final
ordinary samples have identical labels whenever all comparisons
succeed. Conditional on the fair stream the last sample has
ordinary law at scale $x-L_J\in[R-1-w,R-1)$. This is above
$Y$ for sufficiently large $R$. Before imposing any coupling
success its conditional label distribution is within the error
of §6.1 of $\mu_{\mathcal L}$. Averaging over the stream and
adding the comparison error proves the assertion.

For $X<N$ use the partition of §4, retaining pieces with
$R_i\ge(1-\eta/16)R$. The discarded mass is exponentially small
in $R$. On a retained piece the last scale is at least
$(1-\eta/16)R-1-w>Y$ for large $R$, and all comparison steps
still preserve (10) on success. The weighted sum of the factors
$\theta_i$ from §6.1 is bounded since $(N_i/N)\theta_i$ equals
the left endpoint of the piece divided by $N$, and these endpoints
sum to $O(N)$ by geometric decrease. This proves the independence
theorem.

## 7. Simultaneous residues of two terminal clocks

Keep the setting and interval restriction of §6. Allow any function
$C$ on the positive integers with values in $\mathbb Z^2\cup\{\infty\}$
such that
$$
 C(n)=(1,n\bmod2)+C(Tn)\qquad(n>2^{(1-\eta)R}),                     \tag{12}
$$
where translations fix infinity. An example is the pair consisting
of the first visit time to any target at most $2^{(1-\eta)R}$ and
the number of odd inputs through that visit, with infinity on failure.
It also applies to first passage at any such threshold. These two
coordinates determine the shortcut and ordinary clocks for an aligned
visit by the invertible transformation $(t,s)\mapsto(t,t+s)$.

**Clock residue theorem.** For any positive integer $m$, append
$C(n)\bmod m$ to the joint law of §6. In the comparison product
law take the natural joint limiting law of the terminal label and
the indicator of $C<\infty$. On finite outcomes use an independent
uniform pair in $(\mathbb Z/m)^2$, and on the others retain infinity.
The total variation error is
$$
              O(m/\log(2+R)),\qquad\text{or}\qquad O(mR^{-c})
                                                                  \tag{13}
$$
using respectively the elementary estimate or the linear forms
estimate. In particular these approximations tend to zero for
suitably growing moduli. The statement is for joint probabilities.
Conditioning on a rare finite outcome would require dividing the
error by its probability.

To see this, let $\mu_y$ be the joint law of the label and $C$
at $\lfloor 2^y u\rfloor$ for $u$ uniform on $[0,1)$, with arbitrary
values at zero. Denote translation of the two clock coordinates by
$S_{a,b}$. The proof of (11) preserves the count as well as the
state at comparison, and yields
$$
 \mu_y=\tfrac12 S_{1,0}\mu_{y-1}
       +\tfrac12 S_{1,1}\mu_{y-1+\alpha}
       +O_{\mathrm{TV},\eta}(y^{-4}) .
$$
All scales here are as in §6.1. In the iteration for $k$ steps
the summands for scale $y$ are $S_{k,p}\mu_{y-k+\alpha p}$.
For scale $y+\alpha$ translated by $S_{0,1}$ the same summands occur
with the binomial weights shifted by one. As in that section, for
$y\ge Y$,
$$
  \mu_{y+\alpha}=S_{0,-1}\mu_y+O_{\mathrm{TV},\eta}(y^{-1/2}),\qquad
  \mu_{y+1}=S_{1,0}\mu_y+O_{\mathrm{TV},\eta}(y^{-1/2}).
$$

Take two consecutive continued fraction convergents
$p_i/q_i,p_{i+1}/q_{i+1}$ to $\alpha$ with $q_i\le Q<q_{i+1}$,
$Q\ge2$. For either pair $(p,q)$ the error $|p-\alpha q|$ is
at most $1/Q$. The above shifts, followed by the endpoint bound
between $y+p$ and $y+\alpha q$, show
$$
       \|\mu_y-S_{p,q}\mu_y\|_{\rm TV}
                 \ll_\eta q_{i+1}/\sqrt y+1/Q .
$$
Since $|p_i-\alpha q_i|<1/q_{i+1}$, the elementary bound of §6.1
gives $q_{i+1}\ll3^Q$ and the linear forms bound gives
$q_{i+1}\ll Q^D$. With the respective choices of $Q$ there,
these errors are $O_\eta(1/\log y)$ or $O_\eta(y^{-c})$.

Reduce modulo $m$. The two convergents have determinant $\pm1$,
so every translation modulo $m$ is generated by at most $2m$
applications of these shifts. Averaging over the translations gives
an independent uniform pair on finite outcomes. The remaining law
of label and finiteness indicator is approximated by its natural
limiting distribution by §6.1, since that enlarged label satisfies
(10). This gives the desired estimate at the final ordinary sample
after subtraction of prefixes, with the same factor $\theta$ as
before. During the comparison of §6.2, on success we have
$$
                       C(n)=(J,P_J)+C(n_{\rm last}),
$$
since the two trajectories at every replacement agree in count
after the exposed word and have equal states after comparison.
Conditional on the fair stream, the translation by $(J,P_J)$
preserves the uniform residue law and the failure outcome.
The same averaging as in §6.2 proves (13).

## 8. The scale for two clock residues

There is a description without an irrationality exponent. Write
$p/q,p'/Q$ for consecutive convergents of $\alpha$ with
$q\le R^{1/4}<Q$, and set
$$
                  M(R)=q+\sqrt R/Q.                               \tag{14}
$$
In (13) one may use $O(m/M(R))$. In particular the conclusion
holds for $m=o(M(R))$. This criterion is necessary for convergence
uniformly over terminal labels and clocks in that theorem.
The scale tends to infinity and is at most $2R^{1/4}$.

For the upper bound select $b=q$ or $Q$ according as
$q\ge\sqrt R/Q$ or $q<\sqrt R/Q$. Then
$$
                       1/b+b/\sqrt R\le4/M(R).
$$
Use the convergent with denominator $b$ for the grid in §6.1.
The covering error there is at most $2/b$ and the shift cost at
most $O_\eta(b/\sqrt R)$. Use that convergent and its immediate
predecessor in §7. Both approximation errors are at most $1/b$.
All other errors are smaller upon taking the coupling exponent
$A\ge1$ even when only the terminal law is wanted. More generally
for any desired fixed exponent $A>0$ in (1) one can choose the
block length there using $\max(1,A)$.

For a lower bound take the particular sample $N\le n<2N$ with
$N=2^x$ and $x=\lceil R\rceil$. Let $(t,s)$ denote
the first visit time to 1 and the number of odd inputs through
that time, with failure symbol on nonvisitors. Visitors have positive
limiting density $h_1$ by [the density result](CollatzNaturalDensity.md).
On visitors the exact relation is
$$
      t-\alpha s=\log_2 n+E(n),\qquad
      E(n)=\sum_{\substack{0\le i<t\\T^i n\ {\rm odd}}}
                            \log_2(1+1/(3T^i n)).
$$
Choose as terminal label $v$ the first landing site at
$B=2^{\lfloor R/2\rfloor}$ with its own failure symbol.
This is permitted for $\eta=1/2$ and every visitor lands.
Set $E(v)$ equal to the analogous correction from that site,
using value zero on failures. On visitors
$$
                 0\le E(n)-E(v)\ll t/B .                          \tag{15}
$$

On visitors $E(n)=O_{\Pr}(1)$. Indeed apply (1) with a large fixed
residual rank $R_0$ in place of $R$. By (2) the orbit has fallen
below $2^{R_0+1}$ by the corresponding grid stop except on probability
$O_A(R_0^{-A})$. The correction through that first descent is at most
one there. The rest of the correction is bounded by the maximum
through first visits to 1 over the finite set of visiting starts
below $2^{R_0+1}$. Let $R_0$ increase after the probability estimate.

By [the Gaussian clock law](CollatzDensityClocks.md), conditionally
on visiting 1 we have
$$
       \left(\log_2(n/N),\frac{s-x/(2d)}{\sqrt x}\right)
                      \Longrightarrow (U,G),                      \tag{16}
$$
where $U$ has density $(\log 2)2^u$ on $[0,1]$ and $G$ is an
independent centered nondegenerate normal variable. Indeed apply
the shortcut clock law at prefixes of lengths $\lfloor aN\rfloor$
for each $1\le a\le2$ and subtract the prefix of length $N$.
The centering changes by $O(1)$ and the normalization by a factor
tending to one. The relation $s=(t-\log_2 n-E(n))/\alpha$
then gives (16). In particular $t=O_{\Pr}(x)$ on visitors.

Suppose $m/M(R)$ is bounded below by a positive constant along
a subsequence. Passing to a further subsequence we have
$$
       q/m\to u_0,\qquad (q\alpha-p)\sqrt x/m\to v_0
$$
with finite limits since $|q\alpha-p|<1/Q$. Write
$e(y)=\exp(2\pi i y)$. Consider the bounded test, taken as zero
on nonvisitors,
$$
        e\left(\frac{qt-ps-q E(v)-qx-(q\alpha-p)x/(2d)}m\right).
                                                                    \tag{17}
$$
It uses only the terminal label, the two residues and finiteness.
The comparison law of §7 gives it mean zero for $m>1$ since
$\gcd(p,q)=1$. In the actual law (15)–(16) give the limit
$$
            h_1\,\mathbb E e(u_0 U)\,\mathbb E e(v_0 G)\ne0 .
$$
Indeed the first characteristic function has numerator proportional
to $2e(u_0)-1$, and the Gaussian one never vanishes. Thus the
total variation error fails to tend to zero. The same proof for any
fixed $\eta$ uses $B=2^{\lfloor(1-\eta)R\rfloor}$ instead.

Finally, if $m/M(R)\to\infty$, even the clock residues alone,
conditional on visiting 1, have total variation distance tending
to one from uniform. In fact $qt-ps-qx-(q\alpha-p)x/(2d)$ is
$O_{\Pr}(M(R))$ on visitors. A cyclic interval of $o(m)$ residues
therefore captures probability tending to one for $qt-ps\bmod m$,
whereas the uniform pair gives a uniform residue.

## 9. A singular correction from typical paths

In fact the label can be removed from the obstruction even at
the transition scale. This uses singularity of the correction law
at 1, a result of [Weaver, Paper 175, Theorem 1](https://rstation.ai/problems/collatz/papers/175/v1)
under the inputs specified there. We give a short proof of the
singularity needed here using the covering idea of his §2, the
coupling (1), and the adjacent merger bound. We do not address
his exact dimension assertion.

Continue with the samples $[N,2N)$ of §8 conditional on visiting 1.
Every weak subsequential limit of $E(n)$ is singular with respect
to Lebesgue measure. Recall that tightness was already proved in §8.

For a large integer $r$ and $K\ge2$, let $V_s$ be the union of
the intervals
$$
                        [E(v),E(v)+K/v]
$$
over odd positive visitors $v\le2^{6r}$ with exactly $s$ odd
departures before the first visit. We claim
$$
                         \sum_{s\ge r/8}|V_s|\ll K\sqrt r ,         \tag{18}
$$
where length is Lebesgue measure. For each point of $V_s$ take the
least representing $v$ and put $a=\lfloor\log_2 v\rfloor$.
If $a\ge100$, then $v,v+1$ must fail to merge with equal odd counts
by time $m=\lfloor a/100\rfloor$. Indeed neither can reach 1 through
$m$ steps since their initial sizes are at least $2^a$.
A merger would give the same first visit time and odd count, hence
$$
 E(v+1)=E(v)-\log_2(1+1/v).
$$
The odd part $v'$ of $v+1$ has the same correction and odd count
as $v+1$, and $v'\le(v+1)/2<v$. Its interval contains the interval
of $v$, because
$K(2/(v+1)-1/v)\ge\log_2(1+1/v)$ for $v\ge7$.
This contradicts minimality.

By [the adjacent counted merger bound](CollatzFairPairProof.md)
the failure fraction in that octave is $O(m^{-1/2})$, since the
test is periodic modulo $2^m$ and the octave contains full periods.
Thus the sum of $1/v$ over eligible representatives there is
$O(a^{-1/2})$. Each visitor has just one first-visit count $s$.
Adding all octaves, with bounded smaller ones contributing $O(1)$,
proves (18). In fact this argument bounds the sum over all $s$.

We now show that with high probability $E(n)$ belongs to many
different $V_s$. Fix the coupling in (1) with $A=2$ and use
residual rank $r$, taking $x=\log_2 N\ge 5r$. In the fair stream
take the first grid time $I$ with $L_I>x-4r$. The next $2r$ steps
are all before $J$ for large $r$, since $L_I\le x-4r+w$ and a
single step increases depth by at most one. On the event of (1)
their actual states are still greater than 1, indeed through
$I+2r$ the actual log depth is at most $x-2r+O_w(1)$.
For $I\le j<I+r$ the states $v_j=T^j n$ are also at most $2^{6r}$,
since $L_j\ge x-5r$ and the actual depth differs by $O_w(1)$.
Except with further probability $O(e^{-c r})$, each of the two
successive length-$r$ intervals of inputs contains at least $r/4$
odd actual states. This follows from the fresh fair stream at $I$,
the binomial tail and the bounded count discrepancy.

For $j\le J$, write $E_j=A_j-D_j$. On the coupling event we have
$$
       v_j E_j\ll_w W_j,\qquad
       W_j=\sum_{i<j}2^{L_i-L_j},
$$
by summing the correction over earlier inputs and using
$v_j/(T^i n)=2^{D_i-D_j}$.
At $I$ one has $\mathbb E W_I=O_w(1)$.
Indeed $L_i\le x-4r+w$ for $i<I$ and $L_I>x-4r$.
Sum over unit intervals below $x-4r+w$ using the uniform visit
bound of §3, now at step length one.

The recurrence $W_{j+1}=2^{L_j-L_{j+1}}(W_j+1)$ and
$\mathbb E\,2^{-L_1/2}=(1+\sqrt3)/(2\sqrt2)<1$ give
$\sup_{a\ge0}\mathbb E\sqrt{W_{I+a}}\ll_w1$, using the fresh
stream after $I$. Markov's inequality for the number of large
values shows that except with further probability $O_w(K^{-1/2})$
fewer than $r/8$ indices in $[I,I+r)$ violate $v_j E_j\le K$
on the coupling event. These estimates are made before conditioning
on visitors, which costs at most a bounded factor by positive
density.

Thus on visitors, outside conditional probability
$O(r^{-2}+K^{-1/2})$, at least $r/8$ odd states in that first
interval give $E(n)=E(v_j)+E_j\in V_{s_j}$. Their remaining odd
counts $s_j$ are distinct, all at least $r/8$ by the second
interval. The set where at least $r/8$ of the $V_s$ overlap
is closed, since there are only finitely many nonempty sets and
each is a finite union of closed intervals. Its length is
$O(K/\sqrt r)$ by (18). For each fixed $r$ the same probability
lower bound on this closed set holds in any weak subsequential
limit by the closed-set inequality. Take $K=r^{1/4}$ and let
$r$ tend to infinity along powers of two. The resulting lengths
are summable and the probabilities tend to one. The limsup set
is null and has full limiting mass, proving singularity.

## 10. The unlabelled transition

**Corollary.** For uniform $n\in[2^x,2^{x+1})$ with integer $x$,
conditional on reaching 1, the law of the pair of first-visit
clocks $(t,s)\bmod m$ tends in total variation to the uniform
law on $(\mathbb Z/m)^2$ **if and only if** $m=o(M(x))$.
The same statement holds for $(t,t+s)$.

Sufficiency follows from §§7–8 and the positive limiting visitor
density. For necessity we first strengthen (16). Along any
subsequence on which $E(n)$ has a weak limit $V$ on visitors,
$$
       \left(\log_2(n/N),\frac{s-x/(2d)}{\sqrt x},E(n)\right)
                      \Longrightarrow (U,G,V),                    \tag{19}
$$
with all three independent.

For details let $r_x=\lfloor x^{1/4}\rfloor$ and let $J_*$ be
the actual first positive grid time with $A_{J_*}>x-r_x+1$, using
the block size of (1) at $A=2$. Assign a fixed value to the
statistic below if the grid stop fails. By §6 the statistic
$$
                      (N_{J_*}(n)-x/(2d))/\sqrt x
$$
has, up to vanishing total variation error, the corresponding fair
law independently of any fixed label invariant above a fixed bound.
This holds both on the original octave and on every fixed subinterval
$[aN,bN)$ for $1\le a<b\le2$, using integer endpoints after rounding.
Indeed for its length $N'$ use residual rank
$r_x+\log_2(N'/N)$ so that the grid level is unchanged.
Use the visitor indicator as part of the label.

The fair statistic converges to a centered normal law.
Indeed the fair grid stopping time divided by $x$ tends to $1/d$
by the law of large numbers, and the centered count at that stop
differs by $o_{\Pr}(\sqrt x)$ from the centered count at
$\lfloor x/d\rfloor$ by the maximal inequality on windows of length
$\delta x$ followed by $\delta\downarrow0$. The overshoot is at
most $w$, so the stopping relation and ordinary central limit
theorem give the assertion.

On visitors $s-N_{J_*}(n)=o_{\Pr}(\sqrt x)$. To check this
distributional assertion, use the common coupling (1) through
the deeper grid level $x-r_0+1$ with $r_0$ large and fixed.
With failure probability $O(r_0^{-2})$ the two grid stops agree
with their fair counterparts. Their difference is $O_{\Pr}(r_x)$
by the fresh fair stream at the first stop and positive drift.
By the deeper stop the actual orbit has reached $[1,2^{r_0+1}]$.
On visitors at most a bounded additional time depending on $r_0$
is needed to reach 1. Conversely if the first visit precedes
$J_*$ the difference is at most $w$, since all subsequent states
are at most two and then $A_j\ge D_j\ge x-1$. Let $x$ tend to
infinity, then $r_0$ to infinity. This proves the assertion,
also on each fixed subinterval. Thus the normal law above is
precisely that of $G$ in (16).

Together these conclusions give the joint independent limit of
the first two components in (19) and any fixed terminal label on
visitors. For the correction take as label its value from the
first landing at or below $2^{r_0+1}$, assigning a failure symbol
if needed. By (1)–(2) this approximates $E(n)$ to within
$2^{-r_0/2}$ outside probability $O(r_0^{-2})$. Applying the label
result to bounded Lipschitz tests and then increasing $r_0$ proves
(19).

Finally take a subsequence as in §8 with $R=x$ and $m/M(x)$
bounded away from zero, and pass further so that (19) holds.
Use the test (17) on visitors with the term $qE(v)$ omitted,
multiplying the phase by a fixed positive integer $k$.
The conditional limit is now
$$
               \mathbb E e(k u_0 U)\,
               \mathbb E e(k v_0 G)\,
               \mathbb E e(k u_0 V).
$$
The first two factors are nonzero for every $k$. If $u_0=0$
the last is one. Otherwise the law of $u_0 V$ modulo one is singular
by §9, since the image of a Lebesgue-null set under scaling and
reduction modulo one is null. Thus some positive integer $k$ has
nonzero last factor by uniqueness of Fourier coefficients on the
circle. For that fixed $k$ the test has uniform mean zero as soon
as $m>k$, again since $p,q$ are coprime. This excludes convergence
to uniform along the chosen subsequence and proves necessity.

## 11. Arbitrary finite quotients and one clock at a time

The threshold from §§8–10 is a special case of a criterion for every
finite quotient of the two clocks. Let $\Lambda_x\subseteq\mathbb Z^2$
have finite index, and put
$$
   \Lambda_x^*=\{(u,v)\in\mathbb R^2:
             up+vq\in\mathbb Z\text{ for every }(p,q)\in\Lambda_x\},
   \qquad
   \ell_x=\min_{(u,v)\in\Lambda_x^*\setminus\{0\}}
                    (|u|+\sqrt x\,|\alpha u+v|).
$$

**Quotient theorem.** Conditional on reaching 1 from the octave of
§10, the law of $(t,s)$ in $\mathbb Z^2/\Lambda_x$ converges in total
variation to uniform if and only if $\ell_x\to\infty$.
The distance is $O(1/\ell_x)$.

For the upper bound write $\mu_x$ for the law on the octave of
the pair with the failure symbol retained. The translation estimates
from §7 hold at the octave level by subtracting prefixes. For any
integers $p,q$ with $|p|+|q|\le x/8$ they give
$$
           \|\mu_x-S_{p,q}\mu_x\|_{\rm TV}
                 \ll (|p|+|q|)/\sqrt x+|p-\alpha q|.               \tag{20}
$$
Indeed compare the laws at scales $x+p$ and $x+\alpha q$ by the
endpoint bound, and apply the unit and $\alpha$ shifts successively,
also valid backwards since the scales remain comparable to $x$.
In this application (12) holds above 1, so all such scales may be used.

Consider the lattice $L$ obtained from $\Lambda_x$ by the linear
map $(p,q)\mapsto(p-\alpha q,q/\sqrt x)$. Its dual is obtained
from $\Lambda_x^*$ by $(u,v)\mapsto(u,\sqrt x(\alpha u+v))$,
so the shortest nonzero Euclidean length in the dual is comparable
to $\ell_x$. The covering radius of $L$ is $O(1/\ell_x)$.
Indeed take a shortest dual vector of length $a$. It is primitive
and hence extends to a basis of the dual by Bézout's identity.
Subtract an integer multiple of the first vector from the second
to make its projection on the first have magnitude at most $a/2$.
Its perpendicular component then has magnitude at least
$\sqrt3 a/2$ by minimality. The reciprocal basis of $L$ therefore
has both lengths $O(1/a)$, proving the covering bound.

Each translation in the quotient thus has a representative $(p,q)$
with $|p-\alpha q|+|q|/\sqrt x\ll1/\ell_x$. For $\ell_x\ge1$ these
representatives meet the hypothesis of (20) for sufficiently large
$x$. Averaging their translates after reduction gives the uniform
law on finite outcomes with the same failure mass. Conditioning
costs a bounded factor, proving the bound. For $\ell_x<1$ the
assertion is trivial.

Conversely, if $\ell_x$ stays bounded along a subsequence, take
minimizers $(u_x,v_x)$. Passing further, suppose $u_x\to u$,
$\sqrt x(\alpha u_x+v_x)\to v$, and (19) holds. The character
of the quotient defined by $(u_x,v_x)$ has order tending to infinity.
Otherwise on a further subsequence the two bounded components
have bounded denominators, hence are a fixed nonzero rational pair.
That contradicts irrationality of $\alpha$ since
$\alpha u_x+v_x\to0$.

Repeat the argument at the end of §10 with the phase
$$
         k\left(u_x t+v_x s-u_x x-(\alpha u_x+v_x)x/(2d)\right).
$$
Its conditional characteristic function tends to
$\mathbb E e(kuU)\,\mathbb E e(kvG)\,\mathbb E e(kuV)$.
For some fixed positive integer $k$ this is nonzero by singularity,
whereas the uniform mean is eventually zero by the order assertion.
This proves necessity.

**Single clock consequence.** Take coprime integers $a,b$.
Choose $c,d'$ with $bc-ad'=1$, and write
$$
             \xi=\frac{c\alpha+d'}{a\alpha+b}.
$$
For the single clock $at+bs\bmod m$, convergence to uniform holds
exactly when
$$
     m=o(\sqrt x),\qquad
     \frac{\sqrt x}m\,\|km\xi\|\longrightarrow\infty
                      \quad\text{for every fixed integer }k\ge1,   \tag{21}
$$
where $\|\cdot\|$ is distance to the nearest integer. The respective
values of $\xi$ for odd count $s$, shortcut time $t$ and ordinary
time $t+s$ can be taken as $\alpha,-1/\alpha,\alpha/(\alpha+1)$.

Indeed take the kernel of the surjective map
$(p,q)\mapsto ap+bq\bmod m$ as $\Lambda_x$. Since $(a,b),(c,d')$
form a unimodular basis, the dual vectors are exactly
$$
            (u,v)=\frac{j}{m}(a,b)+k(c,d'),\qquad j,k\in\mathbb Z.
$$
Their second expression in the norm is
$\sqrt x|a\alpha+b|\,|j/m+k\xi|$. A bounded norm forces bounded
$u,v$, hence bounded $k$. At $k=0$ the smallest nonzero norm
is comparable to $\sqrt x/m$. At fixed $k\ne0$ take $j$ nearest
to $-mk\xi$ to minimize the second expression, keeping $u$ bounded.
This proves (21).

For example, let $m$ grow through convergent denominators of
$\xi$ and set $x=m^4$. Even though $m=o(\sqrt x)$, (21) fails
at $k=1$. In contrast for any $L=L(x)\to\infty$ with
$L=o(\sqrt x)$, the distance to uniform tends to zero in
probability for $m$ sampled uniformly among the integers in
$[L,2L]$. Indeed for each fixed norm bound only finitely many
$k$ need be considered. For each nonzero one, the exceptional
condition $\|km\xi\|\ll L/\sqrt x$ has vanishing relative frequency
by equidistribution of the irrational rotation, first replacing
the radius by an arbitrary fixed positive radius. The $k=0$ case
is eventually excluded and the quotient theorem gives the claim.

## 12. A joint rounding law with a moving landing site

We give a description of the full distribution behind the quotient
bounds. Now let $n$ be uniform on $[N,2N)$ for integer $N$ and let
$B$ be an integer threshold. Assume only
$$
           B\to\infty,\qquad L=\log_2(N/B)\to\infty .
$$
Let $h$ be the first time at or below $B$, $s=N_h(n)$,
$v=T^h n$. Use one failure symbol when $h$ is infinite. For each $B$
let $\pi_B$ be the natural limiting distribution of the landing
site including failure, as supplied by §6.1.

Write $\mathcal A_L(p,q)=(p-\alpha q,q/\sqrt L)$. Use a half-open
fundamental parallelogram $Q_L$ for $\mathcal A_L\mathbb Z^2$, centered
at zero, with diameter $o(1)$. For instance take the two basis
vectors obtained from successive convergent pairs with denominators
$q_{i-1},q_i$ where $q_i$ is the last denominator at most $L^{1/4}$.
Both vectors tend to zero and the pairs form a unimodular basis.

**Rounding theorem.** The law of $(v,h,s)$ is within $o(1)$ in
total variation of the following model.

1. Draw $v$ with law $\pi_B$, retaining failure if drawn.
2. Draw independent $U,G$ as in (16), independently also of $v$.
   Thus $U$ is the binary logarithm of a uniform real on $[1,2]$,
   and $G$ is normal with mean zero and variance $1/(4d^3)$.
3. Take the unique integer pair $(h,s)$ satisfying
$$
       \left(L+\log_2(B/v)+U,\ \frac{\sqrt L}{2d}+G\right)
                       \in \mathcal A_L(h,s)+Q_L .                         \tag{22}
$$

In particular one may continue deterministically from the sampled
landing site to any target at most $B$, retaining the site and
adding the two remaining clocks. This gives the same $o(1)$
total variation conclusion for the first visit and its odd count,
including possible failure. The model permits all integer pairs.
The result implies that its mass on impossible pairs tends to zero.

### 12.1 The amount of scale still available

Put $b=\log_2 B$. In the comparisons of §§6–7 for labels invariant
above $B$ the resource needed at scale $y$ is only $y-b$.
We make the changes explicit.

* In (11) and its clock version use
  $l=\lfloor(y-b)/16\rfloor$. The two boundary and discarded
  initial masses are $O(2^{l+b-y})$, so the errors are
  $O((y-b)^{-4})$ for large $y-b$. Iterate
  $k=\lfloor(y-b)/16\rfloor$ times, with all intermediate scales
  still at least $b+(y-b)/2$. The unit and $\alpha$ shifts thus
  cost $O((y-b)^{-1/2})$ in the respective translation bounds.
  For the scalar estimate in §6.1 use the same grid with parameter
  $y-b$ replacing $y$. On stopping from above at $[y,y+1]$ the
  error sum is $O((y-b)^{-3})$. In particular the endpoint label
  law is within $O(1/\log(y-b))$ of its limiting law at scale $y$
  on prefixes, with the same order on fixed proportional intervals.
* Take $r=L^{1/4}$. At the first positive actual grid time $K$
  with $A_K>L-r+1$ the stopped list is asymptotically independent
  of the landing label with law $\pi_B$, as in §6.2.
  In the replacement use $l=w\lfloor(y-b)/(16w)\rfloor$ at
  current scale $y$, stopping at the fair grid level $L-r+1$.
  Every used step has $y-b\ge r-1$. The sum of the comparison costs
  is $O(r^{-2})$ by (8) with $y_i-b$ replacing $y_i$ and $A=2$.
  Neither trajectory can reach $B$ during comparison. At the final
  sample $y-b\in[r-1-w,r-1)$, so the preceding estimate applies.
  This works on each fixed proportional subinterval of $[N,2N)$
  by changing the initial scale to the binary logarithm of its
  length, as in §10. Its difference from $\log_2 N$ is bounded,
  so the same grid level and error conclusions hold.

Also apply the original coupling (1) at $x=\log_2 N$ with residual
rank $b-2$. Except for probability $o(1)$ this controls the counts
through grid depth $L+3$. The true log depth needed to land lies
in $[L,L+1)$, so no crossing precedes $K$ for large $L$, and
landing occurs by the deeper grid stop. The difference between
these two fair grid stops is $O_{\Pr}(r)$ by positive drift.
Thus $s-N_K(n)=o_{\Pr}(\sqrt L)$, and the accumulated correction
at $h$ is $o_{\Pr}(1)$ by (1). The failure probability tends to zero,
as does $\pi_B(\infty)$ by the comparison at $K$.
One may therefore condition both laws on finite landing for the
rest of this proof with a change of $o(1)$ in total variation.

For each finite site write
$$
        c_v=\left(L+\log_2(B/v),\frac{\sqrt L}{2d}\right),
              \qquad Z=\mathcal A_L(h,s)-c_v.
$$
Let $\nu$ denote the joint law of the independent $U,G$.
If $\gamma$ is the law of $(v,Z)$ conditional on landing and
$\pi$ is $\pi_B$ conditional on landing, the preceding estimates give
$$
      \sup_{f_v}
       \left|\int f_v(z)\,d(\gamma-\pi\otimes\nu)(v,z)\right|
                                =o(1),                            \tag{23}
$$
where the functions $f_v$ on the plane are individually bounded by
one and $1$-Lipschitz and may vary freely with $v$.
In detail, the first component of $Z$ is
$\log_2(n/N)+o_{\Pr}(1)$ by the correction estimate.
For the second component replace $s$ by $N_K(n)$. On each
fixed proportional subinterval the joint law with the label now
reduces in total variation to independent $\pi$ and the fair
grid statistic. The latter converges weakly to $G$ by the
calculation of §10 with $L$ in place of $x$.
Indeed writing $P_K=K/2+S$ on the fair side gives
$dK=L-r+\alpha S+O(w+1)$, so
$(P_K-L/(2d))/\sqrt L=S/(d\sqrt L)+o(1)$,
giving the stated variance. Weak convergence controls all bounded
Lipschitz tests uniformly. Partition $[N,2N)$ into finitely many
fixed proportional subintervals to approximate the first coordinate,
then let their maximal relative size tend to zero. This proves (23).

### 12.2 From weak tests to total variation

Convolutions below act only on the planar variable. Write $J_L$
for the uniform probability measure on $Q_L$, and $\delta_L$
for its diameter. We claim
$$
                \|\gamma*J_L-\pi\otimes\nu\|_{\rm TV}=o(1).         \tag{24}
$$

The shift estimate (20) with the landing label retained is
applicable with $L$ in place of $x$ by the first part of §12.1.
The translation $S_{p,q}$ does not affect the label and remains
a translation by $\mathcal A_L(p,q)$ after subtraction of $c_v$.
Conditioning on finite landing costs a bounded factor.
Consequently translating $\gamma$ by a lattice vector $u$ of
norm at most one costs $O(|u|)$ in total variation. Indeed
$u=\mathcal A_L(p,q)$ gives $|q|\le\sqrt L\,|u|$ and
$|p|\le(1+\alpha\sqrt L)|u|$, well within the shift range for
large $L$.

Translating $\gamma*J_L$ by an arbitrary vector $z$ of norm at most
$1/2$ costs $O(|z|+\delta_L)$. To see this, for $a$ uniform on $Q_L$
write $a+z=a'+u$ with $a'\in Q_L$ and $u$ a lattice vector.
Then $a'$ is uniform by translation modulo the lattice and
$|u|\le |z|+\delta_L$. Conditional on $a$, compare translating
$\gamma$ by $a'+u$ and by $a'$ and apply the preceding bound.

Let $K_\epsilon$ be the uniform probability on a centered square of
side $\epsilon<1/2$. Thus replacing $\gamma*J_L$ by
$\gamma*J_L*K_\epsilon$ costs $O(\epsilon+\delta_L)$.
Removing the $J_L$ convolution from the latter costs
$O(\delta_L/\epsilon)$ by the boundary area of the square.
For fixed $\epsilon$, (23) gives
$$
       \|\gamma*K_\epsilon-\pi\otimes(\nu*K_\epsilon)\|_{\rm TV}=o(1)
$$
since smoothing any bounded test by the square makes it
$O(1/\epsilon)$-Lipschitz uniformly over labels.
Finally $\nu$ has an integrable density, so
$\|\nu*K_\epsilon-\nu\|_{\rm TV}\to0$ as $\epsilon\downarrow0$.
This proves (24) by taking the limits in order. Adding $c_v$ and
reading off the cell containing the resulting point recovers the
exact integer pair on the first side of (24) and gives (22) on the
second. This proves the rounding theorem.

## 13. The distance to uniform at the transition

For any probability measure $\rho$ on the plane and full lattice
$\mathcal L$ there, let
$$
  \mathcal E(\rho,\mathcal L)
       =\left\|\operatorname{Law}(Y\bmod\mathcal L)
                  -\operatorname{Haar}(\mathbb R^2/\mathcal L)
         \right\|_{\rm TV},\qquad Y\sim\rho,
$$
where Haar measure has total mass one. The following formulas allow
arbitrary variation of the finite-index sublattice
$\Lambda\subseteq\mathbb Z^2$ with the sample size. All $o(1)$
terms are uniform over that choice.

In the moving landing problem of §12, condition on landing and
keep the site $v$. The distance from the actual joint law of $v$
and $(h,s)\bmod\Lambda$ to the product of its site marginal and
uniform residues is
$$
                     \mathcal E(\nu,\mathcal A_L\Lambda)+o(1).              \tag{25}
$$
Indeed, adding a uniform point of $Q_L$ to $\mathcal A_L(h,s)$ modulo
$\mathcal A_L\Lambda$ preserves this distance exactly. The cells tile the
quotient torus with disjoint interiors and take uniform residue
weights to normalized Haar measure. Translate by $-c_v$ for each
fixed label, preserving the comparison law. Apply (24) and use
that the actual site marginal is within $o(1)$ of $\pi$.
All operations after (24) contract total variation irrespective
of the sublattice. This proves (25).

For the two first-visit clocks at 1 on visitors in §10, let $\nu_1$
be the law of $(U+V,G)$ from (19). The correction limit $V$ is
unique by the fixed-label approximation in §10, since at each
fixed cutoff the approximating label has a limiting distribution,
and the uniform approximation error tends to zero in probability
as the cutoff increases. The distance to uniform of $(t,s)\bmod\Lambda$
**without** retaining any site label is
$$
                     \mathcal E(\nu_1,\mathcal A_x\Lambda)+o(1).             \tag{26}
$$
In fact (19) gives weak convergence of
$\mathcal A_x(t,s)-(x,\sqrt x/(2d))$ to $\nu_1$. This law has an integrable
density because $U,G$ have densities and are independent of each
other and of $V$. Apply §12.2 to this convergence with no labels,
using (20) after conditioning on visitors. The same torus argument
proves (26). These two formulas describe the effect of correction
phases at all quotient scales, including those where the distance
does not tend to either zero or one.

## 14. A rate in the moving-threshold approximation

Using the published two-logarithm bound of §6.1 and the
[finite deadline theorem](CollatzDeadline.md), the errors in the rounding theorem with the cell choice below and in (25) are
$$
                     O(L^{-1/25}+B^{-\beta}),\qquad\beta=.08103.                  \tag{27}
$$
This assertion concerns landing and any deterministic continuation
of the rounded pair, with both successes and failures counted.
There is no rate asserted here for the limiting correction law at 1.

Use the construction of §12.1 with $r=L^{5/6}$ and the fixed block
length for exponent $2$. Let $K$ have the meaning there,
and set $U_0=\log_2(n/N)$. Put
$$
             G_0=\frac{N_K(n)-(L-r)/(2d)}{\sqrt L},
$$
assigning any fixed value when the grid fails to stop.
Let $G_0'$ be its fair analogue at the first grid time $K'$ with
$L_{K'}>L-r+1$. The total variation distance of the subprobability
law of $(v,G_0)$ on $U_0\le u$ to
$$
                 (2^u-1)\,\pi_B\otimes\operatorname{Law}(G_0')
$$
is $O(r^{-c})$ uniformly for $0\le u\le1$, using
$c=1/(2\cdot4.116201+2)$. Indeed if this part of the octave has
relative length below $r^{-c}$ this is immediate by mass, allowing
an extra $O(1/N)$ for rounding. Otherwise apply §12.1 to this
initial interval. The available rank at the stop is
$r+O(\log r)$, so use the power estimate in §6.1 at cost
$O(\theta r^{-c})$ conditional on the interval. Here $\theta$
is the reciprocal of the interval's relative length. Multiplying
back by that relative length proves the claim, since the comparison
error itself is $O(r^{-2})$ uniformly in $\theta$.

This bound passes at the same cost to arbitrary tests of
$(v,G_0,U_0)$ bounded by one and $1$-Lipschitz in the final
variable. To see this, compare the test at $U_0$ to its value at
one by integrating its derivative over $[U_0,1]$.
Almost everywhere the derivative has magnitude at most one for
all values of the other two coordinates, since their ranges are
countable. Apply the subprobability bound at each integration point.
This proves the product approximation with an independent $U$.

Here are quantitative estimates on the fair side. For any $z\ge1$
let $K_z$ be the first grid time with $L_{K_z}>z$.
Then
$$
                        \mathbb E|K_z-z/d|\ll_w\sqrt{z+1}.
$$
For the upper tail test the last grid time before $z/d+t$.
For the lower tail use the maximal inequality for the centered fair
counts through $\lfloor z/d-t\rfloor$. For $t\ge2w$ both tails are
bounded by $C\exp(-c' t^2/(z+t))$ by the binomial Hoeffding bound
and its maximal version. Integration proves the estimate.

Put $S_j=P_j-j/2$. At two ordered integrable stopping times
$H\le J$, $\mathbb E(S_J-S_H)^2=\mathbb E(J-H)/4$
by orthogonality of the stopped increments. Apply this with
the minimum and maximum of $K'$ and $j=\lfloor(L-r)/d\rfloor$.
Then $\mathbb E|S_{K'}-S_j|\ll_w L^{1/4}$. Since
$G_0'=S_{K'}/(d\sqrt L)+O_w(L^{-1/2})$ by the overshoot bound,
the error in replacing $G_0'$ by $G$ against bounded Lipschitz
tests is
$$
           O_w(L^{-1/4}+r/L)=O_w(L^{-1/6}).
$$
Indeed the normalized binomial has distribution function error
$O(L^{-1/2})$ by Berry–Esseen, giving $O(L^{-1/2}\log L)$ for
bounded Lipschitz tests by restricting to $[-\log L,\log L]$
using the Gaussian and binomial tails and integrating by parts.
The normal scale factor changes by $O(r/L)$.



To compare $G_0$ and the second coordinate of $Z$ we continue
from the last ordinary sample in the coupling at $K'$ in §12.1.
Except on probability $O(r^{-2})$ the actual grid stop equals
$K'$, and exactly
$$
                 h=K'+h',\qquad s=N_K(n)+s',
$$
where $h',s'$ are the clocks to first landing from the last
ordinary sample at scale $y=b+r+O_w(1)$. This follows by matching
states and counts after each comparison and excluding any passage
during the comparison. Failure corresponds to failure on both
sides. Before imposing the matches the last sample has its
ordinary marginal conditional on the fair words.

We claim that, except with probability $O(B^{-\beta}+L^{-2})$,
$$
                      s'=\frac r{2d}+O(\sqrt{r\log L}).             \tag{28}
$$
Use the maximal estimate of [the simultaneous passage proof](CollatzPassage.md)
(4) with $R=\min(\lfloor b\rfloor,\lceil(2/\beta)\log_2 L\rceil)$,
$\theta=B2^{-R}$. Cover the real sampling octave
$[2^y,2^{y+1})$ consecutively by intervals
$[Y,Y+Y/\theta)$ starting at $Y=2^y$, starting each next one at
the previous right endpoint and using the full final interval.
The sum of lengths is at most $3\cdot2^y$. Each is an admissible
translated sample with scale $\log_2(Y/\theta)=r+R+O_w(1)$.
Thus with the claimed exceptional probability the first landing
is finite and $|s'-h'/2|\ll\sqrt{r\log L}$, choosing a sufficiently
large multiple of this square root as the deviation parameter.
Since the states before landing are distinct, the total correction
is $O(\log(2+h'))$ by the harmonic sum. Hence
$h'-\alpha s'=r+O(1+\log(2+h'))$, first giving $h'=O(r)$
and then (28).

We also need a quantitative correction bound on the original octave.
In fact uniformly for $N\ge B$, except on probability $O(B^{-\beta})$,
landing occurs and
$$
              0\le h-\alpha s-\log_2(n/v)\ll B^{-1/2}.              \tag{29}
$$
Write $x=\log_2 N$ and $M=\sqrt B$. If $x\le M$, FD (12) with
threshold $2^{\lfloor b\rfloor}$ and extra time $M$ gives
$h=O(M)$ except with the required probability. Every correction
before landing is $O(1/B)$, proving (29) in that case.
For $x>M$ stop the replacements of §3 at the first grid depth
above $x-M+1$. The last ordinary sample has scale in
$[M-1-w,M-1)$, so the same FD estimate applies before imposing
success of the comparison. With exceptions of probability $O(M^{-2})$,
all comparisons match and the correction through the grid stop
is at most $2^{-M/2}$ by the proof of (1), which only uses words
through that stop. Since every used scale exceeds $M-1$ and
the comparison length is at most one quarter of its current scale,
neither side can reach $B$ during comparison for large $B$.
Thus the true remaining time from the grid stop equals the time
from the last ordinary sample, as in the proof of (28). This
leaves at most $O(M)$ further corrections of size $O(1/B)$,
proving (29). The same failure bound holds for $\pi_B$ by taking
larger and larger octaves.

Combining these estimates gives a version of (23) in which each
test is bounded by one and has Lipschitz constant at most $D'\ge1$.
The error is
$$
 \begin{aligned}
 &\ll B^{-\beta}+
 D'\left(r^{-c}+L^{-1/6}+\sqrt{r\log L/L}+B^{-1/2}\right)\\
 &\ll B^{-\beta}+D'(L^{-2/25}+B^{-1/2}),
 \end{aligned}
$$
since $5c/6>2/25$ and $1/12>2/25$. Here (28), (29) and the
conditioning on landing cost only their exceptional probabilities
on the discarded events, since the tests are bounded by one.

For (27) use a cell $Q_L$ of diameter $O(L^{-c})$, for example
the cell from the basis formed by the two convergents straddling
$L^c$ as in §7. Indeed $q_{i+1}\ll L^{cD}$, so both basis lengths
are $O(L^{-c}+L^{cD-1/2})=O(L^{-c})$.
In §12.2 the square smoothing cost for $\nu$ is $O(\epsilon)$
because both marginal densities have bounded variation. Thus the
bound for (24), taking $D'=C/\epsilon$, is
$$
          O\left(B^{-\beta}+\epsilon+
                 (L^{-2/25}+B^{-1/2}+L^{-c})/\epsilon\right).
$$
Take $\epsilon=L^{-1/25}+B^{-1/4}$. This proves (27) for
the indicated rounding cells and for (25), which is independent
of the cell choice.
