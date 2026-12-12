# Rational cuts and sign-changing orbits

This is a dichotomy for every **fixed rational** cut in
[Said Duran's translation statistic](https://doi.org/10.5281/zenodo.25075511).
We use [the translation cost note](CollatzTranslationCost.md), §§1–3,
for its shared-label formula. The dichotomy itself uses only elementary arithmetic.
Here the shortcut map is denoted $T$, and for positive odd $b$
prime to three use the signed map
$$
 T_b(w)=\begin{cases}
    w/2,&w\text{ even},\\
    (3w+b)/2,&w\text{ odd}
 \end{cases} \qquad(w\in\mathbb Z).
$$

Fix $0<t<1$ rational, and write
$$
      t=\frac{c}{2^m3^a b},\qquad
      m,a\ge0,\quad b\ge1,\quad \gcd(b,6)=1,\quad
      \gcd(c,2^m3^a b)=1 .
$$
Let $H_b=\langle 3\rangle$ in $(\mathbb Z/b)^\times$ and let
$V_{b,c}$ consist of the positive integers $v$ for which
$$
        2v=b-3u,\quad u>0\text{ odd},\quad 3\nmid u,\qquad
        v\in -c\langle2,3\rangle\bmod b .
$$
This is a finite set. Its members are exactly the eligible crossings
from a negative unit to a positive state. For $b=1$ the set is empty.
Write $B_k(t)$ for the full translation cost at
$r=\lceil2^kt\rceil$.

**Theorem.** For this fixed $t$ there are only two possibilities.

* If every $v\in V_{b,c}$ has an eventually periodic $T_b$-orbit,
  then $B_k(t)=O_t(k)$.
* If one such orbit is not eventually periodic, then
  $B_k(t)\gg_t k^2$ for all large $k$, matching the universal
  quadratic upper bound in order.

In particular, $B_k(t)=o(k^2)$ at every fixed rational $t$ would imply
boundedness of every $T_b$-orbit starting at an odd integer in
$(-b/3,0)$ prime to $3b$. Conversely, boundedness of these particular
sign-changing orbits for all $b$ gives $O_t(k)$ at every rational cut.
This is a statement about a restricted family of generalized maps.
We do not presume their boundedness.

## 1. The integer difference

A label records both the shortcut endpoint $T^k x$ and the number
$Q_k(x)$ of odd inputs. The cost is the count of labels shared across
the cut in $[0,2^k)$. At a left occurrence $x<2^kt$ put
$$
      D_i=2^m3^a b\,T^i x-c\,3^{Q_i(x)}2^{k-i}.
$$
Then $D_0<0$ and $D_k>0$. The second assertion follows by using
the right occurrence and the strictly positive additive term for
any nonzero odd count. The all-even label is unique.
While $D_i$ stays nonpositive an even step cannot make it positive.
At its first positive step $i$, therefore,
$$
         1\le q=Q_i(x)\le i,\qquad 0<D_i\le2^{m-1}3^a b .
$$
For $i\le k-m$ we have $D_{i-1}<0$, since a zero at any time before $k-m$ is
followed only by zeros through $k-m$. Thus at these early crossings the upper bound is strict. In every case each pair
$(i,q)$ determines at most one intermediate integer $T^i x$ and
hence at most one final label. Cases $i>k-m$ or $q<a+2$ therefore
account for $O_t(k)$ labels.

In the remaining cases write $l=k-m-i$ and $w_j=D_j/(2^m3^a)$
for $i-1\le j\le k-m$. These are integers. At each $j<k-m$,
$w_j$ has the parity of $T^j x$, and
$$
      w_{j+1}=T_b(w_j),\qquad
      bT^i x=c\,3^{q-a}2^l+v,\quad v=w_i .
$$
The previous $w_{i-1}=-u<0$ is odd. It is a unit modulo three because
at least one odd step has already occurred, so $T^{i-1}x$ is a
unit, and $q-1>a$. Thus $v\in V_{b,c}$. At time $k-m$, the
label with odd count $s$ has endpoint
$$
                  (c\,3^{s-a}+T_b^l v)/b.                       \tag{1}
$$
If all the specified forward orbits are finite, (1) gives $O_t(k)$
intermediate labels. The remaining $m$ steps are deterministic.

## 2. Launching any eligible crossing

Conversely take $v\in V_{b,c}$. There are progressions of $q$ and
$l$, independently, on which
$$
        y=(c\,3^{q-a}2^l+v)/b\in\mathbb Z .
$$
Indeed start with any solution modulo $b$, and add multiples of the
respective orders of three and two. Take $q\ge a+2$, $l\ge0$.
For any sufficiently large $q$ on this progression the intermediate
label $(y,q)$ at $i=k-m-l$ is shared as soon as $i\ge5q+C_t$.

To prove this, the preimage of an integral length-$q$ inverse word
from $y$ of total at most $i$, padded with inverse doublings, is
$$
            2^i 3^{-q}(y-R_w),\qquad
            R_w=\sum_{j=1}^q3^{j-1}2^{-H_j}
$$
with $H_j$ the successive cumulative totals. The preimage is positive
and below $2^k$ by $y<3^q 2^{m+l}$ for large $q$, since $t<1$.
The cutoff on $R_w$ separating left and right is precisely $v/b$,
which is in $(0,1/2)$. A first gap one leads to an integer unit,
since $2y-1\equiv -3u/b\bmod9$. This already gives $R_w\ge1/2$.
A sufficiently large first gap congruent to one modulo six also
leaves a unit. In both cases complete using unit-preserving gaps in
$\{2,3,4,5\}$, always available by reduction modulo nine. The
continuation offset is at most $\sum_{j\ge1}3^{j-1}4^{-j}=1$,
so the second total offset can be made strictly less than $v/b$.
The assumed time allows both words.

If the $T_b$-orbit of $v$ is not eventually periodic, the values
$T_b^l v$ are distinct. At time $k-m$ the label determines that
value via (1), hence determines $l$ and then $q$ since
$s-q$ is the odd count of the first $l$ inputs from $v$ under $T_b$.
There are $\gg_t k^2$ pairs in the progressions with
$k/20\le q\le k/10$ and $0\le l\le k/4$. The final $m$ steps can
identify at most $2^m$ such labels at a time, since at each step
each input parity and final label determine at most one preceding
label. This proves the lower bound.

Finally, for an odd negative start $-u\in(-b/3,0)$ prime to $3b$,
$v=(b-3u)/2$ is positive and prime to $b$. The cut
$t=(b-v)/b$ admits this $v$. This proves the stated consequence.

## 3. A strict gap between the worst and typical costs

Let $\theta=1/a_*$ where $a_*>1$ solves
$a_*\log a_*-(a_*-1)\log(a_*-1)=\log3$. Then
$$
 \liminf_{k\to\infty}\frac{\max_t B_k(t)}{k}
  \ \ge\ \liminf_{k\to\infty}\frac{B_k(5/23)}k
  \ \ge\ \frac{50}{11}\theta\ >\ \frac{30}{11},
 \qquad
 \lim_{k\to\infty}\frac{B_k(t)}{k}<2
              \quad\text{for almost every }t.                   \tag{2}
$$
Taking the maximum here over real cuts $0<t<1$ or over all
translations modulo $2^k$ gives the same value.
The almost-everywhere assertion uses the typical coefficient
from the translation note. The lower bound uses its bounded-offset
completion from §3, hence the [finite slope result](CollatzFiniteSlope.md).

More generally when $m=0$ put
$$
 Z_{b,c}=\{T_b^l v:v\in V_{b,c},\ l\ge0\}\cap
                   \{z:z\bmod b\in -cH_b\}.
$$
Then
$$
              \liminf B_k(t)/k\ \ge\
                         \theta\,|Z_{b,c}|/|H_b| .              \tag{3}
$$
An infinite right side means divergence to infinity. For each
fixed $z=T_b^l v$ in this set, fix such a representation and let
$p$ count the odd inputs in these $l$ steps. For $s$ in one class
modulo $|H_b|$ we have $z\equiv -c3^{s-a}\bmod b$ and therefore
$v\equiv -c3^{s-p-a}2^l\bmod b$. Thus the launch in §2 applies
at $q=s-p$.

For any $\eta>a_*$ we may replace $5q+C_t$ by $\eta q+O_{t,\eta}(1)$
in that launch, using the bounded-offset completion at average
cost $\eta$, increasing the second choice of first gap as needed.
The final label is therefore shared for every sufficiently large
$s$ in this class with $\eta s+O_{z,t,\eta}(1)\le k$. Distinct
$(z,s)$ give distinct labels by (1). Sum over any finite subset of
$Z_{b,c}$ and let $\eta\downarrow a_*$ to prove (3).

For $b=23$, $c=5$, use just $v=4$ with $u=5$. The orbit has
50 distinct states before its first repeat, all in $-5H_{23}$
modulo 23 since $2\equiv3^7\bmod23$, and $|H_{23}|=11$.
The verifier below checks these counts.

For the upper bound on typical cuts use §§2–4 of the translation
note. That coefficient is $\theta\int R\,dm$ with
$R\le\frac13\sum_{j\ge1}D_j$, where $D_j=3^j2^{-m_j}$ for
the minimal legal all-unit inverse cost $m_j$.
For any $h\ge j$ there are $\binom hj$ gap words of total at most
$h$, each legal on Haar probability $(2/3)3^{-j}$. The root must
itself be a unit. Expanding $2^{-m_j}$ as a geometric tail gives
$$
              \int D_j\,dm\le\frac23
               \sum_{h\ge j} 2^{-h-1}\min\{\tbinom hj,3^j\}.
$$
The moment bound in §2 there with $p=3/2$ also gives
$\int D_j\,dm\le(29/30)^j$ since
$\sqrt3/(2^{3/2}-1)<(29/30)^{3/2}$.

Use the composition sum through $j=250$ and the geometric estimate
afterwards. This gives $\int R\,dm<3.24$ and proves (2), using
$.60<\theta<.61$ from the defining equation. The [exact verifier](../checks/verify_cuts.py)
checks the orbit, the unit coset and both rational bounds. The infinite
inner sum becomes geometric as soon as the binomial coefficient reaches
$3^j$.

## 4. The same rational has a linear upper bound

For $t=5/23$ the explicit lower coefficient in (2) admits the following
companion upper bound.
$$
  \limsup_{k\to\infty}\frac{B_k(5/23)}k
                   \le \frac{50}{11\log_2 3}.
$$
To see this, even if $q=1$ the crossing $v$ satisfies
$2v=23-3u$ for a positive odd $u$, and $v\in-5H_{23}\bmod23$.
Of the four possibilities $10,7,4,1$ only $4,1$ belong to this
coset. The state 1 is already on the forward path of 4. Thus every
shared label $(y,s)$ has $z=23y-5\cdot3^s$ among the fifty checked
states, and each $z$ allows only one class of $s\bmod11$.
For a right occurrence $x'\ge 5\cdot2^k/23$ the affine lower bound
$2^ky\ge3^sx'$ gives
$$
              2^kz\ge3^s(23x'-5\cdot 2^k)\ge3^s .
$$
Therefore $s\le k/\log_2 3+O(1)$, as required.

## 5. A dichotomy for the global maximum

The preceding reductions also constrain the possible growth of
the maximum over **all** translations, which may vary arbitrarily
with $k$. Write
$$
     A=\sup_{b,c}\frac{|Z_{b,c}|}{|H_b|},
        \qquad D_k=\max_{0<t<1}B_k(t),
$$
where $b>1$ is prime to six and $1\le c<b$ is prime to $b$.
With infinite values allowed,
$$
   \theta A\ \le\ \liminf_{k\to\infty}D_k/k
       \ \le\ \limsup_{k\to\infty}D_k/k\ \le\ A+1/6.            \tag{4}
$$
Thus $D_k=O(k)$ if and only if some unbounded subsequence has
bounded ratio $D_k/k$. Otherwise $D_k/k$ tends to infinity.
The lower bound is (3). We give a proof of the upper bound.

Given any cut residue $1\le r\le2^k$, take $p=k$ for odd $k$ and
$p=k+1$ otherwise. For all sufficiently large $k$ the integer
$b_0=(3^p-1)/2$ is odd and exceeds $4\cdot2^k$. Choose three
fractions of denominator $b_0$ with consecutive numerators strictly
inside $((r-1)/2^k,r/2^k)$. Reduce each to $t=c/b$. The cut is
unchanged, $h=|H_b|$ divides $p$, and the three $t$ occupy different
residues modulo three.

For each shared label choose once and for all a left occurrence $x$.
For any of the three fractions, call this label good if the negative
integer just before its first positive crossing is a unit modulo three.
Then the proof of §1 gives $z=by-c3^s\in Z_{b,c}$ even if the crossing
has $q=1$. Each $z$ permits one residue of $s$ modulo $h$, thus at
most $p/h$ choices in $1\le s\le k$. Hence there are at most $Ap$
good labels for any of the fractions.

Every label bad for at least one fraction must have its crossing
at its first odd step $i$, as all later crossings have $q\ge2$.
The previous difference is $(bx-c2^k)/2^{i-1}$. Thus it is bad
for at most one fraction. Moreover
$$
          x\equiv 2^{i-1}\bmod 2^i,\qquad
                   0<r-x<1+2^{i-1}/3 .
$$
Indeed the first odd step sends a strictly negative difference
to a positive value exactly when $0<c2^k/b-x<2^{i-1}/3$.

These constraints allow at most one such $x$ for each $i$.
Consecutive indices $i,i+1$ cannot both occur. Otherwise the two
chosen inputs differ by at least $2^{i-1}$ from their congruences
but by less than $2^i/3$ since both are at most $r-1$. Thus over
all three fractions together there are at most $\lceil k/2\rceil$
bad incidences. At least one has at most $\lceil k/2\rceil/3$
bad labels. This proves
$$
             D_k\le A(k+1)+\lceil k/2\rceil/3
$$
for large $k$ and hence (4). A uniform upper bound on $A$ and a
construction making it infinite both remain open here.
