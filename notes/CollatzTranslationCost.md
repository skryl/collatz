# The cost of translating a labelled Collatz interval

Use the shortcut $T$ with $T(0)=0$. Let $Q_k(x)$ be the odd count
among its first $k$ inputs and $L_k(x)=(T^k x,Q_k(x))$. For
$N=2^k$ write $A(k)$ for the number of different labels on $[0,N)$
and $F_k(r)$ for their number on $[r,r+N)$, with nonnegative integer
$r$. Let $M(k)=\max_r F_k(r)$. These are the statistics of
[Said Duran, initial block](https://doi.org/10.5281/zenodo.25075500)
and [translated intervals](https://doi.org/10.5281/zenodo.25075511).
Here we bound how much the number of labels can increase after
translation. This refines the [uniform image bound](CollatzImages.md)
in the case where the number of steps is exactly the bit length.

[Lean](../formal/Collatz/CutPacking.lean) proves the finite bound below, including versions that retain any prescribed set of odd counts.
Section 6 gives a
[Lean equivalence](../formal/Collatz/CutEquivalence.lean) with the
Collatz conjecture using a filter on odd counts. The typical-cut
distribution and concentration bounds in §§2–5 are paper results.
The [grid proof](CollatzCutGrid.md) improves the finite bound for large $k$.
The [moving-cut test](CollatzMovingCuts.md) uses a single odd count at each length.

**Theorem.** For every $k$,
$$
                  0\le M(k)-A(k)\le \lfloor k(k+1)/6\rfloor.
$$
There is a finite positive constant $c$ such that for Lebesgue-almost
every $t\in(0,1)$,
$$
     \frac{F_k(\lceil 2^k t\rceil)-A(k)}{k}\longrightarrow c.
$$
Section 5 gives convergence in $L^p$ for every finite $p\ge1$
and quantitative bounds on both tails.
In particular the mean excess on uniform cut residues is
$ck+o(k)$, and $M(k)-A(k)\ge(c-o(1))k$.
Section 2 identifies $c$ as the mean of the maximum real offset
on a random ternary root divided by $a_*$.

## 1. A first crossing at the cut

By [Said Duran's cut formula, Theorem 1](https://doi.org/10.5281/zenodo.25075511),
the excess at cut $0\le r\le N$ equals the number of distinct
labels in the initial block occurring both below $r$ and at or
above $r$. Indeed translating a start by $N$ carries $(y,s)$
to $(y+3^s,s)$. For starts below $N$ one has $0\le y<3^s$
by induction. At the next scale the two lifts give intermediate
values $y,y+3^s$ of opposite parities below $2\cdot3^s$,
so the final step preserves the claim. The two translated label
ranges are disjoint. By the translation identity only $r\bmod N$
matters.

Take one occurrence $x<r$ of a shared label and another $x'\ge r$.
Write $q_i=Q_i(x)$, $\lambda_i=3^{q_i}2^{-i}$. Since $q_k=Q_k(x')$,
$$
                x<r,\qquad T^k x=T^k x'\ge\lambda_k r.
$$
At the first $i$ with $T^i x\ge\lambda_i r$, an odd step has added
$1/2$ after rescaling the strict inequality at $i-1$. Thus
$$
             \lambda_i r\le T^i x<\lambda_i r+1/2.
$$
For each $1\le q_i\le i\le k$ this leaves at most one integer
value, and together with $i,q_i$ it determines the final label.
This gives the [initial bound](../formal/Collatz/CutLabels.lean) $k(k+1)/2$.
The next restrictions reduce it by a factor of three.

### 1.1. Three disjoint positions for each shared label

Let $q$ denote the number of odd steps including the first crossing
at step $i$, and put $s=3^q r/2^i$. Its endpoint $u$ obeys
$$
                s\le u<s+1/2,\qquad u\equiv2\pmod3.
$$
For $q\ge2$ it also obeys $u\not\equiv5\bmod9$. Indeed, after the
first odd departure all later states are prime to three, so the
preceding odd state $(2u-1)/3$ is a unit. Also $q<i$. If all inputs
so far were odd, $u+1=(3/2)^i(x+1)\le s$ since $x<r$ and the cut
is integral.

[The following three exclusions](../formal/Collatz/CutBlocks.lean)
hold between any two first crossings.

* The same $q$ cannot occur at consecutive steps. The two intervals
  start at $s$ and $2s$, so the second integer would have to be $2u$.
  It has the wrong residue modulo three.
* At the same step a crossing of count $q+1$ would have an integer
  $v$ in $[3s,3s+1/2)$. Hence $v=3u$ or $3u-1$. The first is
  divisible by three and the second is $5\bmod9$.
* A crossing at $(i+1,q+1)$ has $v\in[3s/2,3s/2+1/2)$.
  The only possibilities for $2v-3u$ are $-1,0$, while $v\equiv2\bmod3$
  would give $2v-3u\equiv1\bmod3$.

Choose one crossing per shared label. Assign it the three positions
$(i,q),(i+1,q),(i+1,q+1)$. They are disjoint across labels, since
coincidence would give one of the exclusions or identical crossing
data. All positions lie in $1\le q<i\le k+1$. There are $k(k+1)/2$
positions in total. This proves the stated bound. Restricting odd
counts only removes shared labels.

## 2. A stationary comparison

On the ternary integers use normalized Haar probability $m$,
including nonunits. For $z$ a unit let $m_j(z)$ denote minimum total
cost of $j$ inverse steps $x\mapsto (2^e x-1)/3$ with $e\ge1$
and every state a unit. Put
$$
    D_j(z)=3^j2^{-m_j(z)},\qquad
    R(z)=\sup_w \sum_{i=1}^{|w|}3^{i-1}2^{-H_i(w)},
$$
where the supremum runs over such finite words and $H_i$ is the
cumulative total. Take $m_0=0$, $D_0=1$ on units, and
$m_j=+\infty$, $D_j=R=0$ on nonunits.
These are measurable as a word of depth $j$ needs only $j+1$ trits.

A word of length $j$ is legal on two residue classes modulo $3^{j+1}$
by pulling back the two terminal unit trits. For $1<p<2$,
$$
   \int D_j^p\,dm
       \le\frac23\left(\frac{3^{p-1}}{2^p-1}\right)^j .
$$
This follows by summing over all positive gaps. The base is strictly
below one by strict concavity of $\log(2^p-1)$ between $p=1$ and
$p=2$. Hence
$$
    R\le\frac13\sum_{j\ge1}D_j,\qquad
    R^+=R+\frac12\sum_{j\ge0}D_j\ \in L^p(m),\quad 1\le p<2.
$$
For the threshold $a_*>1$ solving
$a_*\log a_*-(a_*-1)\log(a_*-1)=\log3$, set $\theta=1/a_*$.
We use
$$
 \sup_{z\ {\rm unit}}m_j(z)/j\to a_*,
       \qquad m_j(z)/j\to a_*\quad\text{for almost every unit }z .
                                                               \tag{1}
$$
The uniform statement is the [finite slope theorem](CollatzFiniteSlope.md),
since the tests are on finite residues. The lower almost-everywhere
bound also follows directly. For $1<b<a_*$ the set $m_j\le bj$
has measure at most $(2/3)3^{-j}\binom{\lfloor bj\rfloor}j$,
summable by the elementary exponential binomial bound and the
threshold equation. Apply Borel–Cantelli.

Take i.i.d. uniform trits $(w_i)_{i\in\mathbb Z}$. Define
$$
 t=\sum_{i\ge1}w_i3^{-i},\qquad
 u_s=\sum_{i\ge1}w_{s+i}3^{-i},\qquad
 Z_s=\sum_{i\ge0}w_{s-i}3^i\in\mathbb Z_3.
$$
Then $u_s=\{3^s t\}$ and $Z_s\equiv\lfloor3^s t\rfloor\bmod3^s$
almost surely. The pair $(Z_s,u_s)$ has stationary law
$m\times{\rm Uniform}[0,1]$ and is ergodic by the Bernoulli shift.
Define
$$
  G(z,u)=\sum_{d\ge1}\mathbf1_{\{d-u<R(z+d)\}},\qquad
  c=\theta\,\mathbb E G=\theta\int R\,dm>0.
$$
The identity follows by translation invariance and integration over
$u$. Write $G^+$ for the same sum using $R^+$. Both functions are
in $L^p$ for every $1\le p<2$. Choose $p<p'<2$. For $d\ge2$
the individual indicator has $L^p$ norm $O((d-1)^{-p'/p})$ by the
moment bound, and these norms sum.

## 3. The cut test at a given odd count

Fix $1\le s\le k$ and $r=\lceil Nt\rceil$. A label $(y,s)$
counts toward the excess if it comes from both $x<Nt$ and $x'\ge Nt$
in $[0,N)$. Necessarily $0<y<3^s$ and $y\ge3^s t$. Excluding the
null set of ternary endpoints, write
$$
      y=\lfloor3^s t\rfloor+d,\qquad d\ge1,\qquad y-3^s t=d-u_s .
$$
Reverse the shortcut trajectory. Each odd inverse move, together
with the preceding string of inverse doublings, gives a positive gap
$e_i$. Write $B=\sum_{i\le s}3^{i-1}2^{-H_i}$ for the resulting
offset. The total is at most $k$ and
$$
                      x=2^k3^{-s}(y-B).                          \tag{2}
$$
The first $s-1$ steps have all vertices units, since the next odd
inverse requires a unit. Conversely, a legal unit word of length $s$
and total at most $k$ gives exactly this positive integer preimage
by filling with inverse doublings. Each odd inverse step lands at
a positive odd integer. Since $y<3^s$, the preimage is below $N$.

Let $E_{k,s}$ be the number of shared labels at this odd count. The
first $s-1$ steps for the occurrence $x<Nt$ are legal at $Z_s+d$,
since they use only $s$ trits. Its last term in $B$ is at most
$D_{s-1}(Z_s+d)/2$. Thus each counted $d$ satisfies
$$
 d-u_s<R(Z_s+d)+D_{s-1}(Z_s+d)/2,\qquad m_{s-1}(Z_s+d)\le k.       \tag{3}
$$
In particular $E_{k,s}\le G^+(Z_s,u_s)$. Count zero contributes no
excess, as there is just one all-even word.

For the converse fix $0<\varepsilon<\min(\theta,1-\theta)$. For
almost every $(z,u)$ and each $d$ counted by $G(z,u)$ there is a
finite legal prefix at $z+d$ whose offset exceeds $d-u$. We can
also choose a first legal gap so large that its offset plus *any*
continuation of the form constructed just below has offset smaller
than $d-u>0$.

For that construction fix $a_*<b<1/(\theta-\varepsilon)$. By (1)
take a fixed large $\ell$ with $K=\sup m_\ell$ on units satisfying
$3^\ell<2^K$ and $K+5<b\ell$. At every unit use a minimizing
$\ell$-word, raising its last label by a multiple of six to achieve
a total in $[K,K+5]$. This preserves legality modulo nine.
Repeat and fill any leftover steps with legal labels at most six.
Thus for every continuation length $l$ there is a legal continuation
with total at most $bl+O_b(1)$ and offset at most $C_b$, since each
full block scales subsequent offsets by at most $3^\ell2^{-K}<1$.
A first gap $e$ with $2^{-e}(1+3C_b)<d-u$ therefore suffices for the
smaller offset. Such legal gaps are available by adding multiples
of six.

Both fixed prefixes work at any positive integer unit $y$ matching
$z+d$ in $s$ trits when $s$ is large enough. Completing to length
$s$ at that integer gives two words of total at most
$bs+O_{z,u,d,\varepsilon}(1)$, hence at most $k$ whenever
$s\le(\theta-\varepsilon)k$ and $s$ is large enough. Their offsets
strictly straddle $d-u$. Consequently, with $(z,u)=(Z_s,u_s)$ and
$y<3^s$, they give a shared label by (2).

## 4. Averaging along the tripling shift

For the lower bound restrict $G$ to $d\le m$, $d-u\ge1/m$, with
a witnessing prefix of total at most $m$. Denote this function by
$G_m$. Then $G_m\uparrow G$ almost surely. For fixed $m$ the preceding
construction is uniform because the first gap for the smaller offset can be chosen
bounded in terms of $m,\varepsilon$, and $y<3^s$ holds for all $d\le m$
and $s$ sufficiently large depending on $m,t$ since $t<1$. Therefore
$E_{k,s}\ge G_m(Z_s,u_s)$ on the lower range
$s\le(\theta-\varepsilon)k$ from some index on. By the ergodic
theorem the lower limit of $k^{-1}\sum_s E_{k,s}$ is at least
$(\theta-\varepsilon)\mathbb E G_m$.

For $s\ge m+1$ use (3) to bound $E_{k,s}$ above by $G^{(m)}(Z_s,u_s)$,
where $G^{(m)}$ is defined as $G$ with offset bound
$R+\tfrac12\sum_{j\ge m}D_j$. On the high range
$s\ge(\theta+\varepsilon)k$ we may impose on each term the extra
condition
$$
             \exists j\ge m:\ m_j(z+d)\le(j+1)/(\theta+\varepsilon).
$$
Write $H^{(m)}$ for the resulting function. We have
$G^{(m)}\to G$ almost surely, since equality with $d-u$ has
probability zero. Also $H^{(m)}\to0$ almost surely by (1). Both
are dominated by $G^+$. Again the ergodic theorem gives an upper
limit of at most
$(\theta+\varepsilon)\mathbb E G^{(m)}+\mathbb E H^{(m)}$.

Send $m\to\infty$ and then $\varepsilon\downarrow0$ along a
countable sequence to obtain the asserted almost sure limit.
The average is bounded in every $L^{p'}$ for $1<p'<2$ by the same
bound on $G^+$ and the triangle inequality. Thus the convergence
also holds in every $L^p$, $1\le p<2$. The excess itself depends
only on $t$, so these conclusions concern uniform real cuts with no
auxiliary trits. This argument determines the typical order. The
possible gap between linear and quadratic order for the worst cut
is discussed in the [rational-cut analysis](CollatzRationalCuts.md).

## 5. Quantitative concentration

The same limit holds in every finite $L^p$. More precisely let
$B_k(t)=F_k(\lceil2^k t\rceil)-A(k)$ and take $t$ uniform on
$[0,1]$. For each $\varepsilon>0$ there is a $b>0$ such that
$$
 \Pr(B_k(t)>(c+\varepsilon)k)\ll_\varepsilon e^{-b k^{1/3}},
 \qquad
 \Pr(B_k(t)<(c-\varepsilon)k)\ll_\varepsilon e^{-b k}.           \tag{4}
$$
The deterministic quadratic bound then gives the claim about
all finite moments.

**A tail bound on the number of crossings.**
Let $R^\#(z)$ be the supremum defining $R$, except that the last
step may end at a nonunit. The root must still be a unit. Use
$G^\#$ for the corresponding count at $(z,u)$. A subscript $L$
on either offset and $\le L$ on either count restrict the allowed
words to total cost at most $L$.
Equation (2) gives $E_{k,s}\le G^\#(Z_s,u_s)$ pointwise outside
the null set of ambiguous cuts because all $s$ reversed steps need only
$s$ trits when the last need not give a unit.

For some $\eta>0$ we have
$$
 \int(R^\#-R^\#_L)\,dm+\int(R-R_L)\,dm\ll e^{-\eta L}.
$$
Indeed truncate any candidate at its last cumulative total at
most $L$. Later terms with index $j\le L/4$ total
$O(3^{L/4}2^{-L})$. For $j>L/4$ bound each by $D_{j-1}/2$
and sum using the geometric moment estimate of §2. The same
estimates hold for the mean differences of the corresponding
$G$ functions, by integrating over $u$ and translating $z$.

For $0\le u<1$ we have $G^\#_{\le L}(z,u)\le L(L+1)/2$. Each counted $d$
has a witnessing word at $z+d$. Stop at the first index $j$ where
the partial offset $B_j$ exceeds $d-u$. Writing $h=H_j$, we have
$$
 0<2^h(B_j-d+u)\le3^{j-1},\qquad
           2^h(B_j-d)\equiv2^h z\pmod{3^j}.
$$
Thus for a fixed $j,h$ the integer $2^h(B_j-d)$ is unique. Its
residue modulo $2^h$ recovers the word. In fact the last term of
$2^hB_j$ is $3^{j-1}$. Subtract it and read off the last gap as
the binary valuation of the remainder if $j>1$. Divide out that
power of two and repeat. The first gap follows from the total.
Hence $d$ too is unique. Combining this count with the mean
truncation error gives
$$
              \mathbb E\exp(b_0\sqrt{G^\#})<\infty                \tag{5}
$$
for some $b_0>0$.

**Two exceptional ranges.** We have
$$
             \Pr(E_{k,s}>G(Z_s,u_s))\ll e^{-\eta' s}
$$
for some $\eta'>0$ by (3), since adding $D_{s-1}/2$ to $R$ increases
the expected count by exactly $\tfrac12\int D_{s-1}\,dm$.
For any fixed $0<\xi<\min(\theta,1-\theta)$,
$$
             \Pr(E_{k,s}>0)\ll_\xi e^{-b_\xi s}
              \quad(s\ge(\theta+\xi)k)                            \tag{6}
$$
with $b_\xi>0$. For $d\le e^{\gamma s}$ use the second condition
in (3) and the exponential binomial bound in (1), taking $\gamma>0$
small enough. For larger $d$ sum the probabilities
$\Pr(R^+(Z_s+d)>d-1)$ using any moment strictly between one and two.

**Finite trit approximations.**
Set $L=\lfloor k^{1/3}\rfloor$ and
$$
        Y_s=G_{\le L}(Z_s,3^{-L}\lceil3^L u_s\rceil).
$$
This variable depends on trits $w_{s-L},\ldots,w_{s+L}$ only.
Rounding up changes the mean of $G_{\le L}$ by at most $3^{-L}$, since
the expected count with offset bound $R_L+3^{-L}$ exceeds
the mean for $R_L$ by $3^{-L}$. Thus $\mathbb E Y_s\to\mathbb E G$.
Also (5) holds uniformly for $Y_s$, possibly decreasing $b_0$,
since $Y_s\le1+G^\#(Z_s+1,u_s)$ by shifting the summation index.

Outside probability $O_\xi(e^{-b'_\xi L})$,
$$
           B_k(t)\le \xi k +\sum_{1\le s\le(\theta+\xi)k}Y_s .
                                                                    \tag{7}
$$
Indeed the high range contributes zero by (6). For $s\ge L$
the failure of $E_{k,s}\le Y_s$ costs at most the sum of the
preceding exceptional probabilities and
$k\,\mathbb E(G-G_{\le L})$, by integrality and upward rounding.
For $s<L$ use (5) and the union bound at height $\xi k/L$
for each $G^\#(Z_s,u_s)$.

Group the terms of (7) by residue modulo $2L+1$, giving independent
variables within each group. For $l$ independent nonnegative
variables $Y_i$ satisfying the uniform bound (5), the probability
of exceeding the summed means by $\xi l$ is
$O_\xi(e^{-b''_\xi\sqrt l})$. To see this truncate each at $l$,
paying $O(l e^{-b_0\sqrt l})$ for any truncation. At
$\lambda=b_0/(2\sqrt l)$ the moment generating function of a
truncated term is at most
$1+\lambda\mathbb E Y_i+O(\lambda^2)$, by the Taylor remainder
and $\lambda y\le b_0\sqrt y/2$ for $0\le y\le l$.
Multiplication and Markov's inequality give the bound.

Here each group has $l\asymp k^{2/3}$ terms. Choose $\xi$
small enough that $\xi+(\theta+\xi)(\mathbb E G+2\xi)<c+\varepsilon$,
then take a union bound over the groups. This gives the upper
tail in (4).

For the lower tail, in §4 choose $\xi$ small and then a fixed
$m$ large so that the mean lower count times $\theta-\xi$
exceeds $c-\varepsilon/3$. Replace the lower count by a smaller
function of finitely many trits, using the infimum over the
cell of $u$ in a sufficiently fine ternary grid. This sacrifices
arbitrarily little in expectation because there are only finitely many
words of total at most $m$ and finitely many thresholds for
$d\le m$. Restrict $s$ to $\xi k\le s\le(\theta-\xi)k$,
decreasing $\xi$ first if necessary. The uniformity issue $y<3^s$
can now be handled by discarding $1-t\le (m+1)3^{-\xi k}$.
For all sufficiently large $k$ the mean of the resulting sum
exceeds $(c-2\varepsilon/3)k$. Partitioning into a fixed number
of residue classes with independence inside each as above and applying Hoeffding's
inequality within each gives the claimed exponential lower tail.


## 6. A parity criterion at ternary rational cuts

For an integer $a\ge1$ take the cut $r_{k,a}=\lceil2^k/3^a\rceil$.
Retain only labels $(y,s)$ with $s\ge 11k/20$. Write $B^*_{k,a}$
for the number of distinct retained labels on
$[r_{k,a},r_{k,a}+2^k)$ minus their number on $[0,2^k)$.
The cut formula still holds with this restriction. In particular
$B^*_{k,a}$ counts the retained labels shared on opposite sides of
$r_{k,a}$ in the initial block.

**Dichotomy.** The [identity for the excess](../formal/Collatz/CutReduction.lean),
[construction of labels](../formal/Collatz/CutLaunch.lean),
[binary congruences](../formal/Collatz/CutBinary.lean) and
[final implication](../formal/Collatz/CutEquivalence.lean) prove the
dichotomy in Lean. The following statements hold without any of the
probabilistic or asymptotic inverse inputs of §§2–5.

* If every positive integer reaches 1, then for every fixed $a$,
  $B^*_{k,a}=0$ for all sufficiently large $k$.
* Otherwise there are $c_0>0$ and $a_0$ such that for every fixed
  $a\ge a_0$, one has $B^*_{k,a}\ge c_0 k$ for all sufficiently
  large $k$. The onset may depend on $a$.

Thus it would suffice to show
$\liminf_{a\to\infty}\liminf_{k\to\infty} B^*_{k,a}/k=0$.
This estimate is open. At these particular cuts even the
unrestricted excess is at most $(a-1)k$. More precisely, put
$$
    X_a=\lfloor(3/2)^a\rfloor-1
$$
and write $P_{k,a}$ for the largest odd count in any shared label
at this cut, with zero for an empty set. Then
$$
        P_{k,a}=\max_{1\le x\le X_a}Q_k(x)+O_a(1),                \tag{8}
$$
with the same convention for the maximum. For a fixed $a$,
$B^*_{k,a}=0$ eventually if and only if every positive integer
through $X_a$ reaches 1. The equivalence itself places no upper
bound on the transient times of those starts.

### 6.1. The integer difference

Take the left occurrence $x$ of a shared label as in §1, and set
$$
      D_i=3^a T^i x-3^{Q_i(x)}2^{k-i},\qquad 0\le i\le k.
$$
Then $D_0<0$ and $D_k>0$, the latter by the occurrence strictly
to the right of $2^k/3^a$. For $i<k$, $D_i$ has the parity of
$T^i x$, so
$$
  D_{i+1}=\begin{cases}
            D_i/2 & D_i\ \text{even},\\
            (3D_i+3^a)/2 & D_i\ \text{odd}.
           \end{cases}                                      \tag{9}
$$
At the first positive value $D_i$ one has $0<D_i<3^a/2$, so
$1\le Q_i(x)<a$ by divisibility. The first-crossing count of §1
now gives the claimed unrestricted bound.

At the crossing write $q=Q_i(x)$. If the final count is less than
$a$, its contribution is bounded already. Otherwise, once another
$a-q$ odd moves have occurred the positive difference is divisible
by $3^a$. At that time write $D=3^a z$. To bound $z$, observe that
$1+D_i/3^a<3/2$. This quantity decreases at an even step and
is multiplied by $3/2$ at an odd step. Hence
$$
               1+z<(3/2)^{1+a-q}\le(3/2)^a.
$$
All subsequent steps follow the usual shortcut from the positive
integer $z\le X_a$, with the same parity sequence. This proves
the upper bound of (8), with additive error $a$. If every integer
through $X_a$ reaches 1, each such orbit ends with alternating
parity. Then $P_{k,a}\le k/2+O_a(1)$, as claimed.

### 6.2. Realizing every initial orbit

Take any $1\le x\le X_a$. When $x\equiv2\bmod3$ we may replace
it by $(2x-1)/3$, a smaller positive odd integer which maps
immediately to $x$. This preserves failure and cannot lower
$Q_k$ since it inserts an odd step and drops just one input.
Repeat until $x\not\equiv2\bmod3$. Choose $d\ge1$ with
$(3/2)^d<x+1<(3/2)^{d+1}$ and put
$$
                    m=2^d(x+1)-3^d.
$$
Then $0<m<3^d/2$, and $3\nmid m$. For each $a\ge d+1$
put $q=a-d$. The dynamics (9) from $3^q m$ has its first $d$
inputs odd. At step $l\le d$ its value is
$3^q(2^{d-l}3^l(x+1)-3^d)$, so at step $d$ it is $3^a x$.

Take all sufficiently large integers $j$ in the progression
$$
           2^j\equiv 2\cdot3^d-m\pmod{3^{d+2}}.                \tag{10}
$$
This is one residue class modulo $P=2\cdot3^{d+1}$, independently
of $a$. Indeed 2 generates the units at that modulus, by
$v_3(2^{2\cdot3^i}-1)=i+1$ from repeated cubing.
Then $y=(2^j+m)/3^d$ is a positive integer congruent to 2 modulo nine.

For $k-j\ge C_a$ the intermediate label $(y,q)$ at time $k-j$
is shared across the cut. To prove this use (2) with time $k-j$.
Since $y-3^q2^j/3^a=m/3^d$, we need two inverse words with
offsets on either side of $m/3^d$. The first gap one is legal and
gives offset at least $1/2$. For the other take a very large first
gap congruent to one modulo six. This is still legal. In both
cases complete with $q-1$ legal gaps at most six each, which are
always available by the powers of two modulo nine. The second
offset can be made smaller than $m/3^d$ since $q$ is fixed.
This uses bounded totals depending only on $a,x$. Take $C_a$
large enough for both, filling with inverse doublings.
The two positive preimages lie below $2^k$ because
$y<3^q2^j$.

At that stage the difference from §6.1 equals
$3^a y-3^q2^j=3^q m$. Following the remaining $j$ steps, (9)
therefore gives a shared final label of odd count
$$
                 s_j=q+d+Q_{j-d}(x)=a+Q_{j-d}(x).
$$
Use the largest $j$ in (10) not exceeding $k-C_a$. Since
$k-j=O_a(1)$, we get $s_j\ge Q_k(x)-O_a(1)$. All finitely many
$x$ can use common bounds at fixed $a$. This proves (8).

Suppose now that a fixed $x$ fails, reduced as above once and
for all. The construction applies for every $a\ge d+1$ with
the same progression period $P$. Every odd input on the failing
orbit is at least three. Hence
$1\le T^l x\le 2^{-l}(10/3)^{Q_l(x)}x$, and
$$
      Q_l(x)\ge \frac{\log2}{\log(10/3)}l-O_x(1),
            \qquad \frac{\log2}{\log(10/3)}>.57.
$$
As $j$ ranges in (10) from a fixed sufficiently large starting index
through $k-C_a$, the values $s_j$ increase weakly by at most $P$
at each step. They start below $.55k$ and end above $.56k$ when
$k$ is sufficiently large. Thus at least $k/(200P)$ distinct
retained labels occur, proving the second assertion.

### 6.3. Two uniform finite bounds

The [Lean proof](../formal/Collatz/CutReduction.lean) gives
$$
 B_{k,a}\le \min\{\lfloor ka/3\rfloor,\lfloor k/2\rfloor(a-1)\}
 \qquad(a\ge1),
$$
where $B_{k,a}$ is the **full** excess. At this cut the inequalities
at the first crossing are strict. Equality would leave $D_i=0$
through the remaining steps, contradicting $D_k>0$. With $q<a$,
a crossing at step $k$ would give an integer in
$(3^{q-a},3^{q-a}+1/2)$, which is impossible. The three positions
in §1.1 therefore lie in $[1,k]\times[1,a]$. Alternatively, for
each of the $a-1$ possible counts, no two of steps $1,\ldots,k-1$
are consecutive crossing steps. Both arguments are uniform even if
$a$ varies with $k$.

[The profile result](../formal/Collatz/CutProfile.lean) proves (8)
and more. For fixed $a$ and all sufficiently large $k$, every
$0\le s\le Q_k(x)$ with $1\le x\le X_a$ occurs up to bounded
error after the shift by $a$. Indeed apply the construction to a
prefix with odd count $s$, shortening it by a bounded number of
steps if needed to leave room for the inverse words. The constant
can be maximized over all the tested starts.


## 7. Finite tests

The [verifier](../checks/verify_cuts.py) compares direct label counts
with shared labels for every cut through $k=7$. It shifts by additional
whole periods to check periodicity. At larger $k$ it computes all
translation costs from the first and last position of each label and
checks the full and filtered counts by direct enumeration at six ternary
cuts. The [table](../checks/results/cuts.txt) gives the initial number
of distinct labels, the largest cost, the sum of costs and the costs
at each selected cut. The row $k=14$, $a=3$ has a positive filtered
cost even though every positive integer through $X_3=2$ reaches 1.
The test concerns eventual behavior.

Two companion notes treat the [full ternary cost](CollatzTernaryCost.md)
without a filter and [general rational cuts](CollatzRationalCuts.md).
