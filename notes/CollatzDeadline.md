# A finite deadline and first landing sets for Collatz descent

Write $T(n)=n/2$ for even $n$ and $T(n)=(3n+1)/2$ for odd $n$. Put
$$
 \alpha=\log_2 3,\qquad d=1-\alpha/2,\qquad
 \kappa=1-H_2(1/\alpha),\qquad \beta=.08027 ,
$$
where $H_2$ is binary entropy. Unmarked logarithms are natural.
Write $H_B(n)=\inf\{k\ge0:T^k(n)\le B\}$ with the value infinity
on failure. Here $B$ denotes the threshold itself.
For $A\subseteq[1,B]\cap\mathbb Z$, let $H_B^A$ equal $H_B$ if the
first landing is finite and outside $A$, and $\infty$ otherwise.

**Theorem 1.** There are absolute constants $C,c>0$ such that for
uniform positive integers $n\le X$, integers $X\ge B\ge4$, and $t\ge0$,
putting
$$
  \delta=|A|/B,\qquad L=\log_2(X/B),\qquad
  m=1+\min(\log B,\log(1/\delta))
$$
with $\log(1/0)=\infty$, we have
$$
 \Pr\{H_B^A(n)>L/d+C m+t\}
     \le C\left(B^{-\beta}+\delta m^{2-\beta}
                           +\exp(-ct^2/(L+m))\right).              \tag{1}
$$
In particular for all real $X\ge1$ and $B\ge4$,
$$
    \frac1X\#\{1\le n\le X:\min_{k\ge0}T^k(n)>B\}
        \ll B^{-\beta}.                                           \tag{2}
$$
The ordinary orbit has the same minimum. For fixed $b>0$, reaching
$(\log X)^b$ has exceptional proportion $O_b((\log X)^{-b\beta})$
at shortcut deadline $\log_2 X/d+O_b(\sqrt{\log X\log\log X})$.
A logarithmic loss on the landing set is necessary, as shown in §5.

**Context.** Endpoint-uniform power bounds for infinite avoidance
were obtained by [Nashida](https://doi.org/10.5281/zenodo.22986671)
and [Wren, Papers 55](https://rstation.ai/problems/collatz/papers/55/v1)
and [67](https://rstation.ai/problems/collatz/papers/67/v1).
[Weaver, Paper 102](https://rstation.ai/problems/collatz/papers/102/v1)
retains the landing set with a loss $\exp(O(\sqrt{\log B}))$ and a gain
$1/351$ beyond $\kappa$. The blocked moment of [Weaver–Wren, Paper 110,
§5](https://rstation.ai/problems/collatz/papers/110/v1) gives an
infinite-avoidance gain of $1/251$. Our argument combines the
[strong barrier count](CollatzStrongBarrier.md), first-passage
transport as in [Idris Ali Shaik, §§3–4](https://doi.org/10.5281/zenodo.22525724)
and finite estimates for reversed parity words in §2. Its constants
are ineffective because of the Subspace Theorem in the barrier count.

**Barrier input.** The proof works for any $0<\beta<\gamma<.09$
such that for some $0<\eta\le10^{-7}$, in every interval of $2^q$
consecutive nonnegative integers, at most $O(2^{(1-\gamma)q})$
satisfy the following, where $N_i(v)$ counts odd inputs through $i$ steps.
$$
                 \alpha N_i(v)-i\ge-\eta q-1\quad(0\le i\le2q).
$$
Use the [third-moment estimate](CollatzTritCubic.md) (1) at the single
date $\ell=\lfloor7q/4\rfloor\le2q$ with $y=-\eta q-1$ and
$\eta=10^{-7}$. It gives an upper bound
$$
                  O(2^{.91972q+.347(\eta q+1)}).
$$
Since $.91972+.347\cdot10^{-7}<1-.080279$, we may take
$\gamma=.080279$. This argument uses the [separation of disjoint
pieces](CollatzSortedFragments.md), [weighted allocation](CollatzWeightedBudget.md)
and the finite checks in those notes. The [earlier gap estimate](CollatzModulation.md)
gives $\beta=.06961$ with the same first-passage proof. Constants below
may depend on the barrier input.

## 1. Initial transport on translated samples

Choose real $\theta,D\ge1$, integer $R$ sufficiently large and
threshold $B=\theta D2^R$. Take $u$ uniform real on
$[\theta D,(\theta+1)D)$ and, for real $x\ge2R$, integers
$0\le p\le a_0x$, $0\le b\le4\cdot3^p$, $a_0=\eta/100$, set
$$
 N=3^p\lfloor2^x u\rfloor+b,\qquad y=x+\alpha p,\qquad
 F(y,t)=(y-R)/d+C_*R+t.
$$
Let $Q(x,p,b;t)=\Pr(H_B^A(N)>F(y,t))$,
$Q(x;t)=Q(x,0,0;t)$ and
$\Lambda=2^{-\gamma R}+|A|/(D2^R)$.
We show, with absolute $C_*,c_0>0$ and all $t\ge0$,
$$
 Q(x,p,b;t)\ll y^2(\Lambda+e^{-c_0t^2/y}).                       \tag{3}
$$
If $y\le4R$ the Gaussian term is unnecessary. This last assertion also
holds for ordinary samples with $R\le x<2R$.

Start at integer rank $r=\lceil y\rceil+2$, so
$\theta D2^{y-1}\le N\le\theta D2^r$ in an interval of length
$O(D2^y)$. Use decreasing ranks down to $R$, dropping from $q>R$ by
$$
      g=g(q)=\max(1,\min(q-R,\lfloor\eta q\rfloor)).
$$
At rank $q$ the current value is at most $\theta D2^q$. Run until
first reaching $\theta D2^{q-g}$ or below. A timeout means not doing so
within the assigned number $k_q$ of steps. A success is always the
very first crossing of its threshold from the original sample, allowing
elapsed time zero if the start is already low enough. For $x\ge2R$
the first lower rank satisfies $r-g(r)\le x-1$ since $p\le a_0x$.
For ordinary starts with $x<2R$ it is at most $x+3$.

* For $q\le5R$ use $k_q=2q$, except at the initial rank with
  $x\ge2R$, where we use $k_q=\lfloor x\rfloor$.
* For $q>5R$ use the minimum of $q$ (initially $\lfloor x\rfloor$)
  and $\lfloor g(q)/d+c_*t(q/r)^{1/4}\rfloor$.

The ranks decrease geometrically except possibly at the last drop.
Their sum is $O(r)$ and there are $O(1)$ stages with $q\le5R$.
For sufficiently small $c_*>0$ the high-rank slack terms sum to
at most $t$. Total allowance is at most $(r-R)/d+O(R)+t\le F(y,t)$
for suitable $C_*$. A timeout from value $v$ forces
$$
               i-\alpha N_i(v)<g+1\quad(0\le i\le k_q),             \tag{4}
$$
since all earlier values exceed $\theta D2^{q-g}$ and the multiplicative
correction to $3^{N_i(v)}2^{-i}v$ is at most
$(1+1/(3\cdot 2^{q-g}))^{2q}<2$.
Thus for $k_q=2q$ the barrier input counts $O(D2^q2^{-\gamma R})$
possible timeouts **in any one interval of length $O(D2^q)$**.
If this is the initial rank its probability is $O(2^{-\gamma R})$
since the sample is ordinary and $q\le x+3$.

For $k=k_q\le q$, use (4) at $i=k$. Under uniform residues modulo
$2^k$, $N_k$ is binomial $(k,1/2)$ by the parity bijection.
At the initial rank this distribution bounds probabilities up to
a constant for the progression sample since the stride is odd and
the index interval has length $D2^x\ge2^k$. At later ranks it gives
the same upper bounds up to constants on the count divided by $D2^q$
in any interval of length $O(D2^q)$, by covering with full periods.

When the cap $k=q$ or $k=\lfloor x\rfloor$ applies, the entropy
exponent is at least
$$
 k\left(1-H_2\left(\frac{1-(g+1)/k}{\alpha}\right)\right)
                    \ge \kappa k-2(g+1)
$$
by the derivative bound on $[.60,1/\alpha]$. For $k=q$ we have
$q>5R$. At the initial rank $k=\lfloor x\rfloor$,
$q\le(1+\alpha a_0)x+3$, $x\ge2R$. Hence both exponents exceed
$\gamma R$. Otherwise (4) gives
$\alpha(N_k-k/2)>dc_*t(q/r)^{1/4}-2$.
Hoeffding bounds the probability by
$O(\exp(-ct^2/\sqrt{rq}))=O(\exp(-c_0t^2/y))$.
Write $E=\Lambda+e^{-c_0t^2/y}$, omitting the second term when
all stages are capped.

The first timeout costs $O(E)$. At any later rank $q$, a first
landing $v$ following successful stages has elapsed time $h=O(r)$.
Reversing,
$$
 N=2^h3^{-s}v\,P,\qquad 1-O(q2^{-q}/(\theta D))\le P\le1,          \tag{5}
$$
where $s=N_h(N)$. In a successful stage from $Q$ to $Q'$ the
inverse factor at an odd step is $1-1/(2w)$ with $w$ the state
after the step. Such $w$ exceeds $\theta D2^{Q'}$ since an odd step
increases its input. Total defect in that stage is at most
$2Q2^{-Q'}/(\theta D)$, with $Q\ll Q'$. Summing over distinct
$Q'\ge q$ proves (5).

We have $v\asymp\theta D2^q$ because a positive-time crossing lands
above half its threshold, and a time-zero crossing has $q\le x+3$.
For fixed $h$ there are thus $O(1)$ possible $s$ since
$2^h3^{-s}\asymp2^{y-q}$. For fixed $h,s$, the candidate values
$v$ occupy an interval of length $O(D2^q+q)=O(D2^q)$ by (5)
and the original interval length. This is why the translated form of
the barrier input suffices regardless of $\theta$. There are at most
$O(D2^q E)$ timeout values in that interval. For each such $v$ the
possible $N$ occupy length $O(q2^{y-q})$, allowing at most
$O(1+q2^{x-q})=O(q2^{x-q})$ progression indices since $q\le x+3$.
Their individual weight is at most $1/(D2^x)$. Thus all later timeouts
cost $\ll\sum_q rq E\ll y^2 E$.
At $q=R$, add the $|A|\le D2^R E$ prohibited landing sites by the
same argument. This proves (3).

## 2. Transfer with a rare error

We recall the finite digit estimate used here. For an independent
fair binary parity word of length $l$ let $s$ be its number of ones and
$Z$ its affine numerator, so $2^lT^l(v)=3^s v+Z$ for starts having
this word. For fixed $j\ge0$ let $U(l,j)$ be the sum over $s$ of
$$
 \sup_\phi |\mathbb E[\mathbf1_{\{\#\mathrm{ones}=s\}}\phi(Z)]|.
$$
Here $\phi$ is real valued, $|\phi|\le1$, $\phi$ has period $3^{s+j+1}$, and its three
values above each residue modulo $3^{s+j}$ sum to zero.

For some absolute $a>0$,
$$
                    U(l,j)\ll l^{-13}\qquad(0\le j\le al).          \tag{6}
$$
This is a special case of the Lean theorem
[total_power](../formal/Collatz/DigitIteration.lean),
with depth 130, $n=\lfloor l/100^{130}\rfloor$,
$L=\lfloor n^{1/10}\rfloor$ and $a<100^{-130}$.
We include the short argument.

First $\sum_{j<k}U(l,j)\ll l^{.9}$ for $k\le l/10$.
Discard $|s-l/2|>l^{.6}$ by Hoeffding and $Z>2^l l^{.2}$ by
$\mathbb E\sqrt{Z/2^l}=O(1)$, at total cost $O(k l^{-.1})$.
Indeed the update of the nonnegative offset $Z/2^l$ is multiplication
by $1/2$ or $3/2$, followed by addition of zero or $1/2$ respectively,
so the square-root moment contracts up to a constant.
Within each remaining $s$, the $Z$ are distinct by peeling off the
first parity from $Z\bmod2$, then subtracting its contribution
$3^{s-1}$ if odd and dividing by two.
Choose the tests attaining each supremum, changing signs to make the
original slice nonnegative. On a complete period of length $3^{s+k}$
the tests at different digits are orthogonal by centering.
This period is at most $2^l$ for large $l$.
The sum of squares of the sum of the $k$ tests over the truncated
integer interval is therefore $O(k2^l l^{.2})$. By Cauchy–Schwarz
over the retained words and the $O(l^{.6})$ counts, their total
normalized contribution is $O((k l^{.8})^{1/2})$, as required.

In reverse order, concatenating words of lengths $m,n$ and counts
$b,c$ gives numerator $2^n Z_m+3^b Z_n$. Write $U_b(m,j)$ for the
count-$b$ summand in $U$. The product bound at offset $j$ for this
split is $U_b(m,c+j)U_c(n,j)$. Indeed averaging over the right word
first bounds the magnitude by $U_c(n,j)$, and the resulting test in
$Z_m$ stays centered at $b+c+j$ since $2^n$ is a ternary unit.

Split $l\ge100n$ in this reverse order into a prefix and three successive blocks of
lengths $96n,t,n$, averaging over $0\le t\le n$. Bound the prefix
by its total mass one, and the middle count $c$ by
$2^{-t}\binom tc$, which sums to at most two over $t$.
For fixed last count $b\le n$, the first block then uses offsets
$c+b+j\le3n$ when $j<n$. This gives
$$
 U(l,j)\le\frac{2}{n+1}\sum_{i\le3n}U(96n,i)\ U(n,j)
                  \ll n^{-.1}U(n,j).
$$
Iterating 130 times with $n=\lfloor l/100\rfloor$ at each step
proves (6) for sufficiently small $a$, since $U\le1$.

Now fix $x\ge3R$, take $l=\lfloor a_0 x/8\rfloor$ and
$k=\lfloor a l/2\rfloor$, reducing $a$ if necessary so $a\le1$.
For the ordinary sample expose $k$ low bits and let $p$ be their odd
count. The remaining sample has the form
$$
       3^p\lfloor2^{x-k}u\rfloor+b,\qquad
       b=T^k(r_0)\le2\cdot3^p,                                    \tag{7}
$$
where $r_0$ is the prefix residue. We work with independent uniform
low bits. Splitting off $h$ bits has total variation error
$O(2^{h-x}/D)$ by the two boundary periods, and throughout this section
$h\le k+l$. The offset bound follows from
$T^k(w)/3^p\le2^{-k}w+1$ by the affine formula.
Write
$$
     x_p=x-k+\alpha p,\qquad t_p=t-(\alpha/d)(p-k/2).
$$
We compare (7) with the ordinary sample at $x_p$, which can be
written as (7) with $b$ replaced by an independent uniform integer in
$[0,3^p)$ at the same negligible boundary cost.

For fixed prefix, expose the next $l$ bits in both samples. Each
progression stride is odd, so each marginal word is fair. With
$s$ its odd count, the state after these steps is
$$
  3^{p+s}\lfloor2^{x-k-l}u\rfloor+c,\qquad
     0\le c\le4\cdot3^{p+s},\qquad 2^l c\equiv Z+3^s b\pmod{3^{p+s}}.     \tag{8}
$$
Here $u$ is fresh. No path reaches $B$ during these prefixes since
$x-k-l\ge2R$, even allowing the two incomplete periods.

The joint laws of $(s,c\bmod 3^{p+s})$ differ in total variation
by at most $\sum_{j<p}U(l,j)\ll x^{-12}$.
To see this, multiply the second coordinate by $2^l$ and test any
indicator. For each $s$, averaging over the uniform replacement of
$b$ erases, from highest downwards, digits $s+p-1,\ldots,s$.
At each erasure the difference is a centered test of the erased digit,
still so after adding $3^s b$ to the argument. Sum over $s$ and then
over digits, applying (6). This is the finite digit argument of
[DigitMix](../formal/Collatz/DigitMix.lean).
Couple the displayed laws maximally, then sample the corresponding
words and offsets conditionally. On agreement the remaining quotient
in (8) needs a translation by at most four to give identical states.
This costs $O(2^{k+l-x}/D)$ in total variation by the interval length.
Only the unmatched words in the original marginal still require an
upper bound. Such matching is done before the fresh quotient is drawn.

## 3. The ordinary recurrence

For $S=p-k/2$, put $v=x-dk/2$. The event $x_p>v$ has probability
$O(e^{-c k})$ by the binomial bound. Charge that entire branch along
with the unmatched words to an event of probability $\rho\ll x^{-12}$.
On this event, (8) has parameters in (3), since
$p+s\le k+l\le a_0(x-k-l)$. The new scale is
$y'=x-k-l+\alpha(p+s)\asymp x$ and the remaining deadline is
$F(y',t')$ where
$$
                  t'=t-(\alpha/d)(p+s-(k+l)/2).
$$

On $t'\ge t/2$ use (3). On $t'<t/2$ bound the probability on
the charged branch by $\sqrt\rho\,e^{-c t^2/x}$ by Cauchy–Schwarz
since marginally $p+s$ is binomial $(k+l,1/2)$.
Thus the total charged contribution is
$$
                \ll x^{-4}(\Lambda+e^{-c_1 t^2/x}).                 \tag{9}
$$
Every boundary and translation error is absorbed here since
$\Lambda\ge2^{-\gamma R}$. With $Q(z;t')=1$ for $t'<0$,
the matched paths now give
$$
 Q(x;t)\le\mathbb E[\mathbf1_{\{x_p\le v\}}Q(x_p;t_p)]
                    +O(x^{-4}(\Lambda+e^{-c_1t^2/x})).              \tag{10}
$$

Suppose that throughout $R\le x\le3R$, $Q(x;0)\ll M$ for a quantity
$M\ge\Lambda$. We claim that uniformly for $x\ge R$,
$$
                      Q(x;t)\ll M+e^{-c t^2/x}.
$$
Take $c\le c_1$ with $c(\alpha/d)^2\le d/2$. Then
$$
 \mathbb E e^{-c(t_p)_+^2/v}
 \le\exp\left(-ct^2/v+\frac{c^2(\alpha/d)^2t^2 k}{2v^2}\right)
 \le e^{-ct^2/x},                                                  \tag{11}
$$
by $(t_p)_+^2\ge t^2-2t(\alpha/d)S$, $\mathbb E e^{z S}\le e^{kz^2/8}$
and $v\ge x/2$. Induct on $\lfloor x\rfloor$ with majorant
$C(2-R/x)(M+e^{-ct^2/x})$. For large $R$ all retained scales have
$2R\le x_p\le v\le x-1$. The majorant with $t_p$ replaced by
$(t_p)_+$ covers the convention at negative arguments. Use monotonicity
of the prefactor and (11) to bound the first term of (10).
The decrease $R/v-R/x\gg R/x$ absorbs its error. This proves the claim.

Taking $A=\varnothing$, (3) gives $M=R^2 2^{-\gamma R}\ll 2^{-\beta R}$.
In particular, uniformly on the translated samples of §1,
$$
  \Pr\{H_B(\lfloor2^x u\rfloor)>F(x,t)\}
                    \ll 2^{-\beta R}+e^{-c t^2/x}\quad(x\ge R).      \tag{12}
$$

## 4. Localizing the clock for the last transport

To improve the $|A|$ term it now suffices to work with ordinary samples
at $R\le x\le3R$. We use (12) on shorter intervals after fixing
the landing site and time. We first give the complementary estimate
for early arrivals on these intervals.

Let $R'=\lceil\log_2 R\rceil+C_0$, with $C_0$ a fixed large integer.
Let $X'\ge B$ with $x'=R'+\log_2(X'/B)\le4R$.
Take uniform real sampling followed by the floor on
$[X',X'+2^{x'})$. This is a sample of §1 with
$\theta'=B2^{-R'}\ge1$ and $D'=1$. We claim
$$
 \Pr\{|H_B-\log_2(X'/B)/d|>C_2\sqrt{R\log R}\}\ll R^{-\beta}.       \tag{13}
$$
The late tail follows from (12), since $R'=O(\log R)$.
For the early tail, use the ranks of §1 with $r'=\lceil x'\rceil+2$,
stopping at the first rank at most $Q_0=C_3\log R$, with $C_3$
large enough that this rank is above $R'$. If $r'\le Q_0$ the
early event is empty. On this event every rank crossing occurs by
time $O(R)$. At a stage $q>Q_0$ an early crossing within
$$
                   g(q)/d-C_4\sqrt{q\log R}
$$
steps requires, at some integer $i$ up to this number, that
$i-\alpha N_i(v)\ge g(q)-4$. Indeed $v\ge\theta'2^{q-4}$ at the
start of the stage and $T^i(v)\ge3^{N_i(v)}2^{-i}v$.
Since $i\le q$, the union of these binomial tails costs $\ll R^{-10}$
in any length-$O(2^q)$ interval as a fraction of $2^q$, by Hoeffding
and sufficiently large $C_4$.

This applies directly at the initial rank. For each later rank,
(5) holds with defect $O(R2^{-q}/\theta')$ since the elapsed time
is $O(R)$ and all states before crossing exceed $\theta'2^q$.
For fixed elapsed time there are again $O(1)$ possible odd counts,
each giving a length-$O(2^q+R)=O(2^q)$ interval for $v$ and
$O(R2^{x'-q})$ possible starts per $v$. The losses from the inverse
width, elapsed times and ranks total $O(R^3)$, so these exceptional
crossings cost $\ll R^{-7}$. Absent such a crossing, elapsed time
before the stopped rank exceeds
$$
               (r'-Q_0)/d-O\Big(\sum_q\sqrt{q\log R}\Big)
                 \ge \log_2(X'/B)/d-O(\sqrt{R\log R})
$$
by geometric summation. This proves (13).

Return to the original sample and write $X_0=\theta D2^x$. Consider
first landings at a fixed $v\in A$ by $F(x,0)=O(R)$. For fixed
time $h$ there are $O(1)$ counts $s$ and each determines an interval
of possible starts of length
$$
                               O(R X_0/B).                          \tag{14}
$$
Indeed a positive-time landing lies in $(B/2,B]$ and (5) holds
with defect $O(R/B)$ by the elapsed time alone. A time-zero landing
has just one start. Intersect the real preimages under the floor
with $[X_0,X_0+D2^x)$, enlarging lengths by at most one. Each such
interval has probability $O(R/(D2^R))$.

There are $O(\sqrt{R\log R})$ times within
$2C_2\sqrt{R\log R}$ of $\log_2(X_0/B)/d$. For every other time, take
$X'$ the left endpoint of the interval just obtained. It lies between
$X_0$ and $2X_0$. With $C_0$ fixed large enough, the interval in
(13) covers (14), and its length is $O(R X_0/B)$. The center in (13)
changes by at most $1/d$ and $x'\le4R$, so the cost per remaining
time is $O(R^{1-\beta}/(D2^R))$.

Adding the resulting bound to (3) with empty landing set, using
$\beta<1/2$, gives the base case of §3 with
$$
                  M=2^{-\beta R}+R^{2-\beta}|A|/(D2^R).
$$
The ordinary recurrence therefore gives $Q(x;t)\ll M+e^{-ct^2/x}$
on the entire translated family, uniformly for $x\ge R$.

For (1) choose
$$
 R=\lfloor\min(\log_2 B,\beta^{-1}\log_2(1/\delta))\rfloor,\qquad
 D=B2^{-R},\qquad \theta=1.
$$
Bounded $R$ is trivial by adjusting constants. Otherwise $R\asymp m$,
$2^{-\beta R}\ll B^{-\beta}+\delta$ and $|A|/(D2^R)=\delta$.
Use complete octaves $[B2^i,B2^{i+1})$ for $i=0,\ldots,\lfloor L\rfloor$,
so $x=R+i$ and the real sampling followed by the floor is exactly
uniform. Total length is at most $2X$, the deadlines are bounded
by the one in (1), and the Gaussian terms increase with $x$.
Smaller positive starts cost at most $|A|/X$. This proves (1).
Taking $t$ to infinity with $A=\varnothing$ proves (2), using integer
parts and the empty event for $X\le B$.

## 5. A necessary logarithmic loss

**Theorem 2.** For every sufficiently large integer $B$ and every
integer $1\le K\le B$, there is a single set $A\subseteq[1,B]\cap\mathbb Z$
of cardinality $K$ such that for all real $X\ge4B$, with $\delta=K/B$,
$$
 \frac1X\#\{1\le n\le X:H_B(n)<\infty,\ T^{H_B(n)}n\in A\}
                   \gg\delta\log(e/\delta).                       \tag{15}
$$
The lower estimate counts only odd sources with odd landing sites.
For $X\ge C B$ we may even restrict sources to $(X/4,X]$.
In particular, taking $K=\lceil B^{1-\beta}\rceil$ shows an
$O(B^{-\beta}+\delta)$ bound is impossible. The gap between the
two bounds on the set term is less than one logarithmic power.

This is a refinement of [Weaver, Paper 12, Theorem 15](https://rstation.ai/problems/collatz/papers/12/v1)
which constructs atoms of size $\gg(\log B)/B$ for infinitely many
thresholds. We use the balanced inverse word and disjoint exits,
adding one initial halving in reverse to allow *every* sufficiently
large threshold and any prescribed set size.

Take first $1\le K\le B/24$ and $p=\lfloor\log_3(B/(8K))\rfloor\ge1$.
Let $E_0=0$, $E_i=\lceil\alpha i\rceil+1$, $e_i=E_i-E_{i-1}$
for $1\le i\le p$ and define
$$
    \beta_i=\sum_{j=1}^i3^{j-1}2^{-E_j}.
$$
Choose any $K$ odd integers $v$ in $[3B/4,B]$ with
$v\equiv\beta_p\bmod3^p$ for $A$. This is possible since the
denominators are units modulo $3^p$ and $2\cdot3^p K\le B/4$.

For each $v\in A$ start at $u_0=v$ and set
$$
 u_i=\frac{2^{e_i}u_{i-1}-1}{3}
      =2^{E_i}3^{-i}(v-\beta_i).
$$
Every $u_i$ is an odd integer by the congruence, and for $i\ge1$
we have $B<u_i\le4B$ since $2\le 2^{E_i}3^{-i}<4$ and $\beta_i=O(p)$.
The $e_i$ shortcut steps to $u_{i-1}$ pass only through intermediate
values at least $2u_{i-1}>B$, including on the final approach to $v$.
Thus these are first landings after $E_i$ steps. Distinct $(v,i)$
give distinct starts by landing site and time. As
$p\asymp\log(e/\delta)$ this proves (15) for $4B\le X\le C B$
with any fixed $C$.

For uniformity at arbitrarily large $X$, for each $1\le i\le p$ take
a different branch from $u_{i-1}$ by
$$
                   w_i=(2^{e_i+2b_i}u_{i-1}-1)/3
$$
with $b_i=1$ or $2$. Both choices are odd integers and at most one
is divisible by three since the next is four times the previous
plus one. Choose the unit. Then $B<w_i\ll B$ and this exit still
leads first to $v$. By [Weaver, Paper 12, Theorem 14](https://rstation.ai/problems/collatz/papers/12/v1)
there are $\gg X/w_i$ odd sources in $(X/4,X]$ whose first odd
landing at or below $w_i$ is $w_i$, whenever $X\ge C B$ for
sufficiently large absolute $C$. Any intervening even states
before reaching $w_i$ are at least $2w_i$, so the first shortcut
landing at or below $B$ is $v$. There is no double counting.
The first landing determines $v$, and in its reversed sequence of
odd-to-odd gap lengths the first gap differing from the prescribed
$e_j$ identifies $i$. Summing over $i,v$ gives (15).

For $K>B/24$ take the construction at $\lfloor B/24\rfloor$ and
enlarge the set arbitrarily. The same counts of odd sites yield
the estimate because $\delta\log(e/\delta)\le1$.

## 6. Landing entropy

Let $\mu$ be the law of the first shortcut landing at or below $B$,
including a separate symbol on failure, for uniform starts through
$X\ge B$. For every fixed $1<q\le 1/(1-\beta)$,
$$
                \sum_z\mu(z)^q\ll_q B^{1-q}.                       \tag{16}
$$
In particular both Rényi entropy of these orders and Shannon entropy
are $\log B+O_q(1)$ in nats, with an absolute constant at Shannon order.
For odd sources in $(X/4,X]$ with $X\ge4B$, the same assertions
hold for the first odd landing and any limiting law. This sharpens
the $\log B-O(\sqrt{\log B})$ Shannon lower bound of
[Weaver, Paper 102, Corollary 2](https://rstation.ai/problems/collatz/papers/102/v1).

Indeed, let $\mu_j$ denote the $j$th largest mass including the failure
symbol. Applying (1) to the largest $j$ atoms and sending $t$ to
infinity gives
$$
  \mu_j\ll \frac{B^{-\beta}}j+
      \frac1B\big(1+\log((B+1)/j)\big)^{2-\beta}
   \qquad (1\le j\le B+1).
$$
If failure is included we may pad the set with another site for
$j\le B$ and use the trivial bound on the smallest mass.
The $q$th powers of the first term sum to $O_q(B^{-\beta q})$,
those of the second to $O_q(B^{1-q})$ by integration. This proves
(16). Jensen applied to $\log(\mu(z)^{q-1})$ under $\mu$ gives the
Shannon bound. Both entropies are at most $\log(B+1)$.
For the odd source window, restriction costs an absolute factor
in every upper estimate. Each finite first shortcut landing from
above $B$ lies in $(B/2,B]$, where the odd-part map is injective
and produces exactly the first odd landing. This proves the same
bounds there, and finite-dimensional limits preserve (16).
