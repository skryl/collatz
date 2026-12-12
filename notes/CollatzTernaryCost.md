# The full translation cost at ternary cuts

For the shortcut $T$ define
$$
 L_k(n)=(T^k n,Q_k(n)),\qquad
 B_{k,a}=\#L_k([r,r+2^k))-\#L_k([0,2^k)),\quad
 r=\left\lceil 2^k/3^a\right\rceil,\qquad a\ge1,
$$
with integer inputs and $Q_k$ counting the odd inputs. This is the
**unrestricted** translation cost of [Said Duran](https://doi.org/10.5281/zenodo.25075511).
We use §§1–3 and 6 of [the translation note](CollatzTranslationCost.md).
In particular $B_{k,a}$ counts labels shared across the cut in the initial
interval. No filter on the charge $Q_k$ enters $B_{k,a}$.

**Theorem.** There is a constant $\mu\in[1/6,1]$ and a sequence of
rational numbers $b_a$ specified by finite calculations with
$b_a\to\mu$ unconditionally. If Collatz holds, then
$$
       \lim_{a\to\infty}\lim_{k\to\infty} B_{k,a}/k=\mu.
$$
If Collatz fails, then
$$
       \liminf_{a\to\infty}\liminf_{k\to\infty} B_{k,a}/k>\mu.
$$
In particular any proof of the upper bound $\mu$ for that double lower
limit would suffice. We have no such upper bound.

For each fixed $a$, let $X_a=\lfloor(3/2)^a\rfloor-1$. The labels with
$$
                 s\ge a,\qquad y-3^{s-a}\in\{1,2\}
                 \quad\text{for }(y,s)=L_k(n)
$$
account for exactly $\mu_a k+O_a(1)$ of the cost, where $\mu_a$
is rational and $\mu_a=\mu+O(e^{-c a})$ for an absolute $c>0$.
If all starts through $X_a$ converge, the remaining cost is $O_a(1)$.
If some start through $X_a$ fails, the remaining cost grows at least
linearly, with the same positive lower coefficient for every larger
fixed $a$. Defining $\mu_a$ uses actual convergence through $X_a$,
whereas $b_a$ can use any prescribed divergent time horizon.

## 1. An offset estimate

Write $m$ for normalized Haar measure on $\mathbb Z_3$, $m^\times$
for normalized Haar measure on its units. At a unit $z$ reverse odd
steps by $z\mapsto (2^e z-1)/3$ for $e\ge1$, keeping all states units.
For a word $w$ of length $n$ let $H_j$ be the cumulative gap total,
$$
                R_w=\sum_{j=1}^n3^{j-1}2^{-H_j}.
$$
Write $R(z)$ for the supremum of these offsets over finite words and
$R^\#_a(z)$ for the maximum at **exactly** $a$ steps, allowing the
last step to end at a nonunit. Set both functions zero off the units.
The latter maximum depends only on $z\bmod3^a$. Each gap may be
reduced to its positive representative modulo $2\cdot3^{a-1}$,
preserving legality and increasing or preserving the offset.

Here is a concentration estimate of independent interest. Uniformly
in real intervals $I$ of length at most one,
$$
                 m^\times\{R\in I\}\ll |I|^{1/4}.                 \tag{1}
$$
In particular the law on units has no atoms. Also, for some $c>0$,
$$
         \int|R-R^\#_a|\,dm\ll e^{-ca},\qquad
         \int\left(R+\sup_{a\ge1}R^\#_a\right)^pdm<\infty
                        \quad(1<p<2).                            \tag{2}
$$

Indeed if $D_j$ is the largest $3^j2^{-H_j}$ over legal all-unit
words of length $j$, then
$$
         \int D_j^pdm\le\tfrac23(3^{p-1}/(2^p-1))^j,
$$
by summing over all positive gaps as in §2 of the translation note.
The ratio is below one. For comparison with either $R$ or $R^\#_a$,
the best all-unit word through $a-1$ steps can be extended freely in
length. All omitted contributions are at most
$\frac12\sum_{j\ge a-1}D_j$. This gives (2).

For (1), first $R\ge 1/13$ on units, since at each step one may
choose a legal gap at most four, giving
$\sum_{j\ge1}3^{j-1}16^{-j}=1/13$. For almost every unit, the recursion
$$
             R(z)=\max_e 2^{-e}(1+3R((2^e z-1)/3))
$$
attains its maximum at a finite legal gap. For fixed $e$ the next
state on the legal set is Haar on units, by affine change of variables.
Thus (2) and summability show that the candidates tend to zero.
The same argument applies after any finite number of steps, excluding
a countable union of null sets. Choose a maximizing word of length $n$
by iterating the recursion, and write $H=H_n$. Its final state $z_n$
satisfies
$$
                    R(z)=R_w+3^n2^{-H}R(z_n).                    \tag{3}
$$

Take $A>4$ close enough to four and $p<2$ close enough to two that
$6^6/5^5<2^{p(6-A)}$. This is possible since $6^6/5^5<16$.
If $H>6n$, minimize $H_i-Ai$ over $0\le i\le n$, with $H_0=0$.
The minimizing index $l$ is less than $n$. From the state $z_l$
the offset of the remaining word is at most $1/(2^A-3)<1/13$.
The lower bound for $R(z_l)$ and (3) for that suffix imply
$$
          R(z_n)\gg_A 2^{H-H_l}3^{-(n-l)}
                   \ge 2^{H-An}.
$$
For each fixed word the legal set has $m^\times$-mass $3^{-n}$,
and conditional on this set $z_n$ has law $m^\times$. The measure
of all such long maximizing words is therefore
$$
 \ll 3^{-n}\sum_{h>6n}\binom{h-1}{n-1}2^{-p(h-An)}
 \ll 3^{-n}.
$$
Here $\binom{h-1}{n-1}\le 6^n(6/5)^{h-n}$ by the binomial theorem.

If $|I|<2^{-6n}$, at each total $H\le6n$ the intervals
$$
                   (2^H I-2^H R_w)/3^n
$$
are disjoint over different words of length $n$. Indeed the codes
$2^H R_w$ are distinct integers. Subtract the last term $3^{n-1}$
and read the last gap as the binary valuation of the remainder,
then divide and repeat, recovering the first gap from $H$.
By (3) the union bound at this $H$ costs at most $3^{-n}$, using
the common Haar law on units of the last state on every legal set.
Hence $m^\times\{R\in I\}\ll n3^{-n}$. This proves (1) by taking the
largest such $n$ for small $|I|$, since $2^{6/4}<3$.

## 2. The coefficient

For each positive odd $x$ reaching 1 define
$$
 \tau(x)=\min\{t:T^t x=1\},\qquad
 v(x)=\tau(x)-2Q_{\tau(x)}(x).
$$
The exponent $v(x)$ can be negative. Define
$$
 \begin{aligned}
 U_a&=\bigcup_x\{u\in\mathbb Z_3^\times:R^\#_a(x+2^{v(x)}u)>x\},\\
 U&=\bigcup_x\{u\in\mathbb Z_3^\times:R(x+2^{v(x)}u)>x\},\\
 \mu_a&=m^\times(U_a),\qquad \mu=m^\times(U).
 \end{aligned}                                                   \tag{4}
$$
These unions use only the indicated positive odd $x$ reaching 1.
The event for $U_a$ is empty beyond $X_a$, since $R^\#_a\le
(3/2)^a-1$. Thus $\mu_a$ is a proportion of unit classes modulo
$3^a$. For the lower bound on $\mu$ use $x=1$
and $u\equiv1\bmod3$, so $z=1+u\equiv2\bmod3$. The value
$z'=(2z-1)/3$ is Haar on $\mathbb Z_3$ under this condition.
If $z'\equiv2,8\bmod9$, the first two unit gaps can be one, giving
offset $5/4$. If $z'\equiv4\bmod9$, take second gap two. The new
root is $2\bmod3$, so one may take third gap at most three.
The offset is at least $1/2+3/8+9/64>1$. This proves $\mu\ge1/6$.

For each $x$ the input $x+2^{v(x)}u$ has law bounded by $3m/2$.
For $\delta=e^{-ca/2}$ with $c$ as in (2), the probability of
disagreement between the two tests at this $x$ is bounded by
$$
 \tfrac32 m\{|R-R^\#_a|>\delta\}+
 \tfrac32 m\{R>0,\ |R-x|\le\delta\}\ll e^{-ca/8},
$$
by (1)–(2), for $a$ large. Summing over $x\le e^{ca/16}$ and
bounding the remaining tail by $O(\sum_{x>e^{ca/16}}x^{-3/2})$
using (2) proves the exponential comparison with $\mu$.
For $b_a$, restrict the first line of (4) to $\tau(x)\le a$ and
take the proportion. This uses only a finite calculation.
Any prescribed horizon tending to infinity also works, since all
terms through any fixed finite $x$ eventually agree and (2) bounds
the tails uniformly. There is no asserted rate for $b_a\to\mu$.

## 3. Counting the two distinguished labels

Fix $a$. Take $s=h+a$, $h\ge1$, and $y=3^h+z$ with $z=1,2$.
Write $\delta_z=z-1$. A preimage in $[0,2^k)$ with charge $s$
corresponds to a length-$s$ integral inverse word from $y$ of
total at most $k$, padding with inverse doublings, by (2) of the
translation note. The condition for that preimage to be on the
left of the cut is exactly
$$
                            R_w>z.                                \tag{5}
$$
The first $h$ gaps of such a word, of total $H$, are integral
also from $z$ by the congruence modulo $3^h$. From $z$ they land
at a positive odd $x$ and from $y$ at $x+2^H$. Subtracting their
offset from (5) and dividing by $3^h2^{-H}$ shows that the last
$a$ gaps must have offset greater than $x$. Consequently $x\le X_a$.
Moreover $T^H x=z$ with exactly $h$ odd inputs. For all sufficiently
large $h$ depending only on $a$, this last requirement on $x,H$ is
equivalent to $x$ reaching 1 and
$$
                     H=2h+v(x)-\delta_z.                         \tag{6}
$$
Indeed a visit to 2 gives 1 at the very next step, and each full turn
from 1 takes two steps with one odd input. The finitely many possible
$x$ reaching 1 allow a common threshold. Conversely any such $x$
and $H$ give exactly $h$ inverse gaps from $z$, with no leftover
doublings because $x$ is odd. These same gaps are integral from $y$,
and the $a$ further gaps can be taken whenever the test in (4) holds
at $u=2^{2h-\delta_z}$. The last $a$ gaps then need total at most
$2a\cdot3^{a-1}$.

This establishes the left occurrence, up to $O_a(1)$ boundary
values of $h$, just when
$$
                 2h\le k,\qquad 2^{2h-\delta_z}\in U_a .
$$
The right occurrence is automatic in this range for large $h$.
At the unit $y$ take a sufficiently large first gap so the offset
even with continuation is less than one. Use the bounded-offset
construction of §3 of the translation note with a fixed average
cost strictly between $a_*$ and two. The total cost is then less
than $2h$ for $h$ large. Both preimages are below $2^k$ since
$y<3^{h+a}$.

Together the two exponents $2h-\delta_z$ for $1\le h\le k/2$
run once through the integers from one to $2\lfloor k/2\rfloor$.
Powers of two visit each unit modulo $3^a$ once per period.
This gives the claimed $\mu_a k+O_a(1)$.

## 4. The remaining cost

Labels of charge below $a$ are bounded in number by $\sum_{s<a}3^s$.
For $s\ge a$, the difference evolution of §6.1 of the translation
note gives $y-3^{s-a}$ as a forward iterate of some $1\le x\le X_a$
with exactly $s-a$ odd inputs on that orbit segment. If every such
$x$ reaches 1, the difference is therefore in $\{1,2\}$ for large $s$
depending only on $a$. Otherwise the construction of §6.2 there gives
a linear number of labels of charge at least $.55k$ with a common
lower coefficient at all finer fixed cuts. None of these belong to
the two distinguished types for large $k$ by (6). This proves the
theorem.


## 5. Reproducing the finite coefficients

The [checker](../checks/verify_cuts.py) stores the exact rational values
of $R^\#_a$ on residues modulo $3^a$. For each residue it tries legal
first gaps $e$ and then uses the preceding table. It stops once
$2^{-e}(1+3((3/2)^{a-1}-1))$ falls to the current maximum, since
this bound applies to every remaining choice. For $a>1$ the next
state must be a unit. At depth one the last state is unrestricted.

The second part of the [output](../checks/results/cuts.txt) gives
numerators for $\mu_a$ and $b_a$ with denominator $2\cdot3^{a-1}$.
The calculation checks actual visits to 1 for the small list of
inputs used in $\mu_a$, and enforces $\tau(x)\le a$ for $b_a$.
At $a=10$ the counts are respectively 15,304 and 14,308 out of
39,366 unit classes. The theorem asserts the same limiting value
for both ratios. It does not identify that value from this table.
