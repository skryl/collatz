# Many surviving rows in every interval

The [mixed moment bound](MixedMoments.md) limits how many rows can
survive past the last free input bit. Averaging gives a matching lower
bound for **some** interval. Here we give a lower bound for **every**
interval. In particular the construction applies with the unread input
bits fixed to zero, and to each block used in $Z$.

**Status.** This is a paper argument. The step from mixed moments to
the asymptotic estimate uses the Subspace Theorem and is ineffective.
The entropy and probability estimates are on paper. The
[trit edit](../Collatz/Steering.lean), [shift criteria](../Collatz/Shift.lean)
and [interval and rank bounds](../Collatz/Window.lean) have separate
Lean proofs.

## Statement

Use the shortcut map $T$ and let $p=\log_3 2$, $H=h_2(p)$.
For a nonnegative integer $b$, put $I=[b,b+2^k)$. Let
$r=\lfloor\epsilon k\rfloor$ and $n_*=k+r$. For each $m$ let $s_j(m)$ be its
number of odd steps before time $j$.

**Theorem.** Let $F_I(k,r)$ be any one of the following at time $n_*$.

* The number of $m\in I$ with $3^{s_{n_*}(m)}\ge 2^{n_*}$.
* The number of $m\in I$ with $3^{s_j(m)}\ge 2^j$ at every prefix
  $0\le j\le n_*$. Call such inputs **safe**.
* The number of $m\in I$ that never go below $m$ through time $n_*$.
* The number of distinct final heights of the previous set, equivalently
  the rank of the live channel over any field.

There are absolute constants $C,c>0$ such that, for all sufficiently
small fixed $\epsilon>0$ and all sufficiently large $k$ depending on
$\epsilon$, simultaneously for every $b\ge0$,

$$
 \left|\log_2 F_I(k,r)-\big[Hk-(1-H)r\big]\right|
 \le C r e^{-c/\epsilon}. \tag{1}
$$

In particular $Z(k+1,k+r)$ has this estimate by taking $b=2^k$.
The statement allows a small error in the exponential rate at any
fixed positive $\epsilon$. It gives neither a formula for all ratios
$r/k$ nor an effective cutoff for a specific input.

The upper bound is [MixedMoments, section 6](MixedMoments.md).
We prove the lower bound for safe inputs and transfer it to rank.
The idea is to choose two long random parity blocks, each nearly uniform
in a ternary coordinate at the scale we need. Couple their trits to
aim for the chosen interval. Correct the rare failures by moving ones
in a short initial block. Keep track of how far those ones move so
that a **fixed** shift time works for the entire family.

## 1. A high-entropy coordinate for each long block

For an $N$-bit parity word $w$ write $s_j$ for the number of ones
strictly before position $j$, starting at position 0. Let $x(w)$
be its input residue modulo $2^N$. Its normalized phase is the sum
on $\mathbb R/\mathbb Z$

$$
 \frac{x(w)}{2^N}
 \equiv -\frac{1}{2^N}\sum_{j:w_j=1}2^j\overline{3^{s_j+1}},
 \tag{2}
$$

where bars denote inverses modulo $2^N$. This follows from the
[affine offset](Words.md). A contiguous block contributes just its
terms to this sum. Its contribution depends on its position, its bits
and the count before it. Use the representative in $[0,1)$.

Here is the precise version of mixed moments that we use. Suppose
$k\le N\le 2k$, the block has length at least $k/3$, the preceding
count is fixed, and $r\le\log_2 M\le 3r$. Generate just this block
with independent Bernoulli($p$) bits, and call its phase $\phi$.
For some absolute $c_0,C_0>0$,

$$
 \max_z \Pr(\lfloor M\phi\rfloor=z)
 \le M^{-1}\exp\{C_0 r e^{-c_0/\epsilon}+o(k)\}. \tag{3}
$$

Indeed, use [MixedMoments, sections 3–5](MixedMoments.md) with
fragment length $t=\lceil\log_2 M\rceil$. Cover the target bin by
two arcs of length $2^{-t}$. Discard the exceptional event that the
initial $Bt$ bits of the block contain fewer than $t$ ones, with $B$
as there. This costs at most $2^{-4t}$. The remaining block contains
an even number $m\gg1/\epsilon$ of length-$t$ fragments. Fix all
other bits of this block and then the shapes. At each fragment
the absolute end count $S$ satisfies $3^S\ge 2^t$, and for its
starting index $A$ we have $N-A\ge t$. Spacing holds by the same
argument with height $2^{O(k)}$ and $t\gg\epsilon k$. Removing the
exterior phases does not change the moment estimate. The shape cost
is $2^{o(k)}$ at fixed $\epsilon$. This proves (3), with uniform
constants and a uniform $o(k)$ for fixed $\epsilon$.

Call a block of length $a$ typical if its total number of ones is a
specified nearest integer to $pa$ and at every prefix of length $j$
the count is within $k^{2/3}$ of $pj$. For the lengths used below the
probability of this event is at least $k^{-O(1)}$. The exact count has
probability of order $a^{-1/2}$ by Stirling, while the probability of
any large prefix deviation is at most $2a\exp(-2k^{4/3}/a)$ by
Hoeffding. Conditioning therefore preserves (3), absorbing a polynomial
factor in $e^{o(k)}$. The resulting law is uniform on a set of size
$2^{Ha-o(k)}$. Either rounding choice is allowed at a tie.

Let $\eta=\exp(-c_1/\epsilon)$ for a sufficiently small absolute $c_1>0$.
The relative entropy in natural logarithms of the conditioned label
law $\mu$ against the uniform law is bounded by

$$
 D(\mu\Vert{\rm unif})=\sum_x\mu(x)\log(M\mu(x))
 \le \log(M\max_x\mu(x)) \le \eta^6 r. \tag{4}
$$

Choose $6c_1<c_0$, decrease the allowed $\epsilon$, then take $k$
sufficiently large. All subsequent smallness choices follow this order.

## 2. Choosing the blocks and the target precision

Set

$$
 \tau=\lceil\eta r\rceil,\quad Z_0=8\tau,\quad J=32\tau,\quad
 j_0=40\tau,\quad N=n_*+j_0,\quad W=2^{k-2}.
$$

Use $M=3^\ell$ with $\ell$ the least integer for which
$M\ge 100\cdot 2^N/W$, and put $L=\ell+1$.
Then $j_0<r$, $r\le\log_2 M\le 3r$, $L=O(r)$, and $L>J$.

Construct a word $UAB$ of length $N$ as follows.

* Start $U$ with $Z_0$ zeros and $J$ ones. Follow these by a typical
  block with $L-J$ ones of length $d_0$ nearest to $(L-J)/p$.
  Its prescribed count is a nearest integer to $p d_0$. Write
  $d=j_0+d_0=|U|$.
* Divide $N-d$ as evenly as possible between two typical blocks $A,B$.
  Both have length at least $k/3$, since $d=O(r)$.
* Draw the three typical blocks independently and uniformly.

For every $j_0\le j\le N$,

$$
 s_j-pj\ \ge\ (32-40p)\tau-3k^{2/3}>0 \tag{5}
$$

for all sufficiently large $k$. Edits moving ones earlier within $U$
can only improve this bound.

Write $x=\lfloor M\phi_A\rfloor$ and $y=\lfloor M\phi_B\rfloor$.
The counts in the three blocks are fixed. Consequently $x,y$ have
independent laws $\mu,\nu$ satisfying (4), invariant under any
reordering inside $U$.

The positions of the $L$ ones of $U$ are $i_1<\cdots<i_L$. Put

$$
 C(U)=\left[\sum_{a=1}^L 3^{L-a}2^{i_a-N}\right]_{3^L},
 \qquad V(U)=\lfloor C(U)/3\rfloor ,
 \tag{6}
$$

with square brackets for least residues and negative powers for modular
inverses. This keeps $\ell$ trits and sets aside the lowest trit.
Writing $B(U)=\sum_a 3^{L-a}2^{i_a}$ for the offset, the phase of $U$
satisfies

$$
 \phi_U\equiv \frac{C(U)}{3^L} - \frac{B(U)}{3^L 2^N}\pmod 1.
 \tag{7}
$$

Indeed $(2^N C(U)-B(U))/3^L$ is integral and reduces to the required
input contribution modulo $2^N$. The error is at most $d\,2^{d-N}$,
which is $o(1/M)$. All these claims apply to the edited word as well.

Fix a target $z$ modulo $M$. If the edited prefix $U'$ achieves

$$
 x+y+V(U')\equiv z\pmod M, \tag{8}
$$

then $x(U'AB)/2^N$ has circular distance less than $4/M$ from $z/M$
by (2) and (7). Here $x(w)$ denotes the decoded residue of a word,
as distinct from the label $x$ of block $A$.

## 3. Correcting one trit at a time

Read the $\ell$ trits of $x,y$ from least to most significant.
At step $a=L,L-1,\ldots,2$ fix trit $g=L-a$ of the sum in (8).
One unit of edit at this step moves the first $a$ ones of $U$ two
positions earlier. Write $d_a$ for the number of units. The gap
immediately after those ones grows and their mutual order is unchanged.

After any nominal shift at this step, an extra shift by $e$ units
changes $C$ modulo $3^{g+2}$ by

$$
 (4^{-e}-1)3^g\,2^{i_a-N},
$$

using the current position $i_a$. The terms from the first $a-1$
ones vanish in the difference because $3\mid 4^e-1$. As $e$ runs
over $0,1,2$, the residues $4^{-e}$ modulo 9 are $1,7,4$.
Thus the lower $g+1$ trits of $C$ remain fixed and trit $g+1$
takes all three values. This is the desired choice at trit $g$
of $V$. The condition $a\ge2$ ensures $g+2\le L$. See the Lean
theorem `steer_residue`.

An edit can be chosen deterministically after seeing the two current
trits. All previously matched trits stay matched. For the purpose of
defining a probability law on all paths, (6) still makes sense with
negative positions. We keep only paths with ample space on the left.

## 4. Fixing where to start the surviving trajectory

We will choose one $h\in\{2,\ldots,\tau+1\}$ **before** choosing
the target $z$. The bounds we need on the selected edits are

$$
 \sum_{a=h}^L d_a=\tau,\qquad
 \sum_{a=h}^{h+j-1}d_a\le\lfloor j/4\rfloor
 \quad(1\le j\le L-h+1),\qquad
 0\le d_a\le 2\quad (2\le a<h).
 \tag{9}
$$

In particular $\sum_a d_a\le 3\tau$, so $8\tau$ initial zeros suffice.
The $h$-th one has moved to the fixed position
$i=Z_0+h-1-2\tau=6\tau+h-1$. There are exactly $h-1$ ones before it
and $3^{h-1}\le 2^i$.

**Safety after the cut.** The ones numbered $h$ through $J$ were
originally consecutive. In the edited word the one numbered $h+j$
now lies at position

$$
 i+j+2\sum_{a=h}^{h+j-1} d_a
 \le i+j+2\lfloor j/4\rfloor \qquad(0\le j\le J-h).
$$

A prefix of length $t$ starting at $i$ that has seen exactly $j$
of these ones, with $j<J-h+1$, therefore has $2t\le3j$. If it has
seen all $J-h+1$ and ends by $j_0$, use
$2(j_0-i)\le3(J-h+1)$ instead. Since $2^3\le3^2$, these prefixes
are safe. For a prefix ending at or after $j_0$, divide the slope
in (5) by the slope at $i$, which is at most one. The safe suffix
lasts $N-i\ge n_*$ steps. This calculation is abstracted in
`shifted_safe`.

**Location after the cut.** With $b$ as in the theorem, define

$$
 b_0=2^i\left(\left\lfloor b/3^{h-1}\right\rfloor+1\right),
 \qquad I_0=[b_0,b_0+W).
$$

If $n=b_0+u$ has the edited word, then by lifting
$T^i(n)=T^i(u)+3^{h-1}(\lfloor b/3^{h-1}\rfloor+1)$.
For $0\le u<W$ we have $T^i(u)<u+3^{h-1}$ by the carry bound and
$3^{h-1}\le 2^i$. Since $3^{h-1}\le W$, we obtain
$b\le T^i(n)<b+4W$, precisely the desired interval $I$.
See `window_transfer`.

Take $z$ to be the floor of $M(b_0+W/2)/2^N$, reduced modulo $M$.
The circular error from the centre of $I_0$ is at most
$5/M<W/(2\cdot 2^N)$ whenever (8) holds. There is then a unique
representative $n$ in $I_0$ of the edited word's residue modulo $2^N$.
This also works for intervals many periods away from the origin.
Every such $n$ supplies a safe $m=T^i(n)$ in $I$.
At most $2^i$ choices of $n$ can give the same $m$, since the
$i$-bit prefix and the resulting height determine $n$
(`cut_injective` and `shift_count`).

## 5. Choosing one cut that works for every target

Write $\mu_a$ for the conditional law of the next trit of $x$ given
its own earlier trits, in the order $a=L,L-1,\ldots,2$. Put
$t_a(x)=\|\mu_a-{\rm unif}_3\|_{\rm TV}$. This is a function of the
earlier trits alone. Use $u_a(y)$ for the corresponding values under
$\nu$. By Pinsker's inequality, the chain rule for relative entropy
and Cauchy–Schwarz,

$$
 \mathbb E_\mu \sum_a t_a
 \le \sqrt{\ell D(\mu\Vert{\rm unif})/2}
 = O(\eta^3 r),
 \qquad
 \mathbb E_\nu \sum_a u_a=O(\eta^3 r). \tag{10}
$$

Take $\delta=2^{-160}$. For a fixed nonnegative sequence $t$, call
$h$ bad if for some $1\le j\le L-h+1$,

$$
 \sum_{a=h}^{h+j-1} t_a >\delta j .
$$

The number of bad $h$ is at most $\delta^{-1}\sum_a t_a$.
Take the leftmost bad start, cover its witnessing interval, and repeat
from the leftmost uncovered bad start. The chosen intervals are disjoint
and cover all bad starts.

Average over $x$ and $y$ separately, and over the $\tau$ possible $h$.
By (10) there is a single $h$ for which the sum of the two probabilities
of being bad is $O(\eta^2/\delta)\le1/16$. This choice depends only on
the two marginal laws. It precedes choosing the target and is valid
under **any** coupling of these laws. This order is what allows us to
use section 4 without a circular dependence between the shift and $z$.

## 6. Coupling and controlling the cost

Fix $U$ and $z$. In decreasing order of $a$, choose a nominal edit
$n_a$ using only the past. Given that past, the required trit sum
modulo 3 for (8) after this edit is known, including the carry from
the lower trits. If the sum needed is $q$, couple the next trit of
$x$ to $q$ minus the next trit of $y$ by maximal coupling. For finite
laws this matches the minimum mass at every common value, pairing any
remaining masses arbitrarily. Each conditional marginal is exactly its
law given its own past, so the final marginals are $\mu,\nu$.

Let $E_a$ indicate a failed match. Its conditional probability $p_a$
given the past is bounded by $t_a(x)+u_a(y)$ by the triangle inequality
through the uniform law. Upon success set $e_a=0$. Upon failure choose
the unique $e_a\in\{1,2\}$ correcting this trit as in section 3.
Set $d_a=n_a+e_a$. Thus (8) always holds formally and $e_a\le 2E_a$.

Here is the rule for the nominal edits. For $a\ge h$, write $j=a-h+1$
and let $B_j$ be the number of units still to spend in $[h,a]$. Start
at $B_{L-h+1}=\tau\le \lfloor(L-h+1)/4\rfloor$. Use

$$
 n_a=\max(0,B_j-\lfloor(j-1)/4\rfloor),\qquad
 B_{j-1}=\min(B_j,\lfloor(j-1)/4\rfloor)-e_a . \tag{11}
$$

For $a<h$ take $n_a=0$. Allow signed budgets on paths we will discard.
A sufficient event for (9) is

$$
 2\sum_{a=h}^L E_a\le\tau,\qquad
 16\sum_{a=h}^{h+j-1} E_a\le j\quad(1\le j\le L-h+1). \tag{12}
$$

Indeed $\sum_{a=h}^{h+j-1}e_a\le\lfloor(j-1)/4\rfloor$
by integrality, including the small $j$ cases. At each step $B_j$
is at least the sum of the remaining extra costs, by induction from
the first inequality in (12) and the minimum in (11). Thus no budget
becomes negative, $B_0=0$, and the amounts spent satisfy (9).
See `reverse_budget` and `sparse_cost`.

By Markov's inequality and (10), failure of the first condition in (12)
has probability $O(\eta^2)\le1/16$. The probability of either marginal
having a bad start at $h$ is at most $1/16$. On the complement, the
sum of conditional failure probabilities over each interval $[h,h+j)$
is at most $2\delta j$.

For clarity, the $E_a$ need not be independent. Over any fixed such
interval, taken in the exposure order, the conditional expectation
of $\exp(\lambda E_a-(e^\lambda-1)p_a)$ is at most one for
$\lambda>0$. The product over the interval has expectation at most
one by iteration. With $e^\lambda=1/(32\delta)$ we get

$$
 \Pr\!\left\{\sum E_a>j/16,\ \sum p_a\le2\delta j\right\}
 \le (32 e\delta)^{j/16}.
$$

The sum of these bounds over all positive $j$ is less than $1/16$.
Hence (12) holds on at least half the mass of the coupling, uniformly
in $U$ and $z$.

## 7. Returning to independent words and counting

Let $\pi$ denote this coupling of labels. Discard pairs for which
either marginal atom has mass below $1/(8M)$. This loses at most $1/4$
of the mass. On every remaining pair,

$$
 \mu(x)\nu(y)\ge \pi(x,y)/(8M),
$$

since $\pi(x,y)\le\mu(x)$. For each fixed $U$ the target can therefore
be achieved under (9) on at least $1/(32M)$ of **independent** pairs
of typical blocks $A,B$. The edit rule is determined by the labels,
$U$, $h$ and $z$. The coupling is only used to prove this proportion.

There are $2^{H(N-j_0)-o(k)}$ original triples. Given an edited word
and the vector of shifts $d_a$, moving each one back by the recorded
amount reconstructs the original word. By (9) the number of possible
vectors is at most

$$
 \binom{L+3\tau}{3\tau}
 \le \exp\{O(\tau\log(r/\tau))\}.
$$

Distinct edited words give distinct representatives in $I_0$ by the
parity bijection. The shift loses a factor at most $2^i$ by section 4.
Thus the logarithm to base two of the number of safe starts in $I$
is at least

$$
 H(N-j_0)-\log_2 M-i-O(\tau\log(r/\tau))-o(k).
$$

Here $\log_2 M=r+j_0+O(1)$ and $i=O(\tau)$. The expression is
at least $Hk-(1-H)r-O(r e^{-c/\epsilon})-o(k)$ for some absolute
$c>0$. Decreasing $c$ absorbs the logarithmic factor in the edit count.
For fixed $\epsilon$ the remaining $o(k)$ is absorbed for all large $k$.

Every safe start is alive and satisfies the terminal constraint.
For a given terminal height and a given number $s$ of odd steps,
the [fiber bound](Cuts.md) places all safe starts in an interval of
diameter at most $s/3$. There are at most $n_*+1$ choices for $s$.
The resulting loss for rank is at most $(n_*+1)(\lfloor n_*/3\rfloor+1)$,
as in `range_rank_lower`. It costs $o(k)$ in the logarithm. This
finishes (1).

## What this says about the proof strategy

The open channel still has exponentially many independent rows
when the free input bits have run out and a small fixed fraction of
additional bits have been forced. This applies even to the particular
inputs entering $Z$. A proof that contracts at that horizon by
exhausting all the surviving rows cannot work. The estimates allow
every one of these rows to die later. The outstanding conditions are
still [escape and the cycle diagonal](Words.md).

For reproducible finite checks of the trit choices and edit schedules,
see [the test notes](../checks/README.md).
