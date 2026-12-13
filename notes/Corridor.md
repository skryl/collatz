# Following a trajectory between two walls

Write $T(x)=x/2$ for even $x$ and $T(x)=(3x+1)/2$ for odd $x$.
For integers $M>1$ put

$$
L(M)=\max\{t:\text{some }x\text{ satisfies }
                 M\le T^j(x)\le3M\quad(0\le j\le t)\}.
$$

* **Checked in Lean.** If $2M<2^k$, then $L(M)\le2k$.
  At most $k+1$ starts even survive $k$ steps between these walls.
  Both endpoints of the interval count as inside.
* **On paper.** As $M\to\infty$, $L(M)/\log_2 M\to1$. The upper
  bound uses the source theorem of lean_assurance_lab cited below.
* **When the lower wall is the start.** Among all $(k+1)$-bit
  inputs, exactly one stays in its own interval $[x,3x]$ for
  $k$ steps. The checked version covers $k\le10^{15}$. The
  [power separation argument](Gap.md) extends it to all $k$ on paper.

For instance, $3,5,8,4$ stay inside $[3,9]$ and the next value is 2.
An upper exit is also possible. The orbit of 7 begins $7,11,17,26$.

## 1. Counting the possible starts

For each start $x$ write $a_j(x)$ for the number of odd inputs in the
first $j$ steps. A point whose next step stays inside is either odd
and below $2M$, or even and at least $2M$. The image of every viable
odd point exceeds the image of every viable even point. Within either
parity class the order is preserved.

For $x<y$ whose paths stay inside through time $k$, induction gives

$$
 a_j(x)-a_j(y)=[T^j(x)>T^j(y)]\quad(0\le j\le k).
$$

Indeed, differing parities swap the order and change the count
difference by one in the required direction. The paths never meet.
Thus the scores $\sum_{j=1}^k a_j(x)$ lie in an interval of length
$k$, and equal scores give identical prefix counts. The parities
determine the input modulo $2^k$. Since the interval has width
$2M<2^k$, this determines the input exactly. See
[`corridor_capacity`](../Collatz/Corridor.lean).

## 2. Why repeating a state cannot help

Consider a cycle with least and greatest values $a,b$ and $b\le3a$.
The same parity rule holds with $M=a$, including when $a=1$.
In the sorted set of cycle states, the odd points come first, then
the even points. The images of the two groups occur in reverse group
order. In particular $a$ is odd, $b$ is even, and $T(b),T(a)$
are adjacent in the sorted set.

Track this pair in order. While both parities agree, adjacency is
preserved and the gap is multiplied by $1/2$ or $3/2$. The number
of factors of two in the gap decreases by one each time. At the
first disagreement, the pair is the largest odd point and the smallest
even point, namely $(2b-1)/3$ and $2a$. Write $t$ for the number
of matching steps and $s$ for the number of odd ones among them.
With $u=3a-b$, the initial gap is $(u+1)/2$ and the final gap is
$(2u+1)/3$. Therefore

$$
 2^{t+1}(2u+1)=3^{s+1}(u+1).
$$

The coprime factors $u+1,2u+1$ imply $u+1\mid 2^{t+1}$.
The reverse divisibility follows because three is odd. Hence
$u+1=2^{t+1}$ and $3^{s+1}+1=2^{t+2}$. The left side is 2 or 4
modulo 8, forcing $t=0$. Thus $T(a)=2a$ and $a=1$.
See [`closed_strip_small`](../Collatz/Closed.lean).

Consequently any path in $[M,3M]$ with $M>1$ consists of distinct
states. A path lasting $2k+1$ steps gives $k+2$ distinct starts of
paths lasting $k$ steps, contradicting section 1. This proves
[`corridor_exit`](../Collatz/Exit.lean).

For $n>1$ with $2n<2^k$, descent follows as soon as **one**
window $T^i(n),\ldots,T^{i+2k+1}(n)$ stays at or below $3n$.
Conversely, convergence to the cycle through 1 provides such windows
of every length. This is `conjecture_iff_upper_windows`. A survivor
through $2k+1$ must already have used an odd input in $(2n,3n]$.
Forcing a sufficiently long window below the upper wall for every
start remains open.

## 3. The one candidate in each bit length

Let $p=\log_3 2$. The only count sequence with
$1\le3^{a_j}/2^j<3$ at all times is $a_j=\lceil pj\rceil$.
Its differences are the upper mechanical word. For $x\ge2^k$, the
[gap bound](Gap.md) forces the lower slope inequality from survival
through time $k$. Positivity of the additive offsets gives the upper
one from $T^j(x)\le3x$, since $3^{a_j}=3\cdot2^j$ is impossible
for $j>0$.

In the reverse direction the lower wall follows by positivity.
For $s=a_j>0$, the same gap bound applied to $s-1$ yields
$3^s+s\le3\cdot 2^j$ (for $s=1$ use $j\ge1$ directly).
The [offset bound](Cuts.md) for a safe word gives
$2^j T^j(x)\le 3^s(x+s/3)\le3^{s}x+sx$ since $3^s<3\cdot2^j\le3x$.
This proves the upper wall. The residue of the prescribed word
occurs exactly once in $[2^k,2^{k+1})$. See
[`strip_candidate_iff` and `strip_candidate_inside`](../Collatz/StripWord.lean)
and the [finite checks](../checks/corridor.py).

## 4. The asymptotic length with a free starting point

For a path inside the interval write $z_j=\log_3(T^j(x)/M)$. Then

$$
 z_j=z_0+a_j-pj+\delta_j,\qquad
 0\le\delta_j=\sum_{\substack{0\le i<j\\T^i(x)\ \mathrm{odd}}}
 \log_3\left(1+\frac{1}{3T^i(x)}\right)\le\frac{j}{3M\log 3}.
$$

By the checked bound its length $t$ is $O(\log M)$. Put $r_j=pj-a_j$.
Since $0\le z_j\le1$, the range of the $r_j$ is at most $1+O(t/M)$.
If it were at least one, some $1\le h\le t$ would have
$\|hp\|=O(t/M)$, where the norm is distance to an integer. The
[linear forms estimate](Gap.md), applied in absolute value to
$h\log2-\operatorname{round}(hp)\log3$, gives $\|hp\|\gg h^{-C}$
for an absolute $C$. The finitely many small $h$ are harmless.
Thus the range is strictly less than one for all sufficiently large $M$.
With $\alpha=\max r_j$ we get $a_j=\lceil pj-\alpha\rceil$
simultaneously, since $r_0=0$ and $0\le\alpha<1$.

Apply [Sharp source bounds for perturbed mechanical Collatz itineraries,
Theorem 1](https://rstation.ai/problems/collatz/papers/326/v1)
with no edits and positive integer source. Uniformity over the intercept
gives $\log_2(3M)\ge(1-\epsilon)t-O_\epsilon(1)$ for every
$\epsilon>0$. This part relies on the cited preprint and is ineffective.

For the other direction, let $t=\lfloor\log_2 M-2\log_2\log_2 M\rfloor$.
The $t+1$ points $\{pj\}$ for $0\le j\le t$ include 0. Take the
midpoint $\alpha$ of a largest complementary arc. Every point of
the orbit $\{\alpha-pj\}$ on the circle stays at distance at least
$1/(2(t+1))$ from zero. The interval of $x$ with
$|\log_3(x/M)-\alpha|\le1/(8(t+1))$ has length $\gg M/(t+1)>2^t$
for large $M$. Choose there a representative of the word with
$a_j=\lceil pj-\alpha\rceil$. The multiplicative part alone stays
strictly above $M$, so the displayed bound on $\delta_j$ applies
and leaves every $z_j$ below one. This proves the lower bound.

## Earlier work

The [indexed abstract of William C. Houze's preprint](https://doi.org/10.2139/ssrn.7671945)
already identifies the critical word and gives a sharp exit bound for
the multiplicative coefficient. The earlier literature also treats
balanced cycles and perturbations of mechanical words. The checked
argument here uses the order of the **actual integer heights** and
allows the initial point to vary independently of the lower wall.
We make no priority claim for the mechanical pattern or exit method.
