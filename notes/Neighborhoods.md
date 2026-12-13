# Which vertices can one finite neighborhood identify?

A step in **hypergraph distance** crosses one unordered triple. The ball $B_r(x)$ has all vertices at distance at most $r$ from $x$, with every triple contained in that vertex set. We remember the center and forget the integer labels. [SameBall](../Collatz/Balls.lean) means an actual rooted bijection preserving triples in both directions. Two walks meeting at the same vertex remain identified.

## An exact dichotomy

For each positive integer $x$ exactly one row applies.

| Directed dynamics of the component | Unordered neighborhoods of $x$ |
| --- | --- |
| The component contains a directed cycle. | Some finite radius singles out $x$ among **all** positive integers. |
| The component has no directed cycle. | For **every** finite radius and **every** component, arbitrarily large vertices there have the same rooted ball as $x$. |

The second row is equivalent to $T^j(x)\to\infty$. The radius is always fixed before the copy is chosen. Two distinct vertices cannot agree at **all** radii. See [isolated_iff_cyclic, nonisolated_iff_escapes and neighborhood_dichotomy](../Collatz/Isolation.lean).

For example, an escaping vertex would have copies of every finite neighborhood inside the component reaching 1. The center of the copy can depend on the radius. Finding any number of convergent copies would therefore be consistent with an escaping original.

There are two remaining obligations for Collatz, stated in [conjecture_iff_isolation](../Collatz/Isolation.lean).

* Prove that each vertex is singled out by some finite radius, which may depend on that vertex.
* Prove that every vertex on a directed cycle reaches 1.

The first would exclude escape. It would still allow a second cycle.

## How large a radius?

If both candidates are below $2^k$, [ball_separates](../Collatz/Isolation.lean) distinguishes them at radius

$$r=\left\lceil\frac{5k}{3}\right\rceil+11.$$

This is a worst-case upper bound for bounded labels. For each $r$ there are two distinct labels below $2^{2r+5}$ whose radius-$r$ balls agree. [LongRays](../Collatz/LongRays.lean) gives explicit centers $3\cdot 2^{2r+2}$ and twice that value. They lie so far up a chain of doublings of a multiple of three that every available move in range is just scaling. These estimates establish the order of growth in bits, leaving a gap in the constants.

There is no conflict between bounded-label separation and global recurrence. Centers of copies at progressively larger radii must grow at least exponentially unless the copy is the original vertex.

## Proof outline

### From incidence to a finite return test

The [arrow decoder](Triples.md) works in the interior of a large enough ball. Negative tests such as two predecessors never sharing an edge require spare layers. [BallMap](../Collatz/BallMap.lean) proves that a rooted isomorphism preserves all the information used by these tests within the stated margins.

For $x<2^k$, $k+3$ layers suffice to detect the first arrow. After that, an oriented pair and the next triple determine the next arrow. The two endpoints of that triple cannot both point to the middle, since distinct predecessors never share a triple. In particular a radius of at least $\max(k+3,i+2,j+2)$ detects any equality $T^i(x)=T^j(x)$. See [return_visible](../Collatz/FiniteEvidence.lean).

### From a fixed return to finitely many labels

At fixed depth $d$, a walk uses the ordinary forward step, an even or odd inverse, and optional waits. Unavailable inverses are assigned zero, which is never a vertex. On each progression $a+6^d k$ the result of every such word is affine in $k$, with a nonnegative integer slope. This follows by adding one operation at a time. The intercept for $0\le a<6^d$ is at most $4^d a$.

Above $144^d$, two walks in the same residue class agree exactly when their slopes and intercepts agree. At these scales all failures and endpoint identifications are periodic. Taking $d=2r+2$ suffices to compare the actual rooted balls of radius $r$. The extra two positions cover all incidence tests. See [LocalMaps](../Collatz/LocalMaps.lean) and [ball_period](../Collatz/Balls.lean).

In particular two different times $i,j\le d$ cannot give the same vertex at a root at least $144^d$. Such an equality would persist when the root is increased by $6^d$. The increments at time $i$ and $j$ would be equal, but the former has the form $6^a 2^{d-i}3^d$, with $a$ counting odd inputs. Equality forces the same $a$ by cancelling powers of three, and then the same time. Thus any given return leaves only finitely many candidate labels. See [no_repeat_large](../Collatz/Returns.lean).

### From finitely many candidates to a unique label

A finite tree of predecessors detects one more ternary digit of a vertex coprime to three with at most five extra layers. This is the finite version of the [rigidity argument](Triples.md). All multiples of three have identical unbranched predecessor trees. The full hypergraph also reveals forward steps, so an initial string of halvings and one odd step suffice to resolve this ambiguity. See [Past](../Collatz/Past.lean) and [Ternary](../Collatz/Ternary.lean).

One hyperedge spans two predecessor layers. After $i$ initial halvings only $k-i$ original bits need to be distinguished, and two ternary digits suffice for each three binary digits. [Isolation](../Collatz/Isolation.lean) combines these estimates. Applying bounded-label separation to the finite candidates left by a return gives a single isolated vertex.

### When there is no return

A valid length-$d$ word from $x$ to $u$ gives $T^i(x)=T^j(u)$ for some $i+j\le d$. If a second word ends at the same $u$ with clocks $p,q$, then

$$T^{i+q}(x)=T^{p+j}(x).$$

No repeat through time $2d$ forces $i+q=p+j$. On replacing $x$ by a congruent root modulo $6^{3d}$, the two new endpoints now agree after $j+q$ steps and have the same residue modulo $2^{j+q}$. The fixed-time map is injective within each such residue class, so the two endpoints coincide there as well. Applying the argument in both directions gives a genuine rooted isomorphism.

For the copy, any sufficiently large center has the needed nonrepetition bound. Every component supplies arbitrarily large vertices in the required residue class. This proves [escaping_copy](../Collatz/Acyclic.lean) even for a small original root.

## What survives deleting vertices?

[Delete the first $N$ vertices](../Collatz/Tail.lean) and retain only triples lying entirely above $N$. If $n,T(n)>N$, the triple at $2n$ still links them.

* A surviving component containing only multiples of three is one ray $a,2a,4a,\ldots$ with $N<a\le 2N$ and $T(a)\le N$.
* Every other component still contains arbitrary fixed-length blocks on any progression in every sufficiently large relative interval. [Safe](../Collatz/Safe.lean) finds a unit target in the component which no deleted vertex reaches. Its entire predecessor set survives. [TailWindows](../Collatz/TailWindows.lean) applies the placement results to this target.

Every sufficiently large rooted ball type of the original graph occurs arbitrarily far out in each component of the second kind. One can even copy a whole list of consecutive ball types with a common translation. Consequently a label constant on surviving components and determined, beyond a finite prefix, by one fixed-radius rooted neighborhood must be constant on all surviving vertices. See [local_cut_constant](../Collatz/Locality.lean).

## How often does each rooted type occur?

For radius $r$, put $p=6^{2r+2}$ and $M=144^{2r+2}$. Count the vertices $y$ in $[M,M+p)$ with the same rooted ball as $x$, and call this integer $a$. [`ball_frequency`](../Collatz/Frequencies.lean) proves that for all $X$ the number of copies in $[0,X)$ differs from $aX/p$ by a bounded amount independent of $X$. The count is eventually periodic at the level of the membership predicate, even when a rooted ball has no copies beyond the threshold.

By [`escapes_iff_positive_frequency`](../Collatz/Frequencies.lean), a positive vertex escapes exactly when $a>0$ at every finite radius. The fraction may shrink as the radius grows. No fixed positive lower bound at all radii is asserted.
