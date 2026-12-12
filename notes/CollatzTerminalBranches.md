# Terminal branches, invariant components and a single changed input

The [two-segment estimate](CollatzTranslatedBarrier.md) gives stronger tail and label bounds. It also proves convergence of power sums and uniform Gaussian approximations with a separate deadline and clock for each root.

Write $C$ for the ordinary Collatz map and $T$ for the shortcut. Either may be iterated after reaching 1. A visit includes time zero. For $j\ge2$ set
$$
     u_j=\frac{4^j-1}{3},\qquad
     A_j=\{n\ge1:\exists k\ge0,\ C^k n=u_j\}.
$$
Let $h_j$ be the natural density of $A_j$, and $h$ the density of starts reaching 1. All these limits exist by the [natural mean theorem](CollatzNaturalDensity.md).

**Theorem 1.** The sets $A_j$ are disjoint and
$$
     h_j>0\ \Longleftrightarrow\ 3\nmid j,\qquad
     \sum_{j\ge2} h_j=h .
$$
For every $r>0.9659067$ and integer $R\ge8$, let $J_R$ consist of the terminal indices seen from starts through $2^R$. Then
$$
          |J_R|\le2^R,\qquad
          0\le h-\sum_{j\in J_R}h_j\le K_r r^R.                    \tag{1}
$$
This controls the size of a finite selection. The maximum index in that selection can depend on very high excursions of low orbits.

Every positive integer reaches 1 if and only if for each $\varepsilon>0$ some finite initial sum $\sum_{j=2}^{J+1}h_j$ exceeds $1-\varepsilon$. The [Lean proof](../formal/Collatz/BranchApplication.lean) and [independently restated formula](../formal/Audit.lean) number the roots starting at zero, so `root i` equals $u_{i+2}$. **The lower bounds approaching one are open.**

## 1. Partition and positivity

The [partition proof](../formal/Collatz/Branch.lean) uses $u_2=5$, $u_{j+1}=4u_j+1$. Every root is odd and $u_j\equiv j\bmod3$. The next ordinary iterate is $4^j$. From there the orbit stays among powers of two and can never visit another root. Conversely, if a convergent start is not a power of two, take the first step onto a power of two. Its input $n$ must be odd and greater than one. Then $3n+1=2^a$ forces $a$ even by reduction modulo three, so $n=u_{a/2}$. The shortcut omits only even states, hence has the same visits to these roots.

If $3\nmid j$, the [predecessor theorem](../formal/Collatz/Density.lean) gives $h_j>0$. If $3\mid j$, the only possible ordinary predecessor of $u_j$ is its double, again divisible by three. The set of visiting starts is exactly the [ray](../formal/Collatz/BranchRays.lean) $\{2^a u_j:a\ge0\}$. Its count through $2X$ exceeds that through $X$ by at most one. The density must vanish.

## 2. Passing from finite counts to an infinite sum

Disjoint sets can each have density zero and still cover the integers. To exclude such a loss, look at the first landing in $[1,2^R]$. A convergent start whose landing is not a power of two belongs to the same terminal branch as its landing site. Its branch is in $J_R$. All omitted starts that reach 1 therefore first land at one of at most $R+1$ powers of two. This includes time-zero landings.

With $c=r/0.9659067>1$, the [first-landing bound](../formal/Collatz/MeanLanding.lean) and $(R+1)2^{-R}\le2(0.9659067)^R$ give
$$
          h\le\sum_{j\in J_R} h_j+
           K_c c^R\big(0.9659067^R+(R+1)2^{-R}\big)
            \le\sum_{j\in J_R} h_j+3K_c r^R .
$$
The finite sum is at most $h$. This proves [(1)](../formal/Collatz/BranchLanding.lean). In Lean, a low state having no terminal index receives the default index of 5, already present since $R\ge8$. The assignment of indices is noncomputable.

Take $r<1$. Every finite set containing $J_R$ gives at least as good an approximation, proving convergence over [all finite subsets](../formal/Collatz/BranchDensity.lean). In particular the ordinary partial sums converge to $h$. Since a single failing start would force $h<1$, the stated finite lower bounds are equivalent to Collatz.

## 3. The distribution over components

Two positive starts belong to the same component when their ordinary orbits intersect. The meeting times may differ. Let $b(n)$ be the least start in the component of $n$, and $p_m$ the density of $b(n)=m$. The [component theorem](../formal/Collatz/BranchComponents.lean) gives
$$
    p_1=h,\qquad p_m>0\ \Longleftrightarrow\ b(m)=m,\qquad
    \sum_{m\ge1}p_m=1,\qquad
    0\le1-\sum_{m\le2^R}p_m\le K_r r^R .
$$
Here $m\ge1$, $R\ge8$ and $r>0.9659067$. The cutoff in this estimate is an actual bound on component minima.

More generally, consider a countable disjoint family $P_i$ whose indicators are all unchanged by $T$ above the same threshold. The union has the same invariance. The [uniform density estimate](../formal/Collatz/MeanApplication.lean) supplies a common cutoff for the union and every finite subunion. For an accuracy $\varepsilon/3$ take one sample beyond this cutoff and retain just the finitely many indices represented in it. The sample means agree exactly, so the two limiting densities differ by at most $2\varepsilon/3$. This proves countable additivity for these families. In §2 the thresholds for the individual branches grow with $j$, which is why an extra estimate was needed.

A component is invariant at all positive inputs. A nonempty component contains a positive target prime to three, either 1 or a target on a failing orbit. Its density is positive by the predecessor theorem. The component of 1 consists precisely of the convergent starts. A start in a component of minimum greater than $2^R$ never lands in $[1,2^R]$, giving the claimed tail bound.

## 4. A limitation of finite verification

**Theorem 2.** For every integer $N$ and every $\varepsilon>0$ there is a single odd input above $N$ at which changing $C$ preserves every iterate from all starts through $N$, yet introduces another cycle with basin density $\delta\in(0,\varepsilon)$. The density of starts visiting 1 becomes $h-\delta>0$.

Indeed, choose $j>2$ prime to three with $u_j>N$, $A_j\cap[1,N]=\varnothing$ and $0<h_j<\min(h,\varepsilon)$. The sample meets only finitely many disjoint branches, and summability gives $h_j\to0$. Change only $C(u_j)$ to $2u_j$. Then the changed ordinary map cycles through $u_j,2u_j$.

Until a visit to $u_j$ every iterate is unchanged. No orbit visiting $u_j$ previously visited 1, since the original cycle at 1 consists of powers of two. The new cycle therefore gains exactly the old branch $A_j$, and the basin of 1 loses exactly that branch. See the [Lean proof](../formal/Collatz/BranchDefect.lean). This example concerns a different map. Its purpose is to test what can be deduced using only finite samples and estimates insensitive to a single changed input.

The [independent checker](../checks/verify_branches.py) compares the ordinary and shortcut partitions through 65,536 and tests nine first-landing thresholds. For instance, low states through 256 represent four terminal indices. The finite sample has 61 starts outside those branches, all among the 154 first landings on powers of two. Changing the input 5,461 preserves the orbits through 4,096. See the [exact counts](../checks/results/branches.txt).
