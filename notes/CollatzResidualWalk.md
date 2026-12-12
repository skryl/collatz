# A reflected walk and 28 million clean counts

[Plan 024](../plans/024-surviving-residuals.md) · [Lean](../formal/Collatz/CutTailRecord.lean) · [Exact arithmetic](../checks/results/residual_walk.txt)

Use the [clean-run notation](CollatzCleanRuns.md). The sample is $0\le u\le U$. A count $u$ is clean through depth $A$ if every shared endpoint at odd count $a+u$ is $3^u+1$ or $3^u+2$, simultaneously for $1\le a\le A$ and every bit length. Write $N(A,U)$ for the number of distinct exceptional pairs $(u,w)$ with $w>2$.

**Theorem in Lean.** For every schedule $A=A(U)\ge1$ with $3^A=o(U)$,
$$
 \limsup_{U\to\infty} \frac{N(A,U)}U
       \le\frac{56663653361764879}{1609099000501612200000000}
       <3.52146\cdot10^{-8}.
$$
Put $L=28\,397\,374$. For all sufficiently large $U$ there are more than $U/37\,000\,000$ starts $0\le s<U-L$ such that $s,\ldots,s+L-1$ are all clean through depth $A(U)$. In particular, such runs occur arbitrarily far out for each fixed $A$. The version with arbitrary $L$ is [equivalent to Collatz](../formal/Collatz/CutTailGaps.lean).

## 1. Separating the inverse and forward restrictions

For a shared label, at the instant of the $a$th odd step on a left witness the state is $2^j+z$. The relative count and residual are
$$
                         u=Q_j(z),\qquad w=T^jz.
$$
The inverse word leading back from $2^j+z$ has first gap one and offset greater than $z$. The [improved offset estimate](CollatzInverseEnvelope.md) bounds the proportion of roots with offset above $x\ge0$ by $4/(x+3/2)^2$. The first gap excludes $z\equiv2\bmod3$ and leaves at most half of each period of $j$ for other $z$. Conditionally the child is uniform modulo $3^{A-1}$. Hence the fraction of eligible times in a complete period is at most
$$
      \frac12\frac4{((2z-1)/3+3/2)^2}\le\frac9{2z^2}.
$$

Fix $M\ge2^{24}$ with every positive start below $M$ verified to reach 1. Call $z$ a survivor if $T^iz\ge M$ for $0\le i\le21$. If a positive $z$ fails this test then $z<2^{21}M$ since the path decreases by at most a factor two at each step. Moreover $w>2$ requires $j<21+T_M$, where $T_M$ is the largest first visit time to 1 on the verified segment. The contribution of all such $z$ is at most $I_M=2^{21}M(21+T_M)$ regardless of $A,U$.

The [time bound](../formal/Collatz/CutTailClock.lean) and rounding to a whole period now give
$$
   N(A,U)\le I_M+
   \left(\left\lceil\frac{233U}{147}\right\rceil+A+T_{8194}+2\cdot3^{A-1}\right)
   \frac92\sum_{\substack{z<2^A\text{ surviving}\\z\not\equiv2\bmod3}}z^{-2}. \tag{1}
$$
Here $z$ ranges over positive integers. The upper limit follows from the [path restriction](../formal/Collatz/CutTailPath.lean). The constant $I_M$ is deliberately loose. It vanishes after division by $U$ and passage to the limit at fixed $M$.

## 2. A rational bound from the parity word

Set $r=169/176$. Read the 21 parity bits backwards, starting at height zero. Each even input adds 17 to the height, and each odd input changes the current height $h$ to $\max(h-10,0)$. Denote the final height by $H$ and put $V=r^H$. The [walk bound](../formal/Collatz/CutTailWalk.lean) states that
$$
                M\le z V\qquad\text{for every survivor}.
$$
Indeed $1/2\le r^{17}$ and $(3+1/8192)/2\le r^{-10}$. Thus adding the earlier step to the path multiplies its bound by at most the corresponding factor. In the odd case one can also use the condition that the earlier input itself is at least $M$. Taking the smaller upper bound gives the reflection at zero.

The parity words run through all binary strings as $z$ ranges over the classes modulo $d=2^{21}$. For uniform words the [two moments](../formal/Collatz/CutMoment.lean) satisfy
$$
            \mathbb E V\le .11661043,\qquad
            \mathbb E(V^2)\le .05701119 .
$$
The [finite check](../formal/Collatz/CutDigits.lean) stores the height multiplicities as digits in radix $2^{22}$. On each step it adds the row shifted up by 17, the row shifted down by 10, and the mass from heights 0 through 9 folded back into height zero. No digit can exceed $2^{21}$. Lean verifies the initial row, every entry of the recurrence and both cleared rational comparisons. The [independent check](../checks/verify_residual_walk.py) uses a direct frequency table.

## 3. Summing the surviving progressions

Within one class modulo $d$, all survivors are at least $x=M/V\ge8d$. At most two of every three consecutive members can pass the restriction modulo three. Put
$$
                       F(x)=\frac{2}{3dx}+\frac{5}{7x^2}.
$$
Then $x^{-2}+(x+d)^{-2}\le F(x)-F(x+3d)$. On clearing the positive denominator $7x^2(x+d)^2(x+3d)^2$ and putting $x=8d+t$, the upper bound minus the two inverse squares becomes
$$
                62d^4+154d^3t+34d^2t^2+2dt^3.
$$
Thus the [progression bound](../formal/Collatz/CutTailSum.lean) is $F(M/V)$ even if the first survivor lies strictly above $M/V$. Summing over the $d$ classes bounds the sum in (1) by
$$
               \frac{2}{3M}\mathbb E V+
               \frac{5d}{7M^2}\mathbb E(V^2).
$$
Use the preceding moment estimates and the [verified range](CollatzFirstDrops.md) with $M=2^{24}+2$. Multiplying by $(233/147)(9/2)$ gives the stated upper density. Each exceptional pair can block at most $L$ run starts, which proves the result by [the finite covering inequality](../formal/Collatz/CutTailGaps.lean).

## 4. What the bound leaves open

This estimate uses only 21 forward steps for the survivors. The [paper analysis](CollatzResidualSurvival.md) uses the running minimum directly, including longer checks outside Lean. A [limit formula](CollatzResidualLimit.md) is available for the related sample that bounds the number of binary steps instead of the relative count. A single failing trajectory would give a positive contribution to that limit. Neither calculation proves that this contribution vanishes.
