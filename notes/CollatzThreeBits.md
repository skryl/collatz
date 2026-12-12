# Three extra bits for a positive proportion of inverse depths

[Inverse quantiles](CollatzInverseQuantiles.md), IQ · [Compatible gaps](CollatzCompatibleGaps.md), CG

A unit is a positive integer coprime to three. An inverse gap of cost $a\ge1$ sends $y$ to $(2^a y-1)/3$ and is legal if the output is an integer unit. Let $w_n$ be the worst over units $y$ of the minimum sum of $n$ legal gaps. Let $r_n$ be the least $t$ such that every unit $y$ has a unit start $x$ reaching $y$ in $t$ shortcut steps with exactly $n$ odd inputs and $2^t y-3^n x<2^t$. IQ §1 gives the same guarantee at larger times $T$ with cutoff $2^t$ on $2^T y-3^n x$.

**Theorem.** For every $N\ge1$,
$$
             \#\{1\le n\le N:r_n\le w_n+3\}>N/2373 .
$$
Use $w_N>1.641794N$ and $1\le w_{n+1}-w_n\le3$ for $n\ge1$ as in CG. A restriction on adjacent inverse gaps lets us keep separate bounds on the inverse error according to whether the last term takes its largest possible value.

## 1. Two adjacent budgets

Start with any unit target, any depth $j$, and time $t\ge w_j$. At each step choose the greatest legal gap leaving time for some legal completion of the requested length, using any final unused time on inverse doublings. With $n$ odds still required let $B_n$ denote the remaining time before the next decision. In particular $B_0$ is measured before the unused time is spent. By CG (2),
$$
 B_{n-1}\le w_n-1\quad(1\le n\le j),\qquad
 E_0=0,\quad E_n=3E_{n-1}+2^{B_{n-1}+1}.
$$
Here $E_j$ is twice the inverse error $2^t y-3^j x$. Say a term at $n$ is full if $B_{n-1}=w_n-1$.

**Lemma.** If $w_{n+1}-w_n=2$ and $1\le n<j$, terms $n$ and $n+1$ cannot both be full.

Indeed two full terms make the gap between the corresponding budgets exactly two. Thus the state $z$ with $n$ odds remaining is one modulo three, since $(4z-1)/3$ is integral. Increasing the gap that reached $z$ by two would reach $4z+1$, two modulo three, with $B_n-2=w_n-1$ steps left. Every unit $v$ which is two modulo three admits $n$ legal gaps costing at most $w_n-1$. To see this, choose a unit $u$ with $2u\equiv v\bmod 3^{n+1}$. Then $u$ is one modulo three, so its first gap costs at least two. Drop the forced initial doubling from a minimizing word for $u$. This gives a word from $2u$ valid also from $v$ since each gap uses up at most one trit of congruence precision. The proposed increase is therefore feasible, contradicting the greedy choice.

## 2. Two bounds for the error

Set $F_0=P_0=0$. Define
$$
 \begin{aligned}
 P_{n+1}&=3F_n+2^{w_{n+1}-1},\\
 F_{n+1}&=\max(P_{n+1},3D_n+2^{w_{n+1}}),\\
 D_n&=\begin{cases}
 P_n,&w_{n+1}=w_n+2,\\
 F_n,&\text{otherwise}.
 \end{cases}
 \end{aligned}
$$
Then $E_n\le F_n$ in every greedy construction, and $E_n\le P_n$ if term $n$ is not full. This follows by induction using the lemma for full terms. At $n=0$ the two bounds already coincide.

Call a depth good if $r_n\le w_n+3$. At a bad depth $n$ some greedy construction of length $j=n$ with $t=w_n+3$ must have $E_n\ge16\cdot2^{w_n}$, so $F_n\ge16\cdot2^{w_n}$.

At depth $n\ge1$ take a power of two $u$ and positive bounds $a,b$ satisfying
$$
        16u\le a<40u,\qquad a\le2b\le2a.                       \tag{1}
$$
Maintain
$$
  2^{w_n}\le u,\qquad F_n\le a,\qquad P_n\le b,\qquad
           2^{w_n}<u\ \Longrightarrow\ F_n\le b .              \tag{2}
$$
For a good next depth replace $(a,b,u)$ by $(8a,8b,8u)$. Indeed $2^{w_{n+1}}\le8u$ and $F_{n+1}\le3a+8u\le8b$. For a bad next depth put $x=\max(3a+2u,3b+4u)$ and replace the triple by
$$
 \begin{cases}
      (x,3a+2u,4u),& x\ge64u,\\
      (3a+2u,3a+u,2u),&x<64u .
 \end{cases}                                                  \tag{3}
$$
To verify (3), write $v=2^{w_{n+1}}$. Badness gives $16v\le3a+v$, so $v\le a/5<8u$ and hence $v\le4u$. If $v=4u$ then $D_n\le b$. Indeed when $2^{w_n}=u$ the jump is exactly two, while $2^{w_n}<u$ implies $F_n\le b$. This gives $F_{n+1}\le x$ and $P_{n+1}\le3a+2u$. For $v<4u$ even $F_{n+1}\le3a+2u$. This proves the first row. When $x<64u$, the choice $v=4u$ is impossible by badness, so $v\le2u$. Thus $P_{n+1}\le3a+u$, and for $v<2u$ even $F_{n+1}\le3a+u$. This proves the second row. The numerical conditions (1) are verified along the table below.

## 3. A short integer table

Initialize $(a_0,b_0,u_0)=(16,16,1)$ and take $q=131$ successive applications of (3), with $p=215$. The [integer check](../checks/verify_three_bits.py) verifies (1) and
$$
                  a_i^q\le32^q\,2^{pi}\qquad(0\le i<q)
$$
as well as $u_q\le2^p$ and $b_q\le a_q\le16\cdot2^p$. Hence the final row may be replaced by $2^p(16,16,1)$ for (2). At a reset the stronger conditional bound is automatic since the two error bounds are now equal. The table is homogeneous under multiplication by powers of two. Good steps multiply the whole state by eight, so all these comparisons remain valid regardless of the positions of good steps.

As in CG §3 the first five costs are $4,7,10,12,14$. They are all good by the recurrence $F_n\le3F_{n-1}+2^{w_n}$, which bounds $F_5$ by $42640$. Thus (2) holds at depth five with state $2^{14}(16,16,1)$. For $N\ge5$ write $G$ for the good count and $N-G=lq+i$ with $0\le i<q$. After each set of $q$ bad steps reset as above. The ending state gives
$$
 16\cdot2^{w_N}\le 2^{14+3(G-5)+lp} a_i
                   \le16\cdot2^{3G+(p/q)(N-G)} .
$$
Since $p/q+(3-p/q)/2373<1.641794$, the theorem follows. The first five depths already cover the small cases. Using $q=53,p=87$ in the same [check](../checks/verify_three_bits.py) gives the shorter certificate $G>N/4774$.

## 4. Formal verification

[Lean](../formal/Collatz/ForcedCompatible.lean) needs only the following local choice in §1. Use the short first gap remainder of CG (2). If the remainder equals $w_{n+1}-1$, the budget jump equals two and the new target is one modulo three, enlarge this first gap by two. The target becomes $4z+1$, and its saved step makes the new remainder feasible. With the chosen gap, a full contribution at a jump of two thus leaves a target equal to two modulo three and a budget $w_n+1$. A second full contribution would require a gap of two from that target, which is impossible modulo three.

The [two bounds](../formal/Collatz/ForcedThreeDef.lean) use integers throughout. The [table](../formal/Collatz/ForcedThreeTable.lean) is checked by kernel reduction. [Propagation](../formal/Collatz/ForcedThreeBound.lean) and [counting](../formal/Collatz/ForcedThreeDensity.lean) justify every use of a row and reset. The [final theorem](../formal/Collatz/ForcedThree.lean) also states the guarantee without mentioning the minimal bit budget. On more than $N/2373$ of the depths $1,\ldots,N$, every time $t\ge w_j+3$ and every unit target admit a unit preimage with exactly $j$ odd inputs and numerator below $2^{w_j+3}$. The [independent output](../checks/results/three_bits.txt) records both table lengths.
