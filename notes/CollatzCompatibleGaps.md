# Four extra bits for a positive proportion of depths

Use $w_n,r_n$ as in [Inverse quantiles](CollatzInverseQuantiles.md) (IQ). Here $w_n$ is the worst among unit targets of the minimum shortcut cost of $n$ inverse odd gaps with unit outputs. The least $m$ which guarantees a unit preimage with $n$ odd inputs and numerator $2^m y-3^n x<2^m$ at every unit target $y$ is $r_n$. By IQ §1 the same guarantee then works at any $t\ge m$ with cutoff $2^m$.

**Theorem.** For every $N\ge1$,
$$
              \#\{1\le n\le N:r_n\le w_n+4\}>N/59 .
$$
The only asymptotic input needed is the explicit lower bound $w_N>\kappa N>1.641794N$. The argument strengthens IQ §4 using a compatibility constraint on the inverse gaps and dyadic rounding of an increasing map. It leaves open whether any $r_n>w_n$.

## 1. Two compatible choices

Write $a_n(z)$ for the minimum cost of $n$ legal inverse gaps from a unit $z$, so $w_n$ is its maximum. We have $1\le w_{n+1}-w_n\le4$ by truncation and the four-step choice in IQ.

An immediate inverse odd action, of cost one, is available exactly at residues two and eight modulo nine. Thus at a state $z$ congruent to one modulo nine, $a_n(z)\le w_n-2$ for $n\ge1$. Indeed take a unit $y$ with $4y\equiv z\bmod3^{n+1}$. Its residues at the first two dates are seven and five modulo nine, forcing two inverse doublings before the first inverse odd action. Feasibility of the remaining word depends only on $4y\bmod3^{n+1}$ by the inverse formulas. Likewise at residue two the cost is at most $w_n-3$, by looking back three doublings through residues seven, five and one.

For $n\ge1$ we have
$$
\begin{aligned}
 z\equiv2\bmod3\ &\Longrightarrow\
       \min(a_n(z),a_n(2z+1))\le w_n-3,\\
 z\equiv1\bmod3\ &\Longrightarrow\
       \min(a_n(z),2+a_n(4z+1))\le w_n-1.
\end{aligned} \tag{1}
$$
For the first line use induction. If $z$ is two or five modulo nine, one of $z,2z+1$ is two modulo nine, giving the result. If $z$ is eight modulo nine, both inputs admit a gap of one. This suffices for $n=1$ since $w_1=4$. Otherwise the resulting states are $u=(2z-1)/3$ and $2u+1$, with $u\equiv2\bmod3$. Apply the induction hypothesis and use $w_n\ge w_{n-1}+1$.

For the second line, residues one and seven modulo nine follow by the preceding savings at $z$ and $4z+1$, respectively. At residue four, take a gap of two from $z$, or one from $4z+1$. This suffices if $n=1$. The resulting states are $u=(4z-1)/3$ and $2u+1$ with $u\equiv2\bmod3$. For $n\ge2$ the first line at $n-1$ gives the desired bound since both initial costs, counting the extra two on the second route, are at most three.

In particular $w_{n+1}\le w_n+3$ for $n\ge1$. Only residue seven modulo nine needs checking since all others allow a gap of at most three. A gap of four from this residue reaches some $z\equiv1\bmod3$, and a gap of six reaches $4z+1$. The second line of (1) applies.

## 2. Error control

In the construction of IQ (9), with $j$ odds initially and time $t\ge w_j$, choose at each step the **greatest** feasible next gap. A feasible choice is legal among units and leaves enough time to complete a legal word for the remaining odds. Write $B_n$ for the time still available with $n$ odds remaining, before any final padding at $n=0$. Then
$$
      B_n<w_{n+1}\quad (0\le n<j),\qquad
      e=\sum_{n=0}^{j-1}3^{j-1-n}2^{B_n}.                          \tag{2}
$$
Indeed if the budget before the latest gap is below $w_{n+1}$ the assertion follows at once. Otherwise spend all time above $w_{n+1}$ on inverse doublings. From the resulting unit one can afford a legal $(n+1)$-gap word. Its positive first gap, augmented by those doublings, leaves less than $w_{n+1}$ time. Our chosen gap is at least as large. The numerator formula is IQ (2) read in reverse.

Set $F_0=0$ and
$$
         F_j=3F_{j-1}+2^{w_j},\qquad
         V_j=\max(F_j,32\cdot 2^{w_j}).
$$
By (2), $2e\le F_j$. Call $j\ge1$ good if $r_j\le w_j+4$. On a bad step, taking $t=w_j+4$ forces $F_j\ge 32\cdot 2^{w_j}$, hence
$$
             V_j=F_j,\qquad 31 V_j\le96 V_{j-1}.                 \tag{3}
$$
Always $V_j\le16 V_{j-1}$ by the four-step choice. This alone, independently of §1, gives a proportion greater than $1/215$. Indeed $96^{65}<31^{65}\cdot2^{106}$, so if $G$ counts the good steps through $N$ then
$$
         65w_N\le 106N+154G.
$$
Use $106+154/215<65\cdot1.641794$. For $j\ge2$ we have $V_j\le8V_{j-1}$ instead by §1. The initial excess is absorbed by the first four steps, since $(w_1,\ldots,w_4)=(4,7,10,12)$ by enumerating the units modulo $3^5$, and each of these steps has $F_j<32\cdot 2^{w_j}$. Thus $65w_N\le106N+89G$ for $N\ge4$, giving $G>N/125$.

## 3. Commuting the growth bounds

For $v\ge32$ let
$$
          T(v)=3v+2^{\lfloor\log_2(3v/31)\rfloor}.
$$
If $j$ is bad then $31\cdot2^{w_j}\le3F_{j-1}$ by (3) and the recurrence. Thus $V_j\le T(V_{j-1})$. This increasing map satisfies $T(2v)=2T(v)$, so it commutes with the good-step upper bound $v\mapsto8v$.

The first five depths are good by (2), since $w_5=14$ by enumerating all units modulo $3^6$. Thus $V_5=32\cdot2^{14}$. The [integer check](../checks/verify_inverse_gap.py) also gives
$$
 \begin{aligned}
     T^{55}(33)&=20397238872739723526417794757<33\cdot2^{89},\\
     (T^i(33))^{55}&<64^{55}2^{89i} \qquad (0\le i<55).
 \end{aligned}
$$
Writing every exponent as a multiple of 55 plus a remainder, we get $T^b(33)\le64\cdot2^{89b/55}$ for every integer $b\ge0$.
For $N\ge5$ commuting all good steps after the fifth to the beginning of that segment and using $32\le33$ gives
$$
            32\cdot 2^{w_N}\le V_N
                \le 2^{3(G-5)+14}T^{N-G}(33)
                \le32\cdot2^{3G+(89/55)(N-G)} .
$$
Since $w_N>1.641794N$ and $89/55+(3-89/55)/59<1.641794$, the theorem follows. The cases $N<5$ were already checked.

## 4. Formal verification

The [residue proof](../formal/Collatz/ForcedSaved.lean) establishes (1). For (2), [Lean](../formal/Collatz/ForcedEnvelope.lean) chooses one gap with the required upper bound on the remaining time. Every subsequent estimate works with this weaker choice. The [startup check](../formal/Collatz/ForcedStartup.lean) tests the 729 residues modulo $3^6$ in the kernel to prove $w_5\le14$. The inequality $w_{n+1}\ge w_n+1$ already gives $F_1,\ldots,F_5<32\cdot2^{w_n}$ at their respective depths, by iterating $F_{n+1}/2^{w_{n+1}}\le1+(3/2)F_n/2^{w_n}$ from zero. These inequalities suffice at the initial depths.

[The dyadic iteration](../formal/Collatz/ForcedDyadic.lean) verifies the 55-step calculation and [the count](../formal/Collatz/ForcedFour.lean) proves $55w_N\le89N+76G$ for $N\ge5$. The [audit](../formal/Audit.lean) checks the resulting proportion using the ordinary count of depths $1,\ldots,N$. The [independent output](../checks/results/inverse_gap.txt) is reproducible with `python3 checks/verify_inverse_gap.py`. See also the [three-bit estimate](CollatzThreeBits.md).
